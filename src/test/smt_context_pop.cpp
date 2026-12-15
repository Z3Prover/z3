/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    smt_context_pop.cpp

Abstract:

    Backtracking in smt::context re-internalizes the atoms of the lemmas that outlive the scope in which their atoms
    were created (reinit_clauses) and the delayed units (reassert_units), and marks them relevant. That can throw:
    the model finder when the resource limit is exhausted, context::internalize above the memory high watermark,
    a theory that rejects a term. These tests check that the context stays usable after such an exception
    (issue #12072).

    theory_fpa does not throw when the resource limit is exhausted: it finishes the conversion of a term to
    bit-vectors, and the axioms that it has for the context wait until the context propagates with a limit that is
    not exhausted. The tests check that too, and that no axiom of a floating-point term is lost when the limit
    runs out while the term is internalized or becomes relevant.

    The exceptions are injected at fixed points (a cancelled resource limit, the memory high watermark, a theory
    that throws at its k-th callback), so these tests do not depend on where a resource limit runs out. The other
    tests let a resource limit run out during a pop or a check: at every point of a pop over quantifiers and of the
    internalization of the formulas of a check, and at sampled points elsewhere.

--*/

#include "smt/smt_context.h"
#include "smt/smt_case_split_queue.h"
#include "smt/theory_fpa.h"
#include "ast/reg_decl_plugins.h"
#include "ast/arith_decl_plugin.h"
#include "ast/bv_decl_plugin.h"
#include "ast/fpa_decl_plugin.h"
#include "util/memory_manager.h"
#include <algorithm>
#include <iostream>

namespace {

    // Gives the tests access to the internal scopes (the levels above the base level that a search creates)
    // and to the state that a pop has to restore.
    struct pop_context : smt::context {
        using smt::context::context;
        using smt::context::push_scope;
        using smt::context::pop_scope;
        using smt::context::pop_to_base_lvl;
        using smt::context::propagate;
        using smt::context::del_clauses_to_reinit;
        using smt::context::remove_watch_literal;
        using smt::context::remove_lit_occs;
        using smt::context::m_lemmas;
        using smt::context::m_clauses_to_reinit;
        using smt::context::m_units_to_reassert;
        using smt::context::m_cached_generation;
        using smt::context::m_cache_generation_visited;
        using smt::context::m_case_split_queue;

        bool is_watched(smt::clause * cls, unsigned idx) {
            smt::watch_list & wl = m_watches[(~cls->get_literal(idx)).index()];
            return wl.find_clause(cls) != wl.end_clause();
        }

        // What a pop has to restore, also when re-internalization throws.
        bool consistent() {
            // the reinit stack has no clause above the current level
            for (unsigned i = m_scope_lvl + 1; i < m_clauses_to_reinit.size(); ++i)
                if (!m_clauses_to_reinit[i].empty())
                    return false;
            // lemmas are over Boolean variables that exist, and are watched
            for (smt::clause * cls : m_lemmas) {
                if (cls->deleted())
                    continue;
                for (smt::literal l : *cls)
                    if (l.var() >= get_num_bool_vars() || !bool_var2expr(l.var()))
                        return false;
                if (!is_watched(cls, 0) || !is_watched(cls, 1))
                    return false;
            }
            // the generations that the pop cached for the atoms to internalize again are dropped
            if (!m_cached_generation.empty() || !m_cache_generation_visited.empty())
                return false;
            // delayed units do not survive the base level: they can depend on a user scope that is popped next
            return m_scope_lvl > m_base_lvl || m_units_to_reassert.empty();
        }

        // No watch list has a clause that was deleted.
        // The watch lists of deleted Boolean variables are not looked at: they are reset when the variable
        // is created again.
        bool watches_alive() {
            smt::clause_set alive;
            for (smt::clause * cls : m_lemmas)
                alive.insert(cls);
            for (smt::clause * cls : m_aux_clauses)
                alive.insert(cls);
            for (unsigned i = 0; i < 2 * get_num_bool_vars() && i < m_watches.size(); ++i) {
                smt::watch_list & wl = m_watches[i];
                for (auto it = wl.begin_clause(), end = wl.end_clause(); it != end; ++it)
                    if (!alive.contains(*it))
                        return false;
            }
            return true;
        }
    };

    // A theory that refuses to internalize an atom on demand, or to be told that an atom is relevant. Like
    // theory_fpa, it creates the Boolean variable of the atom before the point that throws.
    class throwing_theory : public smt::theory {
    public:
        unsigned m_countdown = UINT_MAX; // the number of atoms to internalize before throwing
        unsigned m_relevant_countdown = UINT_MAX; // the number of atoms that become relevant before throwing
        throwing_theory(smt::context & ctx, family_id fid) : smt::theory(ctx, fid) {}
        bool internalize_atom(app * atom, bool gate_ctx) override {
            if (ctx.b_internalized(atom))
                return true;
            smt::bool_var v = ctx.mk_bool_var(atom);
            ctx.set_var_theory(v, get_id());
            if (m_countdown == 0)
                throw default_exception("throwing_theory: cannot internalize");
            if (m_countdown != UINT_MAX)
                --m_countdown;
            return true;
        }
        void relevant_eh(expr * n) override {
            if (m_relevant_countdown == 0)
                throw default_exception("throwing_theory: cannot mark as relevant");
            if (m_relevant_countdown != UINT_MAX)
                --m_relevant_countdown;
        }
        bool internalize_term(app * term) override { return false; }
        void new_eq_eh(smt::theory_var v1, smt::theory_var v2) override {}
        void new_diseq_eh(smt::theory_var v1, smt::theory_var v2) override {}
        void display(std::ostream & out) const override {}
        char const * get_name() const override { return "throwing"; }
        smt::theory * mk_fresh(smt::context * new_ctx) override { return alloc(throwing_theory, *new_ctx, get_family_id()); }
    };

    // A case split queue that throws on demand when it is told that a literal is assigned.
    // A clause that propagates when it is reinitialized assigns a literal once it is attached again;
    // only an allocation failure throws at that point otherwise.
    class throwing_queue : public smt::case_split_queue {
        scoped_ptr<smt::case_split_queue> m_queue;
    public:
        bool m_throw = false;
        throwing_queue(smt::case_split_queue * queue) : m_queue(queue) {}
        void assign_lit_eh(smt::literal l) override {
            m_queue->assign_lit_eh(l);
            if (m_throw)
                throw default_exception("throwing_queue: assignment");
        }
        void activity_increased_eh(smt::bool_var v) override { m_queue->activity_increased_eh(v); }
        void activity_decreased_eh(smt::bool_var v) override { m_queue->activity_decreased_eh(v); }
        void mk_var_eh(smt::bool_var v) override { m_queue->mk_var_eh(v); }
        void del_var_eh(smt::bool_var v) override { m_queue->del_var_eh(v); }
        void unassign_var_eh(smt::bool_var v) override { m_queue->unassign_var_eh(v); }
        void relevant_eh(expr * n) override { m_queue->relevant_eh(n); }
        void init_search_eh() override { m_queue->init_search_eh(); }
        void end_search_eh() override { m_queue->end_search_eh(); }
        void internalize_instance_eh(expr * e, unsigned gen) override { m_queue->internalize_instance_eh(e, gen); }
        void reset() override { m_queue->reset(); }
        void push_scope() override { m_queue->push_scope(); }
        void pop_scope(unsigned num_scopes) override { m_queue->pop_scope(num_scopes); }
        void next_case_split(smt::bool_var & next, lbool & phase) override { m_queue->next_case_split(next, phase); }
        void display(std::ostream & out) override { m_queue->display(out); }
        void add_theory_aware_branching_info(smt::bool_var v, double priority, lbool phase) override {
            m_queue->add_theory_aware_branching_info(v, priority, phase);
        }
    };

    // Gives the tests access to the axioms of theory_fpa that wait for a propagation.
    struct fpa_theory : smt::theory_fpa {
        using smt::theory_fpa::theory_fpa;
        unsigned num_pending() const { return m_pending_axioms.size() - m_pending_qhead; }
    };

    enum class atom_kind {
        fpa,        // floating-point comparisons
        quantifier, // quantified formulas
        throwing    // atoms of throwing_theory
    };

    enum class fault {
        cancel,     // the resource limit is cancelled
        limit,      // the resource limit runs out after k units: the model finder throws if that happens while
                    // it analyzes a quantifier. theory_fpa finishes the conversion of a floating-point atom when
                    // the limit is cancelled or runs out, and does not throw
        watermark,  // memory is above the high watermark: context::internalize throws
        theory,     // throwing_theory throws at its k-th atom
        relevancy   // throwing_theory throws when it is told that its k-th atom is relevant
    };

    // how a term becomes relevant at the base level
    enum class relevant_by {
        assertion,  // a formula is internalized and marked relevant, as for an assertion
        lemma,      // a theory lemma is reinitialized when the search levels are popped
        unit        // a delayed unit is asserted again when the search levels are popped
    };

    // formulas that are unsatisfiable only by axioms that theory_fpa adds once
    enum class formulas {
        numeral,    // the axioms of a numeral, added when the numeral becomes relevant
        conversion  // the axioms of fp.to_sbv, added when the term is internalized and when it becomes relevant
    };

    // what happens to the axioms of theory_fpa that wait because the resource limit was exhausted
    enum class pending {
        asserted,     // the context propagates at their level
        popped,       // their level, a search level, is popped
        user_popped,  // their level, a user scope, is popped
        backjumped    // the context propagates at a level above theirs, and that level is popped
    };

    enum class pop_kind {
        user,       // context::pop, as a solver or the MBQI model checker does after a check
        base,       // pop_to_base_lvl, as a restart or the start of the next check does
        backjump    // pop_scope to a level above the base level, as conflict resolution does
    };

    struct pop_test {
        ast_manager      m;
        smt_params       params;
        pop_context *    ctx = nullptr;
        throwing_theory * th = nullptr;
        fpa_theory *     fpa = nullptr;     // set by expose_fpa
        expr_ref_vector  pinned;
        unsigned         num_atoms = 0;
        bool             m_thrown = false;  // the pop of run() threw
        uint64_t         m_cost = 0;        // the resources that the pop of run() consumed

        // With relevancy_lvl = 0 theory_fpa adds the axioms of a term when the term is internalized, and only then.
        // The context sets that level itself for some logics, such as QF_FP.
        pop_test(unsigned relevancy_lvl = 2) : pinned(m) {
            reg_decl_plugins(m);
            params.m_relevancy_lvl = relevancy_lvl;
            ctx = alloc(pop_context, m, params);
            th = alloc(throwing_theory, *ctx, m.mk_family_id("throwing"));
            ctx->register_plugin(th);
        }

        ~pop_test() { dealloc(ctx); }

        // Makes the context use a theory_fpa that shows the axioms that wait. The context keeps the first
        // theory that is registered for a family: this is called before the context sets itself up.
        void expose_fpa() {
            fpa = alloc(fpa_theory, *ctx);
            ctx->register_plugin(fpa);
        }

        expr * mk_bool(char const * name) {
            pinned.push_back(m.mk_const(name, m.mk_bool_sort()));
            return pinned.back();
        }

        // an atom that was not used before
        expr * mk_atom(atom_kind k) {
            std::string a = "a" + std::to_string(num_atoms), b = "b" + std::to_string(num_atoms);
            ++num_atoms;
            expr * r = nullptr;
            switch (k) {
            case atom_kind::fpa: {
                fpa_util fu(m);
                sort_ref s(fu.mk_float_sort(8, 24), m);
                app_ref x(m.mk_const(a, s), m), y(m.mk_const(b, s), m);
                r = fu.mk_lt(x, y);
                break;
            }
            case atom_kind::quantifier: {
                // forall z . a(z) and b(z). It has no pattern, and the model finder analyzes its body, which is
                // not a clause, formula by formula: it checks the resource limit for each of them.
                arith_util au(m);
                sort * dom = au.mk_int();
                func_decl_ref qa(m.mk_func_decl(symbol(a.c_str()), 1, &dom, m.mk_bool_sort()), m);
                func_decl_ref qb(m.mk_func_decl(symbol(b.c_str()), 1, &dom, m.mk_bool_sort()), m);
                expr_ref z(m.mk_var(0, dom), m);
                expr_ref az(m.mk_app(qa, z.get()), m), bz(m.mk_app(qb, z.get()), m);
                expr_ref body(m.mk_and(az, bz), m);
                symbol name("z");
                r = m.mk_forall(1, &dom, &name, body);
                break;
            }
            case atom_kind::throwing: {
                arith_util au(m);
                sort * dom = au.mk_int();
                func_decl_ref p(m.mk_func_decl(symbol("p"), 1, &dom, m.mk_bool_sort(), func_decl_info(th->get_family_id(), 0)), m);
                r = m.mk_app(p, m.mk_const(a, au.mk_int()));
                break;
            }
            }
            pinned.push_back(r);
            return r;
        }

        // A lemma over three atoms. The atoms that are not given are new and are created at the current
        // level: the clause is reinitialized when the level is backtracked.
        smt::clause * mk_lemma(atom_kind k, expr * first = nullptr, smt::clause_kind lemma_kind = smt::CLS_LEARNED) {
            smt::literal lits[3];
            for (unsigned i = 0; i < 3; ++i) {
                expr * atom = i == 0 && first ? first : mk_atom(k);
                ctx->internalize(atom, true);
                lits[i] = ~ctx->get_literal(atom);
            }
            return ctx->mk_clause(3, lits, nullptr, lemma_kind);
        }

        // g(1) = 1, g(x) = 0 and x == 1 for a function g over floating-point numbers: unsatisfiable.
        // The last two formulas are satisfiable. The context has to know that the argument of g in the first
        // formula is the number that the third one compares x with: theory_fpa says so in axioms that it adds
        // when the numeral becomes relevant, and it is told only once that a term is relevant.
        void mk_formulas(expr_ref & g_one, expr_ref & g_x, expr_ref & x_is_one) {
            fpa_util fu(m);
            arith_util au(m);
            sort_ref s(fu.mk_float_sort(8, 24), m);
            sort * dom = s;
            func_decl_ref g(m.mk_func_decl(symbol("g"), 1, &dom, au.mk_int()), m);
            scoped_mpf v(fu.fm());
            fu.fm().set(v, 8, 24, 1);
            expr_ref one(fu.mk_value(v), m), x(m.mk_const("x", s), m);
            expr_ref g_of_one(m.mk_app(g, one.get()), m), g_of_x(m.mk_app(g, x.get()), m);
            expr_ref int_one(au.mk_int(1), m), int_zero(au.mk_int(0), m);
            g_one = m.mk_eq(g_of_one, int_one);
            g_x = m.mk_eq(g_of_x, int_zero);
            x_is_one = fu.mk_float_eq(x, one);
        }

        // Three formulas that are unsatisfiable together.
        void mk_formulas(formulas which, expr_ref_vector & fmls) {
            if (which == formulas::numeral) {
                expr_ref g_one(m), g_x(m), x_is_one(m);
                mk_formulas(g_one, g_x, x_is_one);
                fmls.push_back(g_one);
                fmls.push_back(g_x);
                fmls.push_back(x_is_one);
                return;
            }
            // y == 1/16, r = fp.to_sbv(y) and r != 0 for a bit-vector r: unsatisfiable.
            // theory_fpa says what fp.to_sbv(y) is in axioms about that term.
            // The floating-point numbers have 8 bits, which keeps the check short.
            fpa_util fu(m);
            bv_util bu(m);
            sort_ref s(fu.mk_float_sort(3, 5), m);
            scoped_mpf v(fu.fm());
            fu.fm().set(v, 3, 5, 0.0625);
            expr_ref sixteenth(fu.mk_value(v), m), y(m.mk_const("y", s), m), r(m.mk_const("r", bu.mk_sort(8)), m);
            expr_ref rne(fu.mk_round_nearest_ties_to_even(), m);
            fmls.push_back(fu.mk_float_eq(y, sixteenth));
            fmls.push_back(m.mk_eq(r, fu.mk_to_sbv(rne, y, 8)));
            fmls.push_back(m.mk_not(m.mk_eq(r, bu.mk_numeral(0, 8))));
        }

        void inject(fault f, unsigned countdown) {
            switch (f) {
            case fault::cancel: m.limit().cancel(); break;
            case fault::limit: m.limit().push(countdown); break; // 0 is no limit
            case fault::watermark: memory::set_high_watermark(1); break;
            case fault::theory: th->m_countdown = countdown; break;
            case fault::relevancy: th->m_relevant_countdown = countdown; break;
            }
        }

        void clear(fault f) {
            switch (f) {
            case fault::cancel: m.limit().reset_cancel(); break;
            case fault::limit: m.limit().pop(); break;
            case fault::watermark: memory::set_high_watermark(0); break;
            case fault::theory: th->m_countdown = UINT_MAX; break;
            case fault::relevancy: th->m_relevant_countdown = UINT_MAX; break;
            }
        }

        // Returns true if the pop threw.
        bool pop(pop_kind p) {
            try {
                switch (p) {
                case pop_kind::user: ctx->pop(1); break;
                case pop_kind::base: ctx->pop_to_base_lvl(); break;
                case pop_kind::backjump: ctx->pop_scope(1); break;
                }
            }
            catch (z3_exception &) {
                return true;
            }
            return false;
        }

#define EXPECT(_c_) if (!(_c_)) return #_c_

        // Backtrack over the lemmas of a search level while internalization fails, then use the context again.
        // Returns the first condition that does not hold, or nullptr.
        char const * run(atom_kind k, fault f, pop_kind p, unsigned countdown) {
            // the literals of a theory lemma are marked relevant when the lemma is reinitialized
            smt::clause_kind lemma_kind = f == fault::relevancy ? smt::CLS_TH_LEMMA : smt::CLS_LEARNED;
            expr * in_scope = mk_bool("in_scope");
            expr * unit = mk_atom(k);
            ctx->push();                    // user scope: the base level is 1
            ctx->assert_expr(in_scope);
            EXPECT(ctx->check() == l_true);
            ctx->pop_to_base_lvl();
            // atoms of the base level: they are not deleted when the search levels are popped
            expr * base_atom = mk_atom(k), * p1 = mk_bool("p1"), * p2 = mk_bool("p2"), * p3 = mk_bool("p3");
            ctx->internalize(base_atom, true);
            ctx->internalize(p1, true);
            ctx->internalize(p2, true);
            ctx->internalize(p3, true);
            ctx->push_scope();              // search levels, as during check()
            ctx->push_scope();
            // The reinit stack of level 3, in this order:
            // three lemmas over atoms of this level,
            for (unsigned i = 0; i < 3; ++i)
                mk_lemma(k, nullptr, lemma_kind);
            // a lemma that watches a literal of the base level,
            mk_lemma(k, base_atom, lemma_kind);
            // and a theory lemma over atoms of the base level that propagates when it is created: its atoms
            // are not internalized again.
            ctx->assign(~ctx->get_literal(p1), smt::b_justification::mk_axiom());
            ctx->assign(~ctx->get_literal(p2), smt::b_justification::mk_axiom());
            smt::literal lits[3] = { ctx->get_literal(p1), ctx->get_literal(p2), ctx->get_literal(p3) };
            smt::clause * th_lemma = ctx->mk_clause(3, lits, nullptr, smt::CLS_TH_LEMMA);
            EXPECT(th_lemma && th_lemma->in_reinit_stack() && !th_lemma->reinternalize_atoms());
            EXPECT(ctx->get_assignment(ctx->get_literal(p3)) == l_true);
            // a unit that was learned in the user scope and is asserted again after each backjump
            ctx->m_units_to_reassert.push_back({ expr_ref(unit, m), false, true });
            EXPECT(ctx->get_scope_level() == 3);
            EXPECT(ctx->m_lemmas.size() == 5);
            EXPECT(ctx->m_clauses_to_reinit[3].size() == 5);

            uint64_t count = m.limit().count();
            inject(f, countdown);
            bool thrown = pop(p);
            m_cost = m.limit().count() - count;
            m_thrown = thrown;
            clear(f);

            // a user pop always pops its scope
            EXPECT(p != pop_kind::user || !thrown);
            // theory_fpa finishes the conversion of an atom when the limit is exhausted: nothing is thrown
            EXPECT(k != atom_kind::fpa || (f != fault::cancel && f != fault::limit) || !thrown);
            EXPECT(ctx->get_scope_level() == (p == pop_kind::user ? 0u : p == pop_kind::base ? 1u : 2u));
            EXPECT(ctx->consistent());
            EXPECT(ctx->watches_alive());
            if (p != pop_kind::user) {
                // without an exception no lemma is lost
                EXPECT(thrown || ctx->m_lemmas.size() == 5);
                // the theory lemma stays in any case, off the reinit stack
                EXPECT(ctx->m_lemmas.contains(th_lemma) && !th_lemma->in_reinit_stack());
                // The lemmas that were reinitialized before the exception stay too.
                switch (f) {
                case fault::theory:
                    // The throwing theory internalizes the atoms 0..8 for the first three lemmas, 9 and 10 for
                    // the fourth one, and 11 for the unit.
                    EXPECT(ctx->m_lemmas.size() == std::min(countdown / 3, 3u) + (countdown >= 11 ? 1u : 0u) + 1);
                    EXPECT(thrown == (countdown <= 11));
                    break;
                case fault::relevancy:
                    // It is told that the atoms 0..8 are relevant for the first three lemmas, 9..11 for the
                    // fourth one (the atom of the base level too), and 12 for the unit.
                    EXPECT(ctx->m_lemmas.size() == std::min(countdown / 3, 4u) + 1);
                    EXPECT(thrown == (countdown <= 12));
                    break;
                case fault::watermark:
                    // the first atom is not internalized
                    EXPECT(thrown && ctx->m_lemmas.size() == 1);
                    break;
                case fault::cancel:
                case fault::limit:
                    break;
                }

                // the search continues from this level: the levels are pushed again, lemmas are learned and backtracked
                while (ctx->get_scope_level() < 3)
                    ctx->push_scope();
                mk_lemma(k, nullptr, lemma_kind);
                EXPECT(!pop(pop_kind::backjump));
                EXPECT(ctx->consistent());
                EXPECT(ctx->watches_alive());
                EXPECT(!pop(pop_kind::user));
                EXPECT(ctx->consistent());
                EXPECT(ctx->watches_alive());
            }
            EXPECT(ctx->get_scope_level() == 0);
            EXPECT(ctx->m_lemmas.empty());

            // nothing of the popped user scope is left: neither its assertion nor the delayed unit
            ctx->assert_expr(m.mk_not(in_scope));
            ctx->assert_expr(m.mk_not(unit));
            EXPECT(ctx->check() == l_true);
            if (k == atom_kind::fpa) {
                // and the unit, a < b, is still a comparison of floating-point numbers
                fpa_util fu(m);
                expr * a = to_app(unit)->get_arg(0), * b = to_app(unit)->get_arg(1);
                ctx->assert_expr(fu.mk_lt(b, a));
                EXPECT(ctx->check() == l_true);
                ctx->assert_expr(fu.mk_float_eq(a, b));
                EXPECT(ctx->check() == l_false);
            }
            return nullptr;
        }

        // A clause that propagates and a clause that is in conflict when they are reinitialized.
        // at_assignment = false: the exception arrives after them, in the next clause of the reinit stack.
        // They stay: the first one justifies a literal and the second one is the conflict.
        // at_assignment = true: the exception interrupts the first one when it propagates. It is attached again
        // at that point and it justifies the literal, so it stays too; the other clauses are not reinitialized.
        char const * run_propagating(pop_kind p, bool at_assignment) {
            expr * in_scope = mk_bool("in_scope"), * q1 = mk_bool("q1"), * q2 = mk_bool("q2");
            ctx->push();                    // user scope: the base level is 1
            ctx->assert_expr(in_scope);
            ctx->assert_expr(m.mk_not(q1));
            ctx->assert_expr(m.mk_not(q2));
            EXPECT(ctx->check() == l_true);
            ctx->pop_to_base_lvl();
            throwing_queue * queue = alloc(throwing_queue, ctx->m_case_split_queue.detach());
            ctx->m_case_split_queue = queue;
            smt::literal l1 = ctx->get_literal(q1), l2 = ctx->get_literal(q2);
            EXPECT(ctx->get_assignment(l1) == l_false && ctx->get_assignment(l2) == l_false);
            ctx->push_scope();              // search levels, as during check()
            ctx->push_scope();
            // The reinit stack of level 3, in this order, with an atom a of this level and the literals q1 and q2
            // that are false at the base level:
            expr * a = mk_atom(atom_kind::throwing);
            ctx->internalize(a, true);
            smt::literal la = ctx->get_literal(a);
            // a or q1 or q2: it propagates a,
            smt::literal lits1[3] = { la, l1, l2 };
            smt::clause * c1 = ctx->mk_clause(3, lits1, nullptr, smt::CLS_LEARNED);
            EXPECT(c1 && ctx->get_assignment(la) == l_true);
            // not a or q1 or q2: it is in conflict,
            smt::literal lits2[3] = { ~la, l1, l2 };
            smt::clause * c2 = ctx->mk_clause(3, lits2, nullptr, smt::CLS_LEARNED);
            EXPECT(c2 && ctx->inconsistent());
            // and a lemma over three more atoms of this level.
            mk_lemma(atom_kind::throwing);
            EXPECT(ctx->get_scope_level() == 3);
            EXPECT(ctx->m_lemmas.size() == 3);
            EXPECT(ctx->m_clauses_to_reinit[3].size() == 3);

            if (at_assignment)
                queue->m_throw = true;      // when the first clause propagates a
            else
                inject(fault::theory, 1);   // a is internalized again, the first atom of the third lemma is not
            bool thrown = pop(p);
            queue->m_throw = false;
            clear(fault::theory);

            EXPECT(thrown == (p != pop_kind::user));
            EXPECT(ctx->get_scope_level() == (p == pop_kind::user ? 0u : p == pop_kind::base ? 1u : 2u));
            EXPECT(ctx->consistent());
            EXPECT(ctx->watches_alive());
            if (p != pop_kind::user) {
                // The clauses that were reinitialized stay. Above the base level they stay in the reinit stack.
                bool above_base = p == pop_kind::backjump;
                unsigned num_kept = at_assignment ? 1 : 2;
                EXPECT(ctx->m_lemmas.size() == num_kept && ctx->m_lemmas[0] == c1);
                EXPECT(c1->in_reinit_stack() == above_base);
                EXPECT(at_assignment || (ctx->m_lemmas[1] == c2 && c2->in_reinit_stack() == above_base));
                EXPECT(ctx->m_clauses_to_reinit[2].size() == (above_base ? num_kept : 0u));
                // a is true again because of the first clause
                EXPECT(ctx->b_internalized(a));
                la = ctx->get_literal(a);
                EXPECT(ctx->get_assignment(la) == l_true);
                smt::b_justification js = ctx->get_justification(la.var());
                EXPECT(js.get_kind() == smt::b_justification::CLAUSE && js.get_clause() == c1);
                // and the second clause is the conflict, if it was reinitialized
                EXPECT(ctx->inconsistent() == !at_assignment);
                EXPECT(!pop(pop_kind::user));
                EXPECT(ctx->consistent());
                EXPECT(ctx->watches_alive());
            }
            EXPECT(ctx->get_scope_level() == 0);
            EXPECT(ctx->m_lemmas.empty());
            EXPECT(!ctx->inconsistent());
            // nothing of the popped user scope is left
            ctx->assert_expr(m.mk_not(in_scope));
            ctx->assert_expr(q1);
            ctx->assert_expr(a);
            EXPECT(ctx->check() == l_true);
            return nullptr;
        }

        // The numeral of mk_formulas becomes relevant at the base level while the resource limit is exhausted,
        // and the formulas are checked after that. See mk_formulas: no axiom of the numeral may be lost.
        char const * run_relevant(relevant_by how) {
            expr_ref g_one(m), g_x(m), x_is_one(m);
            mk_formulas(g_one, g_x, x_is_one);
            expr * in_scope = mk_bool("in_scope"), * p1 = mk_bool("p1"), * p2 = mk_bool("p2");
            ctx->push();                    // user scope: the base level is 1
            ctx->assert_expr(in_scope);
            EXPECT(ctx->check() == l_true);
            ctx->pop_to_base_lvl();
            bool thrown = false;
            switch (how) {
            case relevant_by::assertion:
                inject(fault::cancel, 0);
                try {
                    ctx->internalize(g_one, true);
                    ctx->mark_as_relevant(g_one.get());
                }
                catch (z3_exception &) {
                    thrown = true;
                }
                break;
            case relevant_by::lemma: {
                ctx->push_scope();          // a search level, as during check()
                ctx->internalize(g_one, true);
                ctx->internalize(p1, true);
                ctx->internalize(p2, true);
                smt::literal lits[3] = { ctx->get_literal(g_one), ctx->get_literal(p1), ctx->get_literal(p2) };
                smt::clause * cls = ctx->mk_clause(3, lits, nullptr, smt::CLS_TH_LEMMA);
                EXPECT(cls && cls->in_reinit_stack() && cls->reinternalize_atoms());
                inject(fault::cancel, 0);
                thrown = pop(pop_kind::base);
                break;
            }
            case relevant_by::unit:
                ctx->push_scope();          // a search level, as during check()
                ctx->m_units_to_reassert.push_back({ g_one, false, true });
                inject(fault::cancel, 0);
                thrown = pop(pop_kind::base);
                break;
            }
            clear(fault::cancel);
            EXPECT(ctx->get_scope_level() == 1);
            EXPECT(ctx->consistent());
            EXPECT(ctx->watches_alive());

            ctx->assert_expr(g_one);
            ctx->assert_expr(g_x);
            ctx->assert_expr(x_is_one);
            // satisfiable if an axiom of the numeral is lost
            EXPECT(ctx->check() == l_false);
            // theory_fpa finishes the conversion of the numeral when the limit is cancelled: nothing is thrown
            EXPECT(!thrown);

            // the user scope is popped and the formulas are checked again
            EXPECT(!pop(pop_kind::user));
            EXPECT(ctx->get_scope_level() == 0);
            EXPECT(ctx->consistent());
            EXPECT(ctx->watches_alive());
            ctx->assert_expr(g_x);
            ctx->assert_expr(x_is_one);
            EXPECT(ctx->check() == l_true);
            ctx->assert_expr(g_one);
            EXPECT(ctx->check() == l_false);
            return nullptr;
        }

        // The resources that the context consumes to internalize the formulas and to propagate at the base level.
        uint64_t internalization_cost(formulas which) {
            expr_ref_vector fmls(m);
            mk_formulas(which, fmls);
            ctx->push();                    // user scope: the base level is 1
            for (expr * f : fmls)
                ctx->assert_expr(f);
            uint64_t count = m.limit().count();
            ctx->push();                    // internalizes the assertions and propagates
            return m.limit().count() - count;
        }

        // Check unsatisfiable formulas with a resource limit, and then without it. With limit = 0 the first
        // check has no limit. cost is what the first check consumed, and canceled says if it ran out of resources.
        char const * run_limit(formulas which, unsigned limit, uint64_t & cost, bool & canceled) {
            expr_ref_vector fmls(m);
            mk_formulas(which, fmls);
            ctx->push();                    // user scope: the base level is 1
            for (expr * f : fmls)
                ctx->assert_expr(f);
            lbool r = l_undef;
            uint64_t count = m.limit().count();
            {
                scoped_rlimit _limit(m.limit(), limit);
                try {
                    r = ctx->check();
                }
                catch (z3_exception &) {
                }
                cost = m.limit().count() - count;
            }
            canceled = r == l_undef;
            EXPECT(r != l_true);
            EXPECT(limit > 0 || r == l_false);
            // The check that ran out of resources has left what it internalized at the base level.
            // The answer is sat if an axiom is missing there.
            EXPECT(ctx->check() == l_false);
            // and in a new user scope
            EXPECT(!pop(pop_kind::user));
            EXPECT(ctx->get_scope_level() == 0);
            EXPECT(ctx->consistent());
            EXPECT(ctx->watches_alive());
            ctx->push();
            for (expr * f : fmls)
                ctx->assert_expr(f);
            EXPECT(ctx->check() == l_false);
            return nullptr;
        }

        // theory_fpa does not assert an axiom while the resource limit is exhausted: internalizing it bit-blasts
        // the converted terms, and that takes long. The axiom waits until the context propagates with a limit that
        // is not exhausted. It belongs to the scope level of the callback that produced it: it is dropped when
        // that level is popped, and it is asserted again when it was asserted at a level above that is popped.
        // The formulas of mk_formulas are checked after that: the answer is sat if an axiom of the numeral is lost.
        char const * run_pending(pending how) {
            expr_ref g_one(m), g_x(m), x_is_one(m);
            mk_formulas(g_one, g_x, x_is_one);
            expose_fpa();
            ctx->push();                    // user scope: the base level is 1
            EXPECT(ctx->check() == l_true);
            ctx->pop_to_base_lvl();
            EXPECT(ctx->get_theory(fpa->get_family_id()) == fpa);
            if (how == pending::popped)
                ctx->push_scope();          // a search level, as during check()
            unsigned lvl = ctx->get_scope_level();
            unsigned num_bool_vars = ctx->get_num_bool_vars();
            EXPECT(fpa->num_pending() == 0);

            // The numeral becomes relevant and an atom is internalized while the limit is exhausted.
            inject(fault::cancel, 0);
            bool thrown = false;
            try {
                ctx->internalize(g_one, true);
                ctx->mark_as_relevant(g_one.get());
                ctx->internalize(x_is_one, true);
            }
            catch (z3_exception &) {
                thrown = true;
            }
            EXPECT(!thrown);
            // The two axioms of the numeral and the definition of the atom wait,
            unsigned num_pending = fpa->num_pending();
            EXPECT(num_pending >= 3);
            // and nothing is bit-blasted: the two formulas have their Boolean variables, and that is all.
            EXPECT(ctx->get_num_bool_vars() == num_bool_vars + 2);
            // They wait as long as the limit is exhausted,
            EXPECT(ctx->propagate());
            EXPECT(fpa->num_pending() == num_pending);
            EXPECT(ctx->get_num_bool_vars() == num_bool_vars + 2);
            // and a check does not answer sat meanwhile.
            EXPECT(ctx->check() == l_undef);
            EXPECT(ctx->get_scope_level() == lvl || how == pending::popped);
            clear(fault::cancel);
            // the context knows that a theory has something to propagate
            EXPECT(how == pending::popped || ctx->can_propagate());

            switch (how) {
            case pending::asserted:
                EXPECT(ctx->propagate());
                EXPECT(fpa->num_pending() == 0);
                EXPECT(!ctx->can_propagate());
                EXPECT(ctx->get_num_bool_vars() > num_bool_vars + 2);
                break;
            case pending::popped:
                // the check has popped the search level: the terms of that level are not internalized any more
                EXPECT(ctx->get_scope_level() == 1);
                EXPECT(fpa->num_pending() == 0);
                EXPECT(!ctx->b_internalized(x_is_one));
                break;
            case pending::user_popped:
                EXPECT(!pop(pop_kind::user));
                EXPECT(fpa->num_pending() == 0);
                EXPECT(!ctx->b_internalized(x_is_one));
                break;
            case pending::backjumped:
                ctx->push_scope();          // a search level, as during check()
                EXPECT(ctx->propagate());
                EXPECT(fpa->num_pending() == 0);
                EXPECT(ctx->get_num_bool_vars() > num_bool_vars + 2);
                // What was asserted at the search level is gone with it: the axioms wait again.
                EXPECT(!pop(pop_kind::base));
                EXPECT(ctx->get_num_bool_vars() == num_bool_vars + 2);
                EXPECT(fpa->num_pending() == num_pending);
                break;
            }
            EXPECT(ctx->consistent());
            EXPECT(ctx->watches_alive());

            ctx->assert_expr(g_one);
            ctx->assert_expr(g_x);
            ctx->assert_expr(x_is_one);
            // satisfiable if an axiom of the numeral is lost
            EXPECT(ctx->check() == l_false);
            EXPECT(fpa->num_pending() == 0);
            if (how == pending::user_popped)
                return nullptr;

            // the user scope is popped and the formulas are checked again
            EXPECT(!pop(pop_kind::user));
            EXPECT(ctx->get_scope_level() == 0);
            EXPECT(fpa->num_pending() == 0);
            EXPECT(ctx->consistent());
            EXPECT(ctx->watches_alive());
            ctx->assert_expr(g_x);
            ctx->assert_expr(x_is_one);
            EXPECT(ctx->check() == l_true);
            ctx->assert_expr(g_one);
            EXPECT(ctx->check() == l_false);
            return nullptr;
        }

        // The clause that is being reinitialized when the exception arrives is not deleted if its atoms are
        // internalized and it is attached again: it can be the conflict or justify a literal. run_propagating
        // gets there through a pop with a clause that propagates. This calls del_clauses_to_reinit on the state
        // that reinit_clauses has there for a clause that does not: only an allocation failure throws then.
        char const * run_attached() {
            ctx->push();                    // user scope: the base level is 1
            ctx->push_scope();
            unsigned num_bool_vars = ctx->get_num_bool_vars();
            mk_lemma(atom_kind::throwing);
            smt::clause * cls = ctx->m_lemmas.back();
            EXPECT(ctx->get_scope_level() == 2);
            EXPECT(ctx->m_clauses_to_reinit.size() == 3 && ctx->m_clauses_to_reinit[2].size() == 1);
            // as if level 3 was popped and cls, a clause of that level, was reinitialized at level 2
            ctx->m_clauses_to_reinit[2].reset();
            ctx->m_clauses_to_reinit.reserve(4, smt::clause_vector());
            ctx->m_clauses_to_reinit[3].push_back(cls);
            ctx->del_clauses_to_reinit(3, 0, 3, num_bool_vars, false);
            // it is a lemma of level 2
            EXPECT(ctx->m_lemmas.size() == 1 && ctx->m_lemmas[0] == cls);
            EXPECT(cls->in_reinit_stack() && cls->reinternalize_atoms());
            EXPECT(ctx->m_clauses_to_reinit[2].size() == 1 && ctx->m_clauses_to_reinit[2][0] == cls);
            EXPECT(ctx->consistent());
            EXPECT(ctx->watches_alive());
            // and it is reinitialized when level 2 is popped
            EXPECT(!pop(pop_kind::base));
            EXPECT(ctx->m_lemmas.size() == 1 && !cls->in_reinit_stack());
            EXPECT(ctx->consistent());
            EXPECT(ctx->watches_alive());
            EXPECT(!pop(pop_kind::user));
            EXPECT(ctx->m_lemmas.empty());
            EXPECT(ctx->consistent());
            return nullptr;
        }

        // An allocation failure in the second add_watch_literal interrupts the clause that is being reinitialized
        // when its first watch is installed again. The clause is deleted, and no watch list may keep it.
        // This calls del_clauses_to_reinit on the state that reinit_clauses has there.
        char const * run_half_attached() {
            ctx->push();                    // user scope: the base level is 1
            ctx->push_scope();
            unsigned num_bool_vars = ctx->get_num_bool_vars();
            mk_lemma(atom_kind::throwing);
            smt::clause * cls = ctx->m_lemmas.back();
            EXPECT(ctx->get_scope_level() == 2);
            EXPECT(ctx->m_clauses_to_reinit.size() == 3 && ctx->m_clauses_to_reinit[2].size() == 1);
            EXPECT(ctx->is_watched(cls, 0) && ctx->is_watched(cls, 1));
            // as if level 3 was popped and cls, a clause of that level, was reinitialized at level 2 up to its
            // first watch: its second watch and its literal occurrences are not there
            ctx->remove_watch_literal(cls, 1);
            ctx->remove_lit_occs(*cls, ctx->get_num_bool_vars());
            ctx->m_clauses_to_reinit[2].reset();
            ctx->m_clauses_to_reinit.reserve(4, smt::clause_vector());
            ctx->m_clauses_to_reinit[3].push_back(cls);
            ctx->del_clauses_to_reinit(3, 0, 3, num_bool_vars, true);
            // it is deleted, and its first watch with it
            EXPECT(ctx->m_lemmas.empty());
            EXPECT(ctx->m_clauses_to_reinit[2].empty() && ctx->m_clauses_to_reinit[3].empty());
            EXPECT(ctx->consistent());
            EXPECT(ctx->watches_alive());
            EXPECT(!pop(pop_kind::base));
            EXPECT(!pop(pop_kind::user));
            EXPECT(ctx->consistent());
            EXPECT(ctx->watches_alive());
            return nullptr;
        }
#undef EXPECT
    };

    unsigned num_failed = 0;

    char const * pop_name(pop_kind p) {
        static char const * pops[] = { "user", "base", "backjump" };
        return pops[static_cast<unsigned>(p)];
    }

    void report(char const * failed, std::string const & scenario) {
        if (failed) {
            ++num_failed;
            std::cerr << "smt_context_pop: " << scenario << ": failed " << failed << "\n";
        }
    }

    // Returns true if the pop threw. cost is set to the resources that the pop consumed.
    bool check(atom_kind k, fault f, pop_kind p, unsigned countdown = 0, uint64_t * cost = nullptr) {
        static char const * atoms[] = { "fpa", "quantifier", "throwing" };
        static char const * faults[] = { "cancel", "limit", "watermark", "theory", "relevancy" };
        pop_test t;
        report(t.run(k, f, p, countdown),
               std::string("atoms ") + atoms[static_cast<unsigned>(k)] + ", fault " + faults[static_cast<unsigned>(f)] +
               " at " + std::to_string(countdown) + ", pop " + pop_name(p));
        if (cost)
            *cost = t.m_cost;
        return t.m_thrown;
    }

    // The resource limit runs out during the pop: at every point of it, or at points that are further and
    // further apart. Returns the number of pops that threw.
    unsigned check_limit(atom_kind k, pop_kind p, bool every_point) {
        uint64_t cost = 0;
        check(k, fault::limit, p, 0, &cost);
        unsigned num_thrown = 0;
        for (unsigned limit = 1; limit <= cost; limit += every_point ? 1 : 1 + limit / 8)
            if (check(k, fault::limit, p, limit))
                ++num_thrown;
        if (cost == 0)
            report("cost > 0", std::string("resource limit, pop ") + pop_name(p));
        return num_thrown;
    }

    void check_propagating(pop_kind p, bool at_assignment) {
        pop_test t;
        report(t.run_propagating(p, at_assignment),
               std::string("clauses that propagate, exception ") + (at_assignment ? "at the assignment" : "after them") +
               ", pop " + pop_name(p));
    }

    void check_attached() {
        pop_test t;
        report(t.run_attached(), "clause attached again");
    }

    void check_half_attached() {
        pop_test t;
        report(t.run_half_attached(), "clause with one watch");
    }

    void check_relevant(relevant_by how) {
        static char const * hows[] = { "an assertion", "a theory lemma", "a delayed unit" };
        pop_test t;
        report(t.run_relevant(how), std::string("numeral relevant by ") + hows[static_cast<unsigned>(how)]);
    }

    void check_pending(pending how) {
        static char const * hows[] = { "asserted at their level", "popped with a search level", "popped with a user scope",
                                       "asserted above their level, which is popped" };
        pop_test t;
        report(t.run_pending(how), std::string("axioms that wait, ") + hows[static_cast<unsigned>(how)]);
    }

    // The resource limit runs out during a check, and the check after it has to give the answer of a check without
    // a limit. The limit runs out at every point of the internalization of the formulas and of the propagation at
    // the base level: each call that consumes resources there is the one that exceeds some limit. What theory_fpa
    // adds at the base level is not added again. In the search that follows, the limit runs out at points that are
    // further and further apart.
    void check_limits(formulas which, unsigned relevancy_lvl) {
        std::string name = std::string(which == formulas::numeral ? "numeral" : "conversion") +
            ", relevancy " + std::to_string(relevancy_lvl);
        uint64_t cost = 0, internalization = 0, c = 0;
        bool canceled = false;
        {
            pop_test t(relevancy_lvl);
            report(t.run_limit(which, 0, cost, canceled), name + ", no resource limit");
        }
        {
            pop_test t(relevancy_lvl);
            internalization = t.internalization_cost(which);
        }
        unsigned num_canceled = 0;
        for (unsigned limit = 1; limit <= cost; limit += limit < internalization ? 1 : 1 + limit / 8) {
            pop_test t(relevancy_lvl);
            report(t.run_limit(which, limit, c, canceled), name + ", resource limit " + std::to_string(limit));
            if (canceled)
                ++num_canceled;
        }
        // the limits were in force
        if (num_canceled == 0)
            report("num_canceled > 0", name + ", resource limits up to " + std::to_string(cost));
        if (internalization == 0)
            report("internalization > 0", name);
    }
}

void tst_smt_context_pop() {
    pop_kind pops[3] = { pop_kind::user, pop_kind::base, pop_kind::backjump };
    for (pop_kind p : pops) {
        // the reported case: the resource limit is exhausted when floating-point atoms are internalized again.
        // theory_fpa does not throw then,
        check(atom_kind::fpa, fault::cancel, p);
        check_limit(atom_kind::fpa, p, false);
        // but the model finder does, when the limit runs out while it analyzes a quantifier
        unsigned num_thrown = check_limit(atom_kind::quantifier, p, true);
        if (p != pop_kind::user && num_thrown == 0)
            report("num_thrown > 0 (the model finder did not throw: no exception was tested)",
                   std::string("atoms quantifier, fault limit, pop ") + pop_name(p));
        // not a cancellation: the memory high watermark
        check(atom_kind::fpa, fault::watermark, p);
        // not a cancellation: a theory fails at each position of the reinit stack (11 atoms and the delayed unit),
        // and beyond it (no exception)
        for (unsigned countdown = 0; countdown <= 13; ++countdown)
            check(atom_kind::throwing, fault::theory, p, countdown);
        // the same for a theory that fails when an atom of a theory lemma or the unit is marked relevant
        // (12 atoms and the delayed unit)
        for (unsigned countdown = 0; countdown <= 14; ++countdown)
            check(atom_kind::throwing, fault::relevancy, p, countdown);
        // clauses that propagate or are in conflict when they are reinitialized, before the exception and at it
        check_propagating(p, false);
        check_propagating(p, true);
    }
    check_attached();
    check_half_attached();
    // no axiom of a floating-point term is lost when the resource limit is exhausted
    check_relevant(relevant_by::assertion);
    check_relevant(relevant_by::lemma);
    check_relevant(relevant_by::unit);
    // its axioms wait while the limit is exhausted, in the scope level of the callback that produced them
    check_pending(pending::asserted);
    check_pending(pending::popped);
    check_pending(pending::user_popped);
    check_pending(pending::backjumped);
    // with the relevancy of terms, and without it: theory_fpa then adds the axioms of a term when the term is
    // internalized, and only then
    check_limits(formulas::numeral, 2);
    check_limits(formulas::numeral, 0);
    check_limits(formulas::conversion, 0);
    VERIFY(num_failed == 0);
}
