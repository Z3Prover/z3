/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    smt_context_pop.cpp

Abstract:

    Backtracking in smt::context re-internalizes the atoms of the lemmas that outlive the scope in which their atoms
    were created (reinit_clauses) and the delayed units (reassert_units). Internalization can throw: a rewriter that
    runs out of resources (fpa2bv), context::internalize above the memory high watermark, a theory
    that rejects a term. These tests check that the context stays usable after such an exception (issue #12072).

    The exceptions are injected at fixed points (a cancelled resource limit, the memory high watermark, a theory
    that throws at its k-th internalization), so the tests do not depend on where a resource limit runs out.

--*/

#include "smt/smt_context.h"
#include "ast/reg_decl_plugins.h"
#include "ast/arith_decl_plugin.h"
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
        using smt::context::del_clauses_to_reinit;
        using smt::context::remove_watch_literal;
        using smt::context::remove_lit_occs;
        using smt::context::m_lemmas;
        using smt::context::m_clauses_to_reinit;
        using smt::context::m_units_to_reassert;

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

    // A theory that refuses to internalize an atom on demand. Like theory_fpa, it creates the Boolean variable of
    // the atom before the point that throws.
    class throwing_theory : public smt::theory {
    public:
        unsigned m_countdown = UINT_MAX; // the number of atoms to internalize before throwing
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
        bool internalize_term(app * term) override { return false; }
        void new_eq_eh(smt::theory_var v1, smt::theory_var v2) override {}
        void new_diseq_eh(smt::theory_var v1, smt::theory_var v2) override {}
        void display(std::ostream & out) const override {}
        char const * get_name() const override { return "throwing"; }
        smt::theory * mk_fresh(smt::context * new_ctx) override { return alloc(throwing_theory, *new_ctx, get_family_id()); }
    };

    enum class atom_kind { fpa, throwing };

    enum class fault {
        cancel,     // the resource limit is cancelled: the fpa2bv rewriter throws
        watermark,  // memory is above the high watermark: context::internalize throws
        theory      // throwing_theory throws at its k-th atom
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
        expr_ref_vector  pinned;
        unsigned         num_atoms = 0;

        pop_test() : pinned(m) {
            reg_decl_plugins(m);
            ctx = alloc(pop_context, m, params);
            th = alloc(throwing_theory, *ctx, m.mk_family_id("throwing"));
            ctx->register_plugin(th);
        }

        ~pop_test() { dealloc(ctx); }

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

        // A learned clause over three atoms. The atoms that are not given are new and are created at the current
        // level: the clause is reinitialized when the level is backtracked.
        void mk_lemma(atom_kind k, expr * first = nullptr) {
            smt::literal lits[3];
            for (unsigned i = 0; i < 3; ++i) {
                expr * atom = i == 0 && first ? first : mk_atom(k);
                ctx->internalize(atom, true);
                lits[i] = ~ctx->get_literal(atom);
            }
            ctx->mk_clause(3, lits, nullptr, smt::CLS_LEARNED);
        }

        void inject(fault f, unsigned countdown) {
            switch (f) {
            case fault::cancel: m.limit().cancel(); break;
            case fault::watermark: memory::set_high_watermark(1); break;
            case fault::theory: th->m_countdown = countdown; break;
            }
        }

        void clear(fault f) {
            switch (f) {
            case fault::cancel: m.limit().reset_cancel(); break;
            case fault::watermark: memory::set_high_watermark(0); break;
            case fault::theory: th->m_countdown = UINT_MAX; break;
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
                mk_lemma(k);
            // a lemma that watches a literal of the base level,
            mk_lemma(k, base_atom);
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

            inject(f, countdown);
            bool thrown = pop(p);
            clear(f);

            // a user pop always pops its scope
            EXPECT(p != pop_kind::user || !thrown);
            EXPECT(ctx->get_scope_level() == (p == pop_kind::user ? 0u : p == pop_kind::base ? 1u : 2u));
            EXPECT(ctx->consistent());
            EXPECT(ctx->watches_alive());
            if (p != pop_kind::user) {
                // without an exception no lemma is lost
                EXPECT(thrown || ctx->m_lemmas.size() == 5);
                // the theory lemma stays in any case, off the reinit stack
                EXPECT(ctx->m_lemmas.contains(th_lemma) && !th_lemma->in_reinit_stack());
                // The lemmas that were reinitialized before the exception stay too. The throwing theory internalizes
                // the atoms 0..8 for the first three lemmas, 9 and 10 for the fourth one, and 11 for the unit.
                unsigned num_kept = std::min(countdown / 3, 3u) + (countdown >= 11 ? 1u : 0u) + 1;
                EXPECT(f != fault::theory || ctx->m_lemmas.size() == num_kept);
                EXPECT(f != fault::theory || thrown == (countdown <= 11));

                // the search continues from this level: the levels are pushed again, lemmas are learned and backtracked
                while (ctx->get_scope_level() < 3)
                    ctx->push_scope();
                mk_lemma(k);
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
            return nullptr;
        }

        // The clause that is being reinitialized when the exception arrives is not deleted if its atoms are
        // internalized and it is attached again: it can be the conflict or justify a literal. Only an allocation
        // failure throws at that point, so this calls del_clauses_to_reinit on the state that reinit_clauses has there.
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

    void check(atom_kind k, fault f, pop_kind p, unsigned countdown = 0) {
        static char const * atoms[] = { "fpa", "throwing" };
        static char const * faults[] = { "cancel", "watermark", "theory" };
        static char const * pops[] = { "user", "base", "backjump" };
        pop_test t;
        char const * failed = t.run(k, f, p, countdown);
        if (failed) {
            ++num_failed;
            std::cerr << "smt_context_pop: atoms " << atoms[static_cast<unsigned>(k)] << ", fault " << faults[static_cast<unsigned>(f)]
                      << " at " << countdown << ", pop " << pops[static_cast<unsigned>(p)] << ": failed " << failed << "\n";
        }
    }

    void check_attached() {
        pop_test t;
        char const * failed = t.run_attached();
        if (failed) {
            ++num_failed;
            std::cerr << "smt_context_pop: clause attached again: failed " << failed << "\n";
        }
    }

    void check_half_attached() {
        pop_test t;
        char const * failed = t.run_half_attached();
        if (failed) {
            ++num_failed;
            std::cerr << "smt_context_pop: clause with one watch: failed " << failed << "\n";
        }
    }
}

void tst_smt_context_pop() {
    pop_kind pops[3] = { pop_kind::user, pop_kind::base, pop_kind::backjump };
    for (pop_kind p : pops) {
        // the reported case: the fpa2bv rewriter throws when the resource limit is exhausted
        check(atom_kind::fpa, fault::cancel, p);
        // not a cancellation: the memory high watermark
        check(atom_kind::fpa, fault::watermark, p);
        // not a cancellation: a theory fails at each position of the reinit stack (11 atoms and the delayed unit),
        // and beyond it (no exception)
        for (unsigned countdown = 0; countdown <= 13; ++countdown)
            check(atom_kind::throwing, fault::theory, p, countdown);
    }
    check_attached();
    check_half_attached();
    VERIFY(num_failed == 0);
}
