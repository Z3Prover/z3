/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_mem_facet.cpp

Abstract:

    See seq_mem_facet.h.

Author:

    Nikolaj Bjorner (nbjorner) 2026
    Clemens Eisenhofer 2026
    Margus Veanes 2026


NSB code review:

The old joint `mem_split` design can be unsound because it loses precise
dependencies. Branches pruned inside the monadic search, including
intersection-based pruning, must contribute to the justification for closing
the subtree. A safer design decomposes one membership at a time and checks
per-variable intersection non-emptiness separately so conflicts can name the
constraints actually used.


- nice to have: allow reverse live_states from a regex.
  - extend str_mem type to have a "reverse" Boolean flag where regexes are interpreted in a live_states graph that was obtained by reversing a regex.
  - have reversal be decided by the live_states layer to not have it controlled at this level.


--*/
#include "ast/seq/seq_mem_facet.h"
#include "ast/seq/seq_ncontains_facet.h"
#include "ast/rewriter/seq_regex_witness.h"
#include "ast/for_each_expr.h"
#include "ast/seq/seq_profile_abs.h"
#include "ast/ast_pp.h"
#include "ast/rewriter/var_subst.h"
#include "util/z3_exception.h"
#include "util/union_find.h"
#include <algorithm>
#include <tuple>

namespace seq {

    namespace {
        // Modular letter-count rows, keyed by shared AST token ids.
        struct pk_row {
            u_map<int64_t> m_coeff;
            int64_t m_const = 0;
            unsigned m_mask = 0;
            eq_tree::dep_tracker m_dep = nullptr;
        };

        bool string_tokens(seq_util& u, expr_ref_vector const& ts) {
            for (expr* t : ts)
                if (!u.is_string(t->get_sort()))
                    return false;
            return true;
        }

        void scan_side(ast_manager& m, seq_util& u, expr_ref_vector const& ts, unsigned sigma,
                       int sign, pk_row& row) {
            for (expr* t : ts) {
                if (!m.limit().inc())
                    throw default_exception(m.limit().get_cancel_msg());
                zstring s;
                unsigned ch = 0;
                expr* c = nullptr;
                if (u.str.is_string(t, s)) {
                    for (unsigned i = 0; i < s.length(); ++i)
                        if (s[i] == sigma)
                            row.m_const += sign;
                }
                else if (u.str.is_unit(t, c) && u.is_const_char(c, ch)) {
                    if (ch == sigma)
                        row.m_const += sign;
                }
                else {
                    row.m_coeff.insert_if_not_there(t->get_id(), 0);
                    row.m_coeff[t->get_id()] += sign;
                }
            }
        }

        void tally_chars(ast_manager& m, seq_util& u, expr* e, u_map<unsigned>& freq) {
            ptr_vector<expr> todo;
            expr_fast_mark1 seen;
            todo.push_back(e);
            while (!todo.empty()) {
                if (!m.limit().inc())
                    throw default_exception(m.limit().get_cancel_msg());
                expr* c = todo.back();
                todo.pop_back();
                if (seen.is_marked(c))
                    continue;
                seen.mark(c);
                zstring s;
                unsigned ch = 0;
                if (u.str.is_string(c, s)) {
                    for (unsigned i = 0; i < s.length(); ++i) {
                        freq.insert_if_not_there(s[i], 0);
                        ++freq[s[i]];
                    }
                }
                else if (u.is_const_char(c, ch)) {
                    freq.insert_if_not_there(ch, 0);
                    ++freq[ch];
                }
                if (is_app(c))
                    for (expr* arg : *to_app(c))
                        todo.push_back(arg);
            }
        }
    }

    // For each chosen letter sigma and modulus m, profile_abs over-approximates
    // the possible #sigma(w) mod m for words in each regex R. Membership s in R
    // becomes c + sum_t a_t*n_t (mod m) in residues(R): literals determine c,
    // token multiplicities determine a_t, and each opaque token's n_t is free.
    // Equations add #sigma(lhs) - #sigma(rhs) == 0 (mod m).
    //
    // Try up to six letters and moduli 2..5, with at most 1,000,000 residue
    // assignments per pass. If none satisfies the rows, their joined dependencies
    // justify a conflict. A feasible assignment does not establish string
    // satisfiability; skipped/unsupported cases also remain inconclusive.
    // The same refutation filter runs at the root and in branches.
    bool mem_facet::check_letter_conflict(eq_facet const& equations, eq_tree::dep_tracker& dep) const {
        dep = nullptr;
        ptr_vector<str_mem const> mems;
        ptr_vector<eq_facet::equation const> eqs;
        u_map<unsigned> freq;
        for (auto const& sm : m_mems) {
            if (!m.limit().inc())
                throw default_exception(m.limit().get_cancel_msg());
            sort* s = nullptr;
            if (!sm.active() || !sm.is_plain() ||
                !u.is_re(sm.m_view.m_state->get_sort(), s) || !u.is_string(s) ||
                !string_tokens(u, sm.m_str))
                continue;
            // profile_abs's work budget bounds work, not native stack depth.
            // AST depth is cached and saturates above this conservative limit.
            if (get_depth(sm.m_view.m_state) > 256)
                continue;
            mems.push_back(&sm);
            tally_chars(m, u, sm.m_view.m_state, freq);
            // Reconstitute each subject for a per-tree character tally
            // (shared AST subterms counted once per side).
            expr_ref term(u.str.mk_concat(sm.m_str, s), m);
            tally_chars(m, u, term, freq);
        }
        if (mems.empty())
            return false;
        for (auto const& eq : equations.equations()) {
            if (!m.limit().inc())
                throw default_exception(m.limit().get_cancel_msg());
            if (!eq.active() || !string_tokens(u, eq.m_lhs) || !string_tokens(u, eq.m_rhs))
                continue;
            eqs.push_back(&eq);
            expr_ref lhs(u.str.mk_concat(eq.m_lhs, u.str.mk_string_sort()), m);
            expr_ref rhs(u.str.mk_concat(eq.m_rhs, u.str.mk_string_sort()), m);
            tally_chars(m, u, lhs, freq);
            tally_chars(m, u, rhs, freq);
        }
        svector<std::pair<unsigned, unsigned>> by_freq;
        for (auto const& kv : freq)
            by_freq.push_back(std::make_pair(kv.m_value, kv.m_key));
        std::sort(by_freq.begin(), by_freq.end(),
                  [](auto const& x, auto const& y) {
                      return x.first != y.first ? x.first > y.first : x.second < y.second;
                  });
        unsigned_vector letters;
        for (auto const& p : by_freq) {
            if (letters.size() == 6)
                break;
            letters.push_back(p.second);
        }

        profile_abs abs(m);
        for (unsigned modulus = 2; modulus <= 5; ++modulus) {
            for (unsigned sigma : letters) {
                if (!m.limit().inc())
                    throw default_exception(m.limit().get_cancel_msg());
                abs.begin_pass(modulus, sigma);
                vector<pk_row> rows;
                unsigned full = (1u << modulus) - 1;
                for (auto const* sm : mems) {
                    unsigned mask = abs.residues_in_pass(sm->m_view.m_state);
                    if (mask == full)
                        continue;
                    pk_row row;
                    row.m_mask = mask;
                    row.m_dep = sm->m_dep;
                    scan_side(m, u, sm->m_str, sigma, 1, row);
                    rows.push_back(row);
                }
                if (rows.empty())
                    continue; // Equation-only refutation belongs to the abelian rule.
                for (auto const* eq : eqs) {
                    pk_row row;
                    row.m_mask = 1u;
                    row.m_dep = eq->m_dep;
                    scan_side(m, u, eq->m_lhs, sigma, 1, row);
                    scan_side(m, u, eq->m_rhs, sigma, -1, row);
                    rows.push_back(row);
                }
                unsigned_vector vars;
                u_map<unsigned> slot;
                for (auto const& row : rows)
                    for (auto const& kv : row.m_coeff) {
                        if (kv.m_value % modulus == 0 || slot.contains(kv.m_key))
                            continue;
                        slot.insert(kv.m_key, vars.size());
                        vars.push_back(kv.m_key);
                    }

                unsigned space = 1;
                for (unsigned i = 0; i < vars.size() && space <= 1000000; ++i)
                    space *= modulus;
                if (space > 1000000)
                    continue;

                vector<unsigned_vector> dense;
                unsigned_vector consts;
                for (auto const& row : rows) {
                    unsigned_vector v;
                    v.resize(vars.size(), 0);
                    for (auto const& kv : row.m_coeff) {
                        unsigned idx = 0;
                        if (slot.find(kv.m_key, idx)) {
                            int64_t c = kv.m_value % modulus;
                            if (c < 0)
                                c += modulus;
                            v[idx] = static_cast<unsigned>(c);
                        }
                    }
                    dense.push_back(v);
                    int64_t k = row.m_const % modulus;
                    if (k < 0)
                        k += modulus;
                    consts.push_back(static_cast<unsigned>(k));
                }
                unsigned_vector asg;
                asg.resize(vars.size(), 0);
                bool feasible = false;
                while (true) {
                    if (!m.limit().inc())
                        throw default_exception(m.limit().get_cancel_msg());
                    bool ok = true;
                    for (unsigned i = 0; ok && i < rows.size(); ++i) {
                        unsigned t = consts[i];
                        for (unsigned j = 0; j < vars.size(); ++j)
                            t += dense[i][j] * asg[j];
                        ok = (rows[i].m_mask >> (t % modulus)) & 1;
                    }
                    if (ok) {
                        feasible = true;
                        break;
                    }
                    unsigned j = 0;
                    for (; j < vars.size(); ++j) {
                        if (++asg[j] < modulus)
                            break;
                        asg[j] = 0;
                    }
                    if (j == vars.size())
                        break;
                }
                if (!feasible) {
                    for (auto const& row : rows)
                        dep = m_dm.mk_join(dep, row.m_dep);
                    return true;
                }
            }
        }
        return false;
    }

    // Intentionally not restricted to plain memberships: single-variable
    // reach views must also participate in `m_vw`'s joint feasibility
    // check, or they can bypass incompatible constraints on the same
    // variable.

    void mem_facet::advance_qhead(unsigned head) {
        m_trail.push(value_trail<unsigned>(m_qhead));
        m_qhead = head;
    }

    void mem_facet::advance_bounds_qhead(unsigned head) {
        m_trail.push(value_trail<unsigned>(m_bounds_qhead));
        m_bounds_qhead = head;
    }

    expr_ref str_mem::fact(seq_util& u) const {
        ast_manager& m = u.get_manager();
        sort* s = nullptr;
        VERIFY(u.is_re(m_view.m_state->get_sort(), s));
        expr_ref word(u.str.mk_concat(m_str, s), m);
        if (is_plain())
            return expr_ref(u.re.mk_in_re(word, m_view.m_state), m);
        // Reach is a relation between two exact automaton states, not L(state).
        expr* args[] = { word.get(), m_view.m_state.get(), m_view.m_target.get() };
        return expr_ref(u.mk_skolem(symbol("seq.reach"), 3, args, m.mk_bool_sort()), m);
    }

    void mem_facet::add(str_mem const& sm, symbol const& rule) {
        str_mem added(sm);
        if (m_dm.proofs_enabled() && !added.m_proof)
            added.m_proof = m_dm.mk_proof(rule, added.fact(u), added.m_dep, {});
        m_mems.push_back(added);
        m_trail.push(push_back_trail<str_mem>(m_mems));
        if (is_single_var_plain(added))
            m_vw.add(added.m_str.get(0), added.m_view, added.m_dep, m_mems.size() - 1);
        if (m_witness_extracted)
            set_witness_extracted(false);
    }

    void mem_facet::remove(unsigned idx, symbol const& rule) {
        SASSERT(idx < m_mems.size());
        if (m_dm.proofs_enabled() && m_mems[idx].active())
            m_dm.mk_proof(rule, m.mk_true(), nullptr, { m_mems[idx].m_proof.get() });
        if (m_mems[idx].active())
            m_mems[idx].m_removed_scope = m_trail.get_num_scopes();
        m_trail.push(vector_field_trail<str_mem, bool>(m_mems, idx, &str_mem::m_active));
        m_mems[idx].m_active = false;
    }

    void mem_facet::replace(unsigned idx, expr_ref_vector const& new_str, eq_tree::dep_tracker dep, symbol const& rule) {
        SASSERT(idx < m_mems.size());
        str_mem const& sm = m_mems[idx];
        if (!sm.active())
            return;
        eq_tree::dep_tracker new_dep = m_dm.mk_join(sm.m_dep, dep);
        str_mem replacement(m, new_str, sm.m_view, new_dep);
        if (m_dm.proofs_enabled())
            replacement.m_proof = m_dm.mk_proof(rule, replacement.fact(u), new_dep, { sm.m_proof.get() });
        remove(idx, rule);
        add(replacement, rule);
    }

    void mem_facet::apply_subst(expr* var, expr_ref_vector const& repl, eq_tree::dep_tracker subst_dep) {
        // Snapshot the size: entries appended below (already substituted)
        // must not be revisited by this same pass.
        unsigned n = m_mems.size();
        for (unsigned i = 0; i < n; ++i) {
            str_mem const& sm = m_mems[i];
            if (!sm.active())
                continue;
            bool present = false;
            for (expr* t : sm.m_str)
                if (t == var) { present = true; break; }
            if (!present)
                continue;
            expr_ref_vector new_str(sm.m_str);
            subst_in(new_str, var, repl);
            eq_tree::dep_tracker dep = m_dm.mk_join(sm.m_dep, subst_dep);
            str_mem replacement(m, new_str, sm.m_view, dep);
            if (m_dm.proofs_enabled())
                replacement.m_proof = m_dm.mk_proof(symbol("seq-mem-substitute"), replacement.fact(u), dep,
                                                   { sm.m_proof.get(), m_dm.substitution_proof() });
            remove(i, symbol("seq-mem-substitute"));
            add(replacement, symbol("seq-mem-substitute"));
        }
    }

    void mem_facet::account_stale_views(eq_tree::node& n) {
        bool outer = false;
        for (unsigned idx : m_vw.core_tags()) {
            SASSERT(idx < m_mems.size());
            str_mem const& sm = m_mems[idx];
            if (sm.active())
                continue;
            n.mark_uncacheable();
            outer |= sm.m_removed_scope < m_trail.get_num_scopes();
        }
        if (outer)
            ++m_num_hidden_entailments;
    }

    stx::facet_i* mem_facet::clone(trail_stack& trail) const {
        mem_facet* f = alloc(mem_facet, trail, m, u, m_dm, m_rw, m_ac);
        f->m_mems.append(m_mems);
        f->m_qhead = m_qhead;
        f->m_bounds_qhead = m_bounds_qhead;
        // Re-register active single-variable memberships in the clone's
        // fresh `m_vw`.
        for (unsigned i = 0; i < f->m_mems.size(); ++i) {
            auto const& sm = f->m_mems[i];
            if (sm.active() && is_single_var_plain(sm))
                f->m_vw.add_untrailed(sm.m_str.get(0), sm.m_view, sm.m_dep, i);
        }
        f->m_witness_extracted = m_witness_extracted;
        f->m_witness_phase = m_witness_phase;
        for (auto const& [var, w] : m_witness) {
            f->m_witness_pin.push_back(w);
            f->m_witness.insert(var, w);
        }
        return f;
    }

    bool mem_facet::is_structurally_satisfied() const {
        if (short_witness_pending())
            return false;
        for (auto const& sm : m_mems)
            if (sm.active() && !is_single_var_plain(sm))
                return false;
        return true;
    }

    bool mem_facet::is_satisfied() const {
        return is_structurally_satisfied() &&
            (m_witness_extracted || all_of(m_mems, [](str_mem const& sm) { return !sm.active(); }));
    }

    uint64_t str_mem::hash() const {
        uint64_t h = stx::stx_hash_tag(0x6d656du); // tag: "mem"
        h = stx::stx_hash_ids(h, m_str);
        h = stx::stx_hash_mix(h, static_cast<uint64_t>(m_view.m_state->get_id()));
        h = stx::stx_hash_mix(h, m_view.m_target ? static_cast<uint64_t>(m_view.m_target->get_id()) : 0);
        return h;
    }

    bool str_mem::equals(stx::constraint_i const& other) const {
        auto const* o = dynamic_cast<str_mem const*>(&other);
        return o && m_str == o->m_str && m_view == o->m_view;
    }

    void mem_facet::append_constraints(vector<stx::constraint_i const*>& out) const {
        for (auto const& sm : m_mems)
            if (sm.active())
                out.push_back(&sm);
    }

    namespace {
        class mem_witness_trail : public trail {
            obj_map<expr, expr*>& m_map;
            expr*                 m_var;
            bool                  m_had_prior;
            expr*                 m_prior;
        public:
            mem_witness_trail(obj_map<expr, expr*>& map, expr* var, bool had_prior, expr* prior) :
                m_map(map), m_var(var), m_had_prior(had_prior), m_prior(prior) {}
            void undo() override {
                if (m_had_prior)
                    m_map.insert(m_var, m_prior);
                else
                    m_map.remove(m_var);
            }
        };
    }

    void mem_facet::set_witness_extracted(bool v) {
        m_trail.push(value_trail<bool>(m_witness_extracted));
        m_witness_extracted = v;
    }

    void mem_facet::prefer_short_witness(bool prefer) {
        auto phase = prefer ? witness_phase::short_first : witness_phase::model_fallback;
        if (phase != m_witness_phase) {
            m_trail.push(value_trail<witness_phase>(m_witness_phase));
            m_witness_phase = phase;
        }
    }

    void mem_facet::set_witness(expr* var, expr* w) {
        expr* prior = nullptr;
        bool had_prior = m_witness.find(var, prior);
        m_witness_pin.push_back(w);
        m_trail.push(mem_witness_trail(m_witness, var, had_prior, prior));
        m_witness.insert(var, w);
    }

    bool mem_facet::get_witness(expr* var, expr_ref& w) const {
        if (!m_witness_extracted)
            return false;
        expr* e = nullptr;
        if (!m_witness.find(var, e))
            return false;
        w = e;
        return true;
    }

    void mem_facet::get_witness_model(obj_map<expr, expr*>& subst, expr_ref_vector& pin) const {
        subst.reset();
        pin.reset();
        expr_fast_mark1 seen;
        for (auto const& sm : m_mems) {
            if (!sm.active() || sm.m_str.size() != 1)
                continue;                          // defensive: shouldn't happen when sat
            expr* v = sm.m_str.get(0);
            if (seen.is_marked(v))
                continue;
            seen.mark(v);
            expr_ref w(m);
            if (get_witness(v, w)) {
                subst.insert(v, w);
                pin.push_back(w);
            }
        }
    }

    static bool witness_matches_model_length(seq_util& u, seq_rewriter& rw, solver_facet_i& sf,
                                             expr* var, expr* word) {
        expr_ref length(u.str.mk_length(var), rw.m());
        rational expected, actual;
        // Larger lengths cannot be encoded as indexed loops in the witness query.
        return !sf.value(length, expected) || expected.is_unsigned() ||
            (rw.get_ground_seq_length(word, actual) && actual == expected);
    }

    std::ostream& mem_facet::display(std::ostream& out) const {
        unsigned num_active = 0;
        for (auto const& sm : m_mems)
            if (sm.active())
                ++num_active;
        out << "mem_facet: " << num_active << " membership(s) (" << m_mems.size() << " total incl. inactive)\n";
        for (auto const& sm : m_mems) {
            if (!sm.active())
                continue;
            out << "  ";
            for (expr* t : sm.m_str)
                out << mk_pp(t, m) << " ";
            out << "in state " << seq_util::rex::pp(u.re, sm.m_view.m_state, false);
            if (sm.m_view.is_reach())
                out << " -> " << seq_util::rex::pp(u.re, sm.m_view.m_target, false);
            out << "\n";
        }
        return out;
    }

    // Ask `m_mon` to decide all active plain memberships jointly. Before
    // `check()`, add exact-length assumptions for variables whose length
    // already has a value in the arithmetic sub-solver. These are added as
    // assumptions, not hard facts, so a wrong guess only costs search.
    lbool mem_propagation::solve_monadic_endgame(ambient_ref<eq_tree::node, eq_tree::dep_tracker>& ac, mem_facet& f, eq_tree::dep_tracker& dep) {
        dep = nullptr;
        struct fed_item { expr* term; expr* regex; eq_tree::dep_tracker dep; };
        vector<fed_item> fed;
        // Pin freshly built concatenation terms for this call: `fed` stores
        // only raw expr*.
        expr_ref_vector pinned_terms(m);
        expr_fast_mark2 vars_seen; // can_decide_term's value checks may use mark1.
        ptr_vector<expr> vars;
        for (str_mem const& sm : f.memberships()) {
            if (!sm.active())
                continue;
            // `seq::monadic` only understands whole-language memberships,
            // not reach views. If any active membership is non-plain, fall
            // back to `view_witness` rather than producing only a partial
            // witness map.
            if (!sm.is_plain())
                return l_undef;
            if (sm.m_str.empty())
                continue;
            expr_ref term(u.str.mk_concat(sm.m_str.size(), sm.m_str.data(), sm.m_str[0]->get_sort()), m);
            pinned_terms.push_back(term);
            if (!m_mon.can_decide_term(term))
                return l_undef;
            fed.push_back({term, sm.m_view.m_state.get(), sm.m_dep});
            for (expr* t : sm.m_str) {
                if (u.str.is_unit(t) || vars_seen.is_marked(t))
                    continue;
                vars_seen.mark(t);
                vars.push_back(t);
            }
        }
        if (fed.empty())
            return l_undef;

        vars_seen.reset(); // Solver callbacks may start other fast-mark traversals.
        m_stats.m_num_monadic_asked++;
        auto& sf = ac.solver_facet_ref();
        arith_util& au = sf.get_arith_util();
        assumption_facet& asf = ac.assumption_facet_ref();
        m_mon_trail.push_scope();
        on_scope_exit pop_scratch([&]() { m_mon_trail.pop_scope(1); });
        for (auto const& fi : fed)
            m_mon.add(fi.term, fi.regex, static_cast<void*>(fi.dep));
        for (expr* v : vars) {
            expr_ref len_expr(u.str.mk_length(v), m);
            rational k;
            if (!sf.value(len_expr, k) || !k.is_unsigned())
                continue;
            expr_ref len_eq(m.mk_eq(len_expr, au.mk_int(k)), m);
            eq_tree::dep_tracker cond_dep = asf.add_assumption(len_eq, ac.context(), nullptr, symbol("seq-mem-model-length"), true);
            m_mon.add_len(v, k.get_unsigned(), static_cast<void*>(cond_dep));
        }
        lbool result = m_mon.check();
        if (result == l_false) {
            for (void* d : m_mon.core())
                dep = f.dm().mk_join(dep, static_cast<eq_tree::dep_tracker>(d));
            m_stats.m_num_monadic_refuted++;
        }
        else if (result == l_true) {
            expr_substitution subst(m);
            if (m_mon.materialize_all(subst) != l_true)
                result = l_undef;
            else {
                for (auto const& entry : subst.sub()) {
                    if (!witness_matches_model_length(u, m_rw, sf, &entry.get_key(), entry.get_value())) {
                        result = l_undef;
                        break;
                    }
                }
                if (result == l_true)
                    for (auto const& entry : subst.sub())
                        f.set_witness(&entry.get_key(), entry.get_value());
            }
        }
        return result;
    }

    // NSB code review: also strip trailing units from membership
    // constraints by reversing the regex, taking derivatives, and
    // reversing back. This likely needs explicit handling of derivative
    // ITEs, or propagation must avoid such regexes.
    stx::simplify_result mem_propagation::propagate(eq_tree::node& n) {
        auto ac = get_ambient(n);
        auto& f = ac.mem_facet_ref();
        auto& sf = ac.solver_facet_ref();
        bool changed = false;
        m_stats.m_num_propagate++;
        // Keep literal exclusions in a settled variable's joint language instead
        // of splitting it into unsupported symbolic-character heads.
        if (ac.eq_facet_ref().is_satisfied() && f.is_structurally_satisfied()) {
            auto& df = ac.deq_facet_ref();
            auto star_letter = [&](expr* var, unsigned& letter, eq_tree::dep_tracker& dep) {
                for (auto const& sm : f.memberships()) {
                    expr* body = nullptr, *word = nullptr;
                    zstring text;
                    if (sm.active() && sm.is_plain() && sm.m_str.size() == 1 &&
                        sm.m_str.get(0) == var && u.re.is_star(sm.m_view.m_state, body) &&
                        u.re.is_to_re(body, word) && u.str.is_string(word, text) && text.length() == 1) {
                        letter = text[0];
                        dep = sm.m_dep;
                        return true;
                    }
                }
                return false;
            };
            for (unsigned i = 0; i < df.disequations().size(); ++i) {
                auto const& d = df.disequations()[i];
                if (!d.active())
                    continue;
                unsigned left = 0, right = 0;
                eq_tree::dep_tracker left_dep = nullptr, right_dep = nullptr;
                if (d.m_lhs.size() == 1 && d.m_rhs.size() == 1 &&
                    star_letter(d.m_lhs.get(0), left, left_dep) &&
                    star_letter(d.m_rhs.get(0), right, right_dep) && left != right) {
                    // Disjoint single-letter languages intersect only at epsilon.
                    auto& a = sf.get_arith_util();
                    expr_ref len_left(u.str.mk_length(d.m_lhs.get(0)), m);
                    expr_ref len_right(u.str.mk_length(d.m_rhs.get(0)), m);
                    expr_ref sum(a.mk_add(len_left, len_right), m);
                    expr_ref positive(a.mk_gt(sum, a.mk_int(0)), m);
                    auto dep = f.dm().mk_join(d.m_dep, f.dm().mk_join(left_dep, right_dep));
                    sf.add_constraint(positive, dep, d.m_proof.get(), symbol("seq-mem-disjoint-letter-length"));
                    df.remove_disequation_trailed(i);
                    changed = true;
                    continue;
                }
                auto const* variable = &d.m_lhs;
                auto const* value = &d.m_rhs;
                if (value->size() == 1 && !u.str.is_unit(value->get(0)))
                    std::swap(variable, value);
                if (variable->size() != 1 || u.str.is_unit(variable->get(0)) ||
                    !u.is_string(variable->get(0)->get_sort()))
                    continue;
                expr* v = variable->get(0);
                if (!any_of(f.memberships(), [&](str_mem const& sm) {
                        return sm.active() && sm.m_str.size() == 1 && sm.m_str.get(0) == v;
                    }))
                    continue;
                svector<unsigned> characters;
                for (expr* token : *value) {
                    expr* ch = nullptr;
                    unsigned c;
                    if (!u.str.is_unit(token, ch) || !u.is_const_char(ch, c))
                        break;
                    characters.push_back(c);
                }
                if (characters.empty() || characters.size() != value->size())
                    continue;
                expr_ref literal(u.str.mk_string(zstring(characters.size(), characters.data())), m);
                expr_ref re(u.re.mk_to_re(literal), m);
                re = u.re.mk_complement(re);
                str_mem derived(m, *variable, view::membership(re, m), d.m_dep);
                if (f.dm().proofs_enabled())
                    derived.m_proof = f.dm().mk_proof(symbol("seq-mem-exclude-literal"), derived.fact(u), d.m_dep,
                                                    { d.m_proof.get() });
                f.add(derived, symbol("seq-mem-exclude-literal"));
                df.remove_disequation_trailed(i);
                changed = true;
            }
        }
        eq_tree::dep_tracker letter_dep = nullptr;
        if (f.check_letter_conflict(ac.eq_facet_ref(), letter_dep)) {
            ++m_stats.m_num_letter_refuted;
            n.set_conflict(stx::br_plugin_base, letter_dep);
            return stx::simplify_result::conflict;
        }
        // Check length consequences before derivative products or witness search.
        for (unsigned i = f.qhead(); i < f.memberships().size(); ++i) {
            auto const& sm = f.memberships()[i];
            if (!sm.active() || !sm.is_plain())
                continue;
            arith_util& a = sf.get_arith_util();
            unsigned lo = u.re.min_length(sm.m_view.m_state);
            unsigned hi = u.re.max_length(sm.m_view.m_state);
            if (lo > 0 || hi < UINT_MAX) {
                expr_ref len_str(a.mk_int(0), m);
                for (expr* t : sm.m_str) {
                    expr_ref tok_len(u.str.is_unit(t) ? (expr*)a.mk_int(1) : (expr*)u.str.mk_length(t), m);
                    len_str = a.mk_add(len_str, tok_len);
                }
                if (lo > 0) {
                    expr_ref bound(a.mk_ge(len_str, a.mk_int(lo)), m);
                    sf.add_constraint(bound, sm.m_dep, sm.m_proof.get(), symbol("seq-mem-min-length"));
                }
                if (hi < UINT_MAX) {
                    expr_ref bound(a.mk_le(len_str, a.mk_int(hi)), m);
                    sf.add_constraint(bound, sm.m_dep, sm.m_proof.get(), symbol("seq-mem-max-length"));
                }
            }
            sort* seq_sort = nullptr;
            VERIFY(u.is_re(sm.m_view.m_state->get_sort(), seq_sort));
            expr_ref term(u.str.mk_concat(sm.m_str, seq_sort), m);
            expr_ref regex(sm.m_view.m_state, m);
            // Normalize keys before assigning DFS-indexed counters: later
            // rewriting must not merge counters from different traversals.
            m_th_rw(term);
            m_th_rw(regex);
            expr_ref_vector lemmas(m);
            if (m_lengths.encode_length_set(term, regex, lemmas)) {
                for (expr* e : lemmas) {
                    expr_ref lemma(e, m);
                    m_th_rw(lemma);
                    if (!m.is_true(lemma)) {
                        if (sf.add_constraint(lemma, sm.m_dep, sm.m_proof.get(), symbol("seq-mem-length-set")))
                            ++m_stats.m_num_length_axioms;
                    }
                }
            }
        }
        if (sf.has_conflict()) {
            n.set_conflict(stx::br_plugin_base, sf.conflict_dep());
            return stx::simplify_result::conflict;
        }
        // Every active single-variable membership is registered with
        // `f.vw()` as it is added. Check their joint feasibility here,
        // before the structural checks below. Disabling
        // `smt.seq.regex_precheck` only skips this early check.
        bool feasible_views = false;
        if (ac.fparams().m_seq_regex_precheck) {
            view_witness& vw = f.vw();
            f.reset_vw_budget();
            lbool r = vw.check();
            if (r == l_false) {
                eq_tree::dep_tracker dep = nullptr;
                for (void* d : vw.core())
                    dep = f.dm().mk_join(dep, static_cast<eq_tree::dep_tracker>(d));
                f.account_stale_views(n);
                n.set_conflict(stx::br_plugin_base, dep);
                return stx::simplify_result::conflict;
            }
            feasible_views = r == l_true;
        }
        // Incremental scan over `[qhead, memberships().size())`. Pending
        // entries are only revisited if they are later replaced by a fresh
        // appended entry, so advancing `qhead` past everything seen here is
        // sound.
        unsigned head = f.qhead();
        while (head < f.memberships().size()) {
            unsigned i = head++;
            auto const& sm = f.memberships()[i];
            if (!sm.active())
                continue;
            if (sm.is_view())
                continue;
            expr_ref word(m);
            rational ground_length;
            if (!sm.m_str.empty() &&
                (sm.m_str.size() > 256 ||
                 any_of(sm.m_str, [&](expr* token) { return !u.str.is_unit(token); })))
                word = u.str.mk_concat(sm.m_str, sm.m_str.get(0)->get_sort());
            if (word && m_rw.get_ground_seq_length(word, ground_length)) {
                // Avoid repeatedly slicing a long concatenation of individual units.
                if (sm.m_str.size() > 256)
                    m_th_rw(word);
                regex_witness checker(m_rw);
                lbool accepted = checker.accepts(word, sm.m_view.m_state);
                if (accepted == l_false) {
                    n.set_conflict(stx::br_plugin_base, sm.m_dep);
                    return stx::simplify_result::conflict;
                }
                if (accepted == l_true) {
                    f.remove(i, symbol("seq-mem-ground-accept"));
                    changed = true;
                    continue;
                }
            }
            expr_ref cur(sm.m_view.m_state, m_rw.m());
            bool bad = false;
            expr* elem = nullptr;
            for (auto t : sm.m_str) {
                if (!u.str.is_unit(t)) { 
                    bad = true; 
                    break; 
                }
                VERIFY(u.str.is_unit(t, elem));
                // Keep concrete witness checks factored instead of distributing intersections over unions.
                cur = m.is_value(elem) ?
                    m_rw.get_derive()(derivative_kind::brzozowski_t, elem, cur) :
                    m_rw.mk_derivative(elem, cur);
                if (u.re.is_empty(cur)) {
                    n.set_conflict(stx::br_plugin_base, sm.m_dep);
                    return stx::simplify_result::conflict;
                }
            }
            #if 0 
            // Also strip trailing units by reversing the regex, taking
            // derivatives, then reversing back.
            if (bad) {
                SASSERT(!sm.m_str.empty());
                auto rcur = cur;
                rcur = u.rex.mk_reverse(rcur);
                for (unsigned i = sm.m_str.size(); i-- > 0; ) {
                    auto t = sm.m_str.get(i);
                    if (!u.str.is_unit(t, elem))
                        break;
                
                    rcur = m_rw.mk_derivative(elem, rcur);
                    if (u.re.is_empty(rcur)) {
                        n.set_conflict(stx::br_plugin_base, sm.m_dep);
                        return stx::simplify_result::conflict;
                    }
                }
                cur = u.rex.mk_reverse(rcur);
                // simplify it too?
            }
            #endif

            // string was all characters
            if (!bad) {
                expr_ref nb = m_rw.is_nullable(cur);
                if (m_rw.m().is_false(nb)) {
                    n.set_conflict(stx::br_plugin_base, sm.m_dep);
                    return stx::simplify_result::conflict;
                }
                if (m_rw.m().is_true(nb)) {
                    f.remove(i, symbol("seq-mem-nullable"));
                    changed = true;
                    continue;
                }
                ac.solver_facet_ref().add_constraint(nb, sm.m_dep, sm.m_proof.get(), symbol("seq-mem-nullable"));
                ac.assumption_facet_ref().add_assumption(nb, ac.context(), sm.m_proof.get(), symbol("seq-mem-nullable"));
                f.remove(i, symbol("seq-mem-nullable"));
                changed = true;
                continue;
            }
            if (feasible_views && f.is_single_var_plain(sm))
                continue;
            auto live = f.live().reachable_live(sm.m_view);
            if (live.is_dead() || seq::is_dead(sm.m_view, m_rw)) {
                n.set_conflict(stx::br_plugin_base, sm.m_dep);
                return stx::simplify_result::conflict;
            }
        }
        if (head != f.qhead()) {
            f.advance_qhead(head);
            changed = true;
        }
        // Witnesses commit model-selected lengths. Keep feasibility checks
        // above active, but postpone these choices until word constraints settle.
        if (m_extract_witness && f.is_structurally_satisfied() &&
            ac.eq_facet_ref().is_satisfied() &&
            ac.deq_facet_ref().is_satisfied()) {
            if (!f.witness_extracted() && !f.memberships().empty()) {
                // Try a bounded arithmetic model before materializing a large,
                // incidental length. The leaf split retains the original
                // exact-length construction as its unchanged fallback.
                if (ac.fparams().m_seq_monadic_leaf && !f.model_witness_fallback()) {
                    for (auto const& sm : f.memberships()) {
                        if (!sm.active() || sm.m_str.size() != 1)
                            continue;
                        expr_ref length(u.str.mk_length(sm.m_str.get(0)), m);
                        rational k;
                        if (sf.value(length, k) && k > rational(256)) {
                            f.prefer_short_witness(true);
                            // Commit the phase change so the earlier length-bounding
                            // split is revisited instead of rolling back this request.
                            return stx::simplify_result::proceed;
                        }
                    }
                }
                bool handled = false;
                if (ac.fparams().m_seq_mem_monadic_endgame) {
                    eq_tree::dep_tracker mdep = nullptr;
                    lbool mr = solve_monadic_endgame(ac, f, mdep);
                    if (mr == l_false) {
                        n.set_conflict(stx::br_plugin_base, mdep);
                        return stx::simplify_result::conflict;
                    }
                    if (mr == l_true) {
                        f.set_witness_extracted();
                        changed = true;
                        handled = true;
                    }
                    // `l_undef`: fall back to `view_witness`.
                }
                if (!handled) {
                view_witness& vw = f.vw();

                // Force witness search to respect exact known lengths from
                // the local arithmetic sub-solver. Keep this guess only if it
                // yields witnesses: the root has no trail scope, so a refuted
                // guess would replay its conflict in every final check.
                unsigned num_views = vw.size();
                on_scope_exit drop_guesses([&]() {
                    vw.set_enable_witness(false);
                    vw.shrink(num_views);
                });
                struct len_req { expr* v; unsigned len; };
                vector<len_req> lens;
                {
                    expr_mark seen;
                    auto& sf = ac.solver_facet_ref();
                    for (auto const& sm : f.memberships()) {
                        if (!sm.active() || sm.m_str.size() != 1)
                            continue;
                        expr* v = sm.m_str.get(0);
                        if (seen.is_marked(v))
                            continue;
                        seen.mark(v);
                        expr_ref len_expr(u.str.mk_length(v), m);
                        rational k;
                        if (sf.value(len_expr, k) && k.is_unsigned())
                            lens.push_back({v, k.get_unsigned()});
                    }
                }
                arith_util& au = ac.solver_facet_ref().get_arith_util();
                auto mk_len_eq = [&](len_req const& req) {
                    expr_ref len(u.str.mk_length(req.v), m);
                    expr_ref value(au.mk_int(req.len), m);
                    return expr_ref(m.mk_eq(len, value), m);
                };
                auto mk_exact_len = [&](len_req const& req) {
                    app* full_char = u.re.mk_full_char(u.re.mk_re(req.v->get_sort()));
                    return expr_ref(u.re.mk_loop_proper(full_char, req.len, req.len), m);
                };
                for (auto const& req : lens) {
                    eq_tree::dep_tracker cond_dep = ac.add_conditional_dep(mk_len_eq(req), true);
                    vw.add_untrailed(req.v, view::membership(mk_exact_len(req), m), static_cast<void*>(cond_dep));
                }

                vw.set_enable_witness(true);
                f.reset_vw_budget();
                lbool r = vw.check();
                if (r == l_false) {
                    eq_tree::dep_tracker dep = nullptr;
                    for (void* d : vw.core())
                        dep = f.dm().mk_join(dep, static_cast<eq_tree::dep_tracker>(d));
                    // Before drop_guesses resets the core.
                    f.account_stale_views(n);
                    n.set_conflict(stx::br_plugin_base, dep);
                    return stx::simplify_result::conflict;
                }
                if (r == l_true) {
                    expr_mark seen;
                    expr_ref_pair_vector witnesses(m);
                    bool valid_lengths = true;
                    for (auto const& sm : f.memberships()) {
                        if (!sm.active() || sm.m_str.size() != 1)
                            continue;
                        expr* v = sm.m_str.get(0);
                        if (seen.is_marked(v))
                            continue;
                        seen.mark(v);
                        expr_ref w = vw.materialize_witness(v);
                        if (!witness_matches_model_length(u, m_rw, sf, v, w)) {
                            valid_lengths = false;
                            break;
                        }
                        witnesses.push_back(v, w);
                    }
                    if (valid_lengths) {
                        for (auto const& [v, w] : witnesses)
                            f.set_witness(v, w);
                        f.set_witness_extracted();
                        changed = true;
                        vw.shrink(num_views);
                        for (auto const& req : lens) {
                            eq_tree::dep_tracker dep = ac.assumption_facet_ref().add_assumption(
                                mk_len_eq(req), ac.context(), nullptr, symbol("seq-mem-model-length"), true);
                            vw.add(req.v, view::membership(mk_exact_len(req), m), static_cast<void*>(dep));
                        }
                        num_views = vw.size(); // drop_guesses must keep the trailed views
                    }
                }
            }
            }
        }
        if (!changed) {
            m_stats.m_num_propagate--;
            return stx::simplify_result::noop;
        }
        return f.is_satisfied() ? stx::simplify_result::satisfied : stx::simplify_result::proceed;
    }

    scoped_ptr<eq_tree::split_iterator_i> mem_witness_split::split(
        eq_tree::node& n, unsigned, eq_tree::edge& out, bool& has_more, bool& committed) {
        has_more = committed = false;
        auto ac = get_ambient(n);
        auto& f = ac.mem_facet_ref();
        if (f.witness_extracted() || f.memberships().empty() ||
            !f.is_structurally_satisfied() ||
            !ac.eq_facet_ref().is_satisfied() ||
            !ac.deq_facet_ref().is_satisfied())
            return nullptr;
        auto result = m_propagation.propagate(n);
        if (result == stx::simplify_result::conflict || result == stx::simplify_result::noop)
            return nullptr;
        out = eq_tree::edge(name(), nullptr, true, 0);
        has_more = committed = true;
        return nullptr;
    }


    // A power token with symbolic exponent at a directional end of a membership's string.
    static bool find_peel_mem_trigger(power_facet const& f, mem_facet const& mf, arith_util& a,
                                           unsigned& mem_idx, bool& fwd, unsigned& pow_idx,
                                           eq_tree::dep_tracker& dep) {
        for (unsigned i = 0; i < mf.memberships().size(); ++i) {
            str_mem const& sm = mf.memberships()[i];
            if (!sm.active())
                continue;
            auto const& ts = sm.m_str;
            if (ts.empty())
                continue;
            for (bool f2 : {true, false}) {
                expr* tok = f2 ? ts.get(0) : ts.back();
                unsigned pidx;
                if (!f.find_power(tok, pidx))
                    continue;
                rational v;
                if (a.is_numeral(f.powers()[pidx].m_n, v))
                    continue; // resolved directly by power_propagation
                mem_idx = i;
                fwd = f2;
                pow_idx = pidx;
                dep = sm.m_dep;
                return true;
            }
        }
        return false;
    }

    bool power_peel_mem::iterator::next(eq_tree::edge& out) {
        if (m_done)
            return false;
        m_done = true;

        auto ac = get_ambient(m_n);
        auto& f = ac.power_facet_ref();
        auto& mf = ac.mem_facet_ref();
        if (m_pow_idx >= f.powers().size() || !f.powers()[m_pow_idx].active()
            || m_mem_idx >= mf.memberships().size() || !mf.memberships()[m_mem_idx].active())
            return false; // defensive; obligation/membership discharged by another route

        str_power p = f.powers()[m_pow_idx]; // copy: broadcast_subst may reallocate m_pows

        // Branch 2 (the remaining alternative once branch 1 - "n<=0",
        // materialized by split() itself - has been offered): n >= 1,
        // peel one copy: U^n -> U . U^(n-1) (nested power, same
        // directional end), broadcast to every occurrence of U^n.
        expr_ref n_minus_1(a.mk_sub(p.m_n, a.mk_int(1)), m);
        expr_ref nested_pow(u.str.mk_power(p.m_s, n_minus_1), m);
        expr_ref_vector base(m);
        u.str.get_concat_units(p.m_s, base);
        expr_ref_vector repl(m);
        if (m_fwd) { repl.append(base); repl.push_back(nested_pow.get()); }
        else       { repl.push_back(nested_pow.get()); repl.append(base); }

        expr_ref condition(a.mk_ge(p.m_n, a.mk_int(1)), m);
        proof_ref choice(m);
        if (mf.dm().proofs_enabled())
            choice = mf.dm().mk_proof(symbol("seq-mem-power-positive-split"), condition, m_dep, {});
        broadcast_subst(m_n, p.m_e, repl, m_dep, p.m_proof.get(), symbol("seq-mem-power-peel"));
        ac.solver_facet_ref().add_constraint(condition, m_dep, choice.get(), symbol("seq-mem-power-positive-split"));

        out = eq_tree::edge("power-peel-mem:n>=1", m_dep, false, 0);
        return true;
    }

    scoped_ptr<eq_tree::split_iterator_i> power_peel_mem::split(eq_tree::node& n, unsigned cost, eq_tree::edge& out, bool& has_more, bool& committed) {
        has_more = false;
        committed = false;
        auto ac = get_ambient(n);
        auto& f = ac.power_facet_ref();
        auto& mf = ac.mem_facet_ref();

        unsigned mem_idx, pow_idx;
        bool fwd;
        eq_tree::dep_tracker dep;
        if (!find_peel_mem_trigger(f, mf, a, mem_idx, fwd, pow_idx, dep))
            return nullptr;
        has_more = true;

        str_power p = f.powers()[pow_idx]; // copy: broadcast_subst may reallocate m_pows

        // Branch 1 (first, immediately materialized): n <= 0, U^n := epsilon
        expr_ref_vector empty(m);
        expr_ref condition(a.mk_le(p.m_n, a.mk_int(0)), m);
        proof_ref choice(m);
        if (mf.dm().proofs_enabled())
            choice = mf.dm().mk_proof(symbol("seq-mem-power-empty-split"), condition, dep, {});
        broadcast_subst(n, p.m_e, empty, dep, p.m_proof.get(), symbol("seq-mem-power-empty"));
        ac.solver_facet_ref().add_constraint(condition, dep, choice.get(), symbol("seq-mem-power-empty-split"));

        iterator* it = alloc(iterator, n, mem_idx, fwd, pow_idx, dep, m, u, a);
        out = eq_tree::edge("power-peel-mem:n<=0", dep, true, 0);
        committed = true;
        m_stats.m_num_splits++;
        return it;
    }

    // ---- word recognizers and word_template_propagation -----------------------------

    // r denotes the single word w.
    static bool is_word_regex(seq_util& u, expr* r, zstring& w) {
        expr* s = nullptr, *r1 = nullptr, *r2 = nullptr;
        zstring w2;
        if (u.re.is_to_re(r, s))
            return u.str.is_string(s, w);
        if (u.re.is_epsilon(r)) {
            w = zstring();
            return true;
        }
        if (u.re.is_concat(r, r1, r2) && is_word_regex(u, r1, w) && is_word_regex(u, r2, w2)) {
            w = w + w2;
            return true;
        }
        return false;
    }

    // r is body{lo,hi} (hi = UINT_MAX: unbounded): star, plus, opt, loop or eps|body.
    static bool is_repeat(seq_util& u, expr* r, expr*& body, unsigned& lo, unsigned& hi) {
        expr* r1 = nullptr, *r2 = nullptr;
        lo = 0;
        hi = UINT_MAX;
        if (u.re.is_star(r, body) || u.re.is_loop(r, body, lo) || u.re.is_loop(r, body, lo, hi))
            return true;
        if (u.re.is_plus(r, body)) {
            lo = 1;
            return true;
        }
        hi = 1;
        if (u.re.is_opt(r, body))
            return true;
        if (u.re.is_union(r, r1, r2) && (u.re.is_epsilon(r1) || u.re.is_epsilon(r2))) {
            body = u.re.is_epsilon(r1) ? r2 : r1;
            return true;
        }
        return false;
    }

    bool is_word_power(zstring const& s, zstring& w) {
        if (s.length() == 0)
            return true;
        if (w.length() == 0)
            w = s;
        if (s.length() % w.length() != 0)
            return false;
        for (unsigned i = 0; i < s.length(); ++i) {
            if (s[i] != w[i % w.length()])
                return false;
        }
        return true;
    }

    bool is_in_word_star(seq_util& u, expr* r, zstring& w) {
        expr* r1 = nullptr, *r2 = nullptr;
        unsigned lo = 0, hi = 0;
        zstring s;
        if (is_word_regex(u, r, s))
            return is_word_power(s, w);
        if (is_repeat(u, r, r1, lo, hi))
            return is_in_word_star(u, r1, w);
        if (u.re.is_concat(r, r1, r2) || u.re.is_union(r, r1, r2))
            return is_in_word_star(u, r1, w) && is_in_word_star(u, r2, w);
        return false;
    }

    // A piece w^k, lo <= k <= hi (hi = UINT_MAX: unbounded), of a word template.
    struct word_piece { zstring w; unsigned lo; unsigned hi; };

    // r is a concatenation of words and w*, w+, w?, w{lo,hi} for words w.
    static bool is_word_template(seq_util& u, expr* r, vector<word_piece>& pieces) {
        expr* r1 = nullptr, *r2 = nullptr;
        unsigned lo = 1, hi = 1;
        zstring w;
        if (u.re.is_concat(r, r1, r2))
            return is_word_template(u, r1, pieces) && is_word_template(u, r2, pieces);
        if (!is_word_regex(u, r, w) && (!is_repeat(u, r, r1, lo, hi) || lo > hi || !is_word_regex(u, r1, w)))
            return false;
        if (w.length() > 0)
            pieces.push_back({ w, lo, hi });
        return true;
    }

    // r only constrains the length, e.g. a forwarded bound (allchar){lo,hi}.
    static bool is_length_only(seq_util& u, expr* r) {
        expr* r1 = nullptr, *r2 = nullptr;
        unsigned lo = 0, hi = 0;
        if (u.re.is_full_char(r) || u.re.is_full_seq(r))
            return true;
        if (u.re.is_concat(r, r1, r2))
            return is_length_only(u, r1) && is_length_only(u, r2);
        return is_repeat(u, r, r1, lo, hi) && is_length_only(u, r1);
    }

    stx::simplify_result word_template_propagation::propagate(eq_tree::node& n) {
        m_stats.m_num_propagate++;
        auto ac = get_ambient(n);
        auto& mf = ac.mem_facet_ref();
        auto& ef = ac.eq_facet_ref();
        auto const& mems = mf.memberships();
        vector<std::pair<unsigned, vector<word_piece>>> cands;
        bool_vector is_cand(mems.size(), false);
        for (unsigned i = 0; i < mems.size(); ++i) {
            str_mem const& sm = mems[i];
            vector<word_piece> pieces;
            if (!sm.active() || !sm.is_plain() || !mf.is_single_var_plain(sm) ||
                !is_word_template(u, sm.m_view.m_state, pieces) ||
                all_of(pieces, [](word_piece const& p) { return p.lo == p.hi; }))
                continue;
            uint64_t fixed = 0;
            for (auto const& p : pieces) {
                fixed += static_cast<uint64_t>(p.lo) * p.w.length();
            }
            if (fixed > 1000)
                continue;
            cands.push_back({ i, std::move(pieces) });
            is_cand[i] = true;
        }
        if (cands.empty())
            return stx::simplify_result::noop;

        // Components of the variables (also in power bases) of the active
        // constraints; those joined with `dirty` keep their memberships.
        basic_union_find uf;
        obj_map<expr, unsigned> ids;
        unsigned const dirty = uf.mk_var();
        auto unite = [&](expr_ref_vector const& ts, unsigned rep) {
            for (expr* t : ts) {
                expr_ref_vector units(m);
                expr* s = nullptr, *k = nullptr;
                if (u.str.is_power(t, s, k))
                    u.str.get_concat_units(s, units);
                else
                    units.push_back(t);
                for (expr* v : units) {
                    unsigned id;
                    if (!ac.is_var(v) || u.str.is_string(v))
                        continue;
                    if (!ids.find(v, id))
                        ids.insert(v, id = uf.mk_var());
                    if (rep == UINT_MAX)
                        rep = id;
                    else
                        uf.merge(rep, id);
                }
            }
            return rep;
        };
        for (auto const& eq : ef.equations()) {
            if (eq.active())
                unite(eq.m_rhs, unite(eq.m_lhs, UINT_MAX));
        }
        // Not-contains is weak on powers with symbolic exponents.
        for (auto const& nc : ac.ncontains_facet_ref().ncontains()) {
            if (nc.active())
                unite(nc.m_needle, unite(nc.m_haystack, dirty));
        }
        for (unsigned i = 0; i < mems.size(); ++i) {
            str_mem const& sm = mems[i];
            if (sm.active() && !is_cand[i] && !(sm.is_plain() && is_length_only(u, sm.m_view.m_state)))
                unite(sm.m_str, dirty);
        }

        bool changed = false;
        auto& sf = ac.solver_facet_ref();
        auto& pf = ac.power_facet_ref();
        for (auto const& [i, pieces] : cands) {
            str_mem const& sm = mems[i];
            expr* x = sm.m_str.get(0);
            unsigned id;
            if (!sm.active() || (ids.find(x, id) && uf.find(id) == uf.find(dirty)))
                continue;
            expr_ref_vector rhs(m);
            for (auto const& p : pieces) {
                expr_ref word(u.str.mk_string(p.w), m);
                for (unsigned j = 0; j < p.lo; ++j) {
                    u.str.get_concat_units(word, rhs);
                }
                if (p.lo == p.hi)
                    continue;
                expr_ref pos(a.mk_int(rhs.size()), m);
                expr_ref k(ac.mk_fresh_var("word-template-n", a.mk_int(), { x, sm.m_view.m_state, pos }), m);
                expr_ref power(u.str.mk_power(word, k), m);
                sf.add_constraint(a.mk_ge(k, a.mk_int(0)), sm.m_dep, sm.m_proof.get(), symbol("seq-mem-word-template-lower"));
                if (p.hi != UINT_MAX)
                    sf.add_constraint(a.mk_le(k, a.mk_int(rational(p.hi - p.lo))), sm.m_dep,
                                      sm.m_proof.get(), symbol("seq-mem-word-template-upper"));
                pf.add_power(power, word, k, sm.m_dep);
                rhs.push_back(power);
            }
            expr_ref_vector lhs(m, 1, &x);
            mf.remove(i, symbol("seq-mem-word-template"));
            ef.add_equation(lhs, rhs, sm.m_dep, sm.m_proof.get(), symbol("seq-mem-word-template"));
            m_stats.m_num_rewrites++;
            changed = true;
        }
        return changed ? stx::simplify_result::proceed : stx::simplify_result::noop;
    }

    // ---- mem_char_split -------------------------------------------------------------

    bool mem_char_split::iterator::next(eq_tree::edge& out) {
        if (m_next >= m_cofactors.size())
            return false;
        auto [guard, target] = m_cofactors.get(m_next++);
        ast_manager& m = m_ch.get_manager();
        var_subst sub(m);
        auto ac = get_ambient(m_n);
        auto& mf = ac.mem_facet_ref();
        expr_ref condition(sub(guard, m_ch), m);
        proof_ref choice(m);
        if (mf.dm().proofs_enabled())
            choice = mf.dm().mk_proof(symbol("seq-mem-char-split"), condition, m_dep, {});
        ac.add_assumption(condition, m_dep, choice.get(), symbol("seq-mem-char-split"));
        str_mem derived(m, m_rest, view(target, m_target, m), m_dep);
        if (mf.dm().proofs_enabled())
            derived.m_proof = mf.dm().mk_proof(symbol("seq-mem-derivative"), derived.fact(mf.get_seq_util()), m_dep,
                                             { mf.memberships()[m_idx].m_proof.get() });
        mf.remove(m_idx, symbol("seq-mem-derivative"));
        mf.add(derived, symbol("seq-mem-derivative"));
        out = eq_tree::edge("mem-char", m_dep, true, 0);
        return true;
    }

    scoped_ptr<eq_tree::split_iterator_i> mem_char_split::split(eq_tree::node& n, unsigned cost, eq_tree::edge& out, bool& has_more, bool& committed) {
        has_more = false;
        committed = false;
        auto& mf = get_ambient(n).mem_facet_ref();
        for (unsigned idx = 0; idx < mf.memberships().size(); ++idx) {
            str_mem const& sm = mf.memberships()[idx];
            if (!sm.active())
                continue;
            expr* ch = nullptr;
            unsigned k = 0;
            for (; k < sm.m_str.size() && u.str.is_unit(sm.m_str.get(k), ch) && m.is_value(ch); ++k)
                ;
            if (k == sm.m_str.size() || !u.str.is_unit(sm.m_str.get(k), ch))
                continue;
            expr_ref r(sm.m_view.m_state, m);
            for (unsigned i = 0; r && i < k; ++i) {
                expr* e = to_app(sm.m_str.get(i))->get_arg(0);
                expr_ref s = mf.live().step(r, e);
                r = s || sm.m_view.m_target ? s : m_rw.mk_derivative(e, r);
            }
            if (!r)
                continue;
            expr_ref_pair_vector cofactors(m_rw.get_derive().get_cached_cofactors(transition_mode::brzozowski_tm, r));
            if (cofactors.empty()) {
                n.set_conflict(stx::br_plugin_base, sm.m_dep);
                return nullptr;
            }
            expr_ref_vector rest(m);
            rest.append(sm.m_str.size() - k - 1, sm.m_str.data() + k + 1);
            scoped_ptr<iterator> it(alloc(iterator, n, idx, expr_ref(ch, m), rest, cofactors, sm.m_view.m_target, sm.m_dep));
            VERIFY(it->next(out));
            committed = true;
            m_stats.m_num_splits++;
            return it.detach();
        }
        return nullptr;
    }

    // ---- mem_split ------------------------------------------------------------------

    bool mem_split::out_of_budget() {
        if (m_budget == 0) {
            m_giveup = true;
            return true;
        }
        if (!m.inc()) {
            m_giveup = true;
            return true;
        }
        --m_budget;
        return false;
    }

    // Reach views need live_states::step; mk_derivative only without a target.
    expr* mem_split::der_elem(expr* r, expr* elem) {
        expr* d = nullptr;
        if (!m_der_cache.find(r, elem, d)) {
            expr_ref s = m_live.step(r, elem);
            m_pin.push_back(r);
            m_pin.push_back(elem);
            if (s)
                m_pin.push_back(s);
            m_der_cache.insert(r, elem, s.get());
            d = s.get();
        }
        if (d || m_target)
            return d;
        if (!m_sym_der_cache.find(r, elem, d)) {
            expr_ref s(m);
            m_thrw(m_rw.mk_derivative(elem, r), s);
            m_pin.push_back(s);
            m_sym_der_cache.insert(r, elem, s.get());
            d = s.get();
        }
        return d;
    }

    lbool mem_split::nullable(expr* r) {
        lbool i = re().get_info(r).nullable;
        if (i != l_undef)
            return i;
        expr_ref nb = m_rw.is_nullable(r);
        if (m.is_true(nb))
            return l_true;
        if (m.is_false(nb))
            return l_false;
        return l_undef;
    }

    lbool mem_split::final_accepts(expr* r) {
        if (m_target)
            return r == m_target ? l_true : l_false;
        return nullable(r);
    }

    bool mem_split::can_decide(expr_ref_vector const& str) {
        expr* v = nullptr;
        return any_of(str, [&](expr* e) { return u.str.is_unit(e, v) && !m.is_value(v); });
    }

    void mem_split::reset_search() {
        m_atoms.reset();
        m_stack.reset();
        m_branch.reset();
        m_giveup = false;
        m_any_undef = false;
        m_pos_i = 0;
        m_pos_R = nullptr;
        m_target = nullptr;
        ++m_gen;
    }

    lbool mem_split::advance_pos() {
        while (true) {
            if (m_pos_i == FINAL_POS)
                return l_true;
            if (out_of_budget())
                return l_undef;
            if (m_pos_i == m_atoms.size())
                return final_accepts(m_pos_R);
            expr* elem = nullptr;
            if (!u.str.is_unit(m_atoms.get(m_pos_i), elem))
                return l_true;                 // variable atom
            expr* d = der_elem(m_pos_R, elem);
            if (!d)
                return l_undef;
            if (re().is_empty(d))
                return l_false;
            m_pos_R = d;
            ++m_pos_i;
        }
    }

    bool mem_split::push_frame() {
        if (m_pos_i == FINAL_POS || m_pos_i == m_atoms.size())
            return false;
        SASSERT(!u.str.is_unit(m_atoms.get(m_pos_i)));
        frame f;
        f.i = m_pos_i;
        f.R = m_pos_R;
        f.next = 0;
        f.last_atom = (m_pos_i + 1 == m_atoms.size());
        m_stack.push_back(f);
        return true;
    }

    bool mem_split::commit_next(frame& f) {
        if (re().is_empty(f.R))
            return false;
        expr_ref var(m_atoms.get(f.i), m);
        // The acceptance view for f.R: reaching m_target when the
        // membership being decomposed is itself a reach view, plain
        // membership (nullability) otherwise. Used both as the
        // final-atom branch's own view below, and to prune/filter
        // candidate intermediate states via reachable_live() by that
        // same condition - using a plain membership view unconditionally
        // there would prune by nullability even when the real target is
        // m_target, wrongly dropping a state that only leads to
        // m_target (never a nullable state) from the live frontier, and
        // silently losing a genuine satisfying branch.
        view goal = m_target ? view::reach(f.R, m_target, m) : view::membership(f.R, m);
        while (true) {
            expr* target = nullptr;
            view v(m);
            if (f.last_atom) {
                if (f.next++ > 0)
                    return false;
                v = goal;
            }
            else {
                auto live = m_live.reachable_live(goal);
                target = live.at(f.next++);
                if (!target) {
                    if (live.failed())
                        m_any_undef = true;
                    return false;
                }
                v = view::reach(f.R, target, m);
            }
            m_branch.push_back(elem(var, v));
            if (f.last_atom)
                m_pos_i = FINAL_POS;
            else {
                m_pos_i = f.i + 1;
                m_pos_R = target;
            }
            lbool adv = advance_pos();
            if (adv == l_true)
                return true;
            if (adv == l_undef)
                m_any_undef = true;
            m_branch.pop_back();
            if (m_giveup)
                return false;
            // else: retry the next candidate for this frame
        }
    }

    lbool mem_split::run_search(bool backtrack) {
        while (true) {
            if (m_giveup)
                return l_undef;
            if (backtrack) {
                if (m_stack.empty())
                    return m_any_undef ? l_undef : l_false;
                m_branch.pop_back();
                backtrack = false;             // commit_next re-seats the position
            }
            else if (!push_frame())
                return l_true;                 // leaf: m_branch holds the full branch
            if (!commit_next(m_stack.back())) {
                m_stack.pop_back();
                backtrack = true;
            }
        }
    }

    mem_split::iterator mem_split::iterate(expr_ref_vector const& str, view const& v) {
        reset_search();
        if (can_decide(str)) {
            m_giveup = true;
            return iterator(*this);
        }
        m_atoms.append(str);
        m_pin.push_back(v.m_state);
        m_pos_i = 0;
        m_pos_R = v.m_state;
        m_target = v.m_target;
        if (m_target)
            m_pin.push_back(m_target);
        m_budget = m_budget_limit;
        m_init_result = advance_pos();
        // advance_pos() can return l_undef straight from nullable() (a
        // string of concrete units whose final state's nullability the
        // rewriter could not decide), before any commit_next() call ever
        // runs - the only other caller of advance_pos(), which does set
        // m_any_undef on l_undef itself. Without this, iterator::next()
        // returning false here would look identical to a genuine
        // refutation to gave_up()'s callers (see mem_monadic_split::
        // split()), misreporting an undecided membership as UNSAT.
        if (m_init_result == l_undef)
            m_any_undef = true;
        return iterator(*this);
    }

    bool mem_split::iterator::next(branch& out) {
        if (m_gen != m_e->m_gen)
            return false;
        lbool r;
        if (!m_started) {
            m_started = true;
            r = m_e->m_init_result;
            if (r == l_true)
                r = m_e->run_search(false);
        }
        else {
            // Each resumption gets its own allowance, as in
            // seq::monadic::enumerate: a budget shared by the whole
            // enumeration gives up on a long but finite enumeration
            // before it reaches its satisfying branch.
            m_e->m_budget = m_e->m_budget_limit;
            r = m_e->run_search(true);
        }
        if (r != l_true)
            return false;
        out = m_e->m_branch;
        return true;
    }

    // ---- mem_monadic_split ------------------------------------------------------------

    bool mem_monadic_split::find_split_target(mem_facet const& mf, unsigned& idx) {
        bool found = false;
        unsigned best_cost = UINT_MAX;
        for (unsigned i = 0; i < mf.memberships().size(); ++i) {
            str_mem const& sm = mf.memberships()[i];
            if (!sm.active())
                continue;
            if (mf.is_single_var_plain(sm))
                continue;             // handled directly by mem_facet's own view_witness
            if (sm.m_str.size() == 1 && u.str.is_power(sm.m_str.get(0)))
                continue;             // power_peel_mem's: narrowing its view again makes no progress
            unsigned cost = 0;
            for (expr* e : sm.m_str)
                if (!u.str.is_unit(e))
                    ++cost;
            if (!found || cost < best_cost) {
                found = true;
                best_cost = cost;
                idx = i;
            }
        }
        return found;
    }

    bool mem_monadic_split::iterator::next(eq_tree::edge& out) {
        mem_split::branch br;
        if (!m_it.next(br))
            return false;
        auto ac = get_ambient(m_n);
        auto& mf = ac.mem_facet_ref();
        mf.remove(m_mem_idx, symbol("seq-mem-split"));
        for (auto const& e : br) {
            expr_ref_vector ts(m);
            ts.push_back(e.var.get());
            mf.add(str_mem(m, ts, e.m_view, m_dep), symbol("seq-mem-split"));
        }
        out = eq_tree::edge("mem-monadic", m_dep, false, 0);
        return true;
    }

    scoped_ptr<eq_tree::split_iterator_i> mem_monadic_split::split(eq_tree::node& n, unsigned cost, eq_tree::edge& out, bool& has_more, bool& committed) {
        has_more = false;
        committed = false;
        auto& mf = get_ambient(n).mem_facet_ref();
        unsigned idx;
        if (!find_split_target(mf, idx))
            return nullptr;
        str_mem const& sm = mf.memberships()[idx];
        eq_tree::dep_tracker dep0 = sm.m_dep;
        scoped_ptr<iterator> it(alloc(iterator, n, m_rw, m, u, mf.live(), idx, sm));
        if (!it->next(out)) {
            if (it->gave_up())
                // Neither the supported syntax nor the budget changes at higher costs.
                return nullptr;
            // `mem_split` reasons about this membership in isolation, so if
            // it exhausts every branch, this membership's own dependency is
            // the precise conflict.
            m_stats.m_num_refuted++;
            n.set_conflict(stx::br_plugin_base, dep0);
            return nullptr;
        }
        committed = true;
        m_stats.m_num_splits++;
        has_more = true;
        return it.detach();
    }

    // ---- mem_leaf_split -----------------------------------------------------------

    lbool mem_leaf_split::ask(mem_facet const& mf, unsigned budget, eq_tree::dep_tracker& all_dep, expr_substitution* witnesses) {
        lbool result = ask_core(mf, budget, all_dep, witnesses, false);
        // Keep the cheap root query unchanged. Only a settled leaf retries
        // an inconclusive query in its residual form.
        if (result != l_undef || !witnesses)
            return result;
        if (witnesses)
            witnesses->reset();
        result = ask_core(mf, budget, all_dep, witnesses, true);
        // Constraint order changes the bounded joint search, not its meaning.
        // Keep the original attempts first and reorder only inconclusive leaves.
        for (unsigned order = 1; result == l_undef && order <= 2; ++order) {
            witnesses->reset();
            result = ask_core(mf, budget, all_dep, witnesses, false, order);
        }
        return result;
    }

    lbool mem_leaf_split::ask_core(mem_facet const& mf, unsigned budget, eq_tree::dep_tracker& all_dep,
                                 expr_substitution* witnesses, bool normalize_prefix, unsigned order) {
        all_dep = nullptr;
        struct fed_item {
            expr* term;
            expr* regex;
            eq_tree::dep_tracker dep;
            unsigned variables, distinct, size, index;
        };
        std::vector<fed_item> fed;
        expr_ref_vector pin(m);
        bool changed = false;
        for (str_mem const& sm : mf.memberships()) {
            if (!sm.active() || !sm.is_plain() || sm.m_str.empty())
                continue;
            unsigned head = 0;
            expr_ref regex(sm.m_view.m_state, m);
            expr* elem = nullptr;
            // Consume fixed prefixes before asking for a joint assignment
            // to the remaining variables, without changing the memberships.
            while (normalize_prefix && head < sm.m_str.size() &&
                   u.str.is_unit(sm.m_str.get(head), elem) && m.is_value(elem)) {
                if (!m.inc())
                    return l_undef;
                regex = m_rw.mk_derivative(elem, regex);
                m_th_rw(regex);
                ++head;
            }
            expr_ref term(u.str.mk_concat(sm.m_str.size() - head, sm.m_str.data() + head,
                                          sm.m_str[0]->get_sort()), m);
            if (!m_mon.can_decide_term(term))
                continue;
            changed |= head != 0;
            pin.push_back(term);
            pin.push_back(regex);
            unsigned variables = 0, num_distinct = 0, size = 0;
            if (order) {
                {
                    expr_fast_mark1 distinct;
                    for (expr* atom : sm.m_str) {
                        if (!u.str.is_unit(atom)) {
                            ++variables;
                            distinct.mark(atom);
                        }
                    }
                    num_distinct = distinct.get_level();
                }
                for ([[maybe_unused]] auto* e : subterms::ground(regex))
                    ++size;
            }
            fed.push_back({term, regex, sm.m_dep, variables, num_distinct, size, static_cast<unsigned>(fed.size())});
        }
        if (fed.empty() || (normalize_prefix && !changed))
            return l_undef;

        if (order) {
            auto small_regex_first = [](fed_item const& a, fed_item const& b) {
                return std::tie(a.size, a.distinct, a.variables) < std::tie(b.size, b.distinct, b.variables);
            };
            std::stable_sort(fed.begin(), fed.end(), [&](fed_item const& a, fed_item const& b) {
                return order == 1 ? small_regex_first(a, b) :
                                    std::tie(a.variables, a.distinct, a.size) < std::tie(b.variables, b.distinct, b.size);
            });
            if (order == 2 && std::is_sorted(fed.begin(), fed.end(), small_regex_first))
                return l_undef;
            bool reordered = false;
            for (unsigned i = 0; i < fed.size(); ++i)
                reordered |= fed[i].index != i;
            if (!reordered)
                return l_undef;
        }

        for (auto const& fi : fed)
            all_dep = mf.dm().mk_join(all_dep, fi.dep);

        // Canonical cache key: sort so different iteration orders still hit.
        std::vector<std::pair<expr*, expr*>> key;
        key.reserve(fed.size());
        for (auto const& fi : fed)
            key.emplace_back(fi.term, fi.regex);
        std::sort(key.begin(), key.end());

        if (leaf_cache_entry* hit = find_cache(key)) {
            if (hit->result == l_false) {
                m_stats.m_num_cache_hits++;
                // `all_dep` already joins every fed dependency. That is
                // sound even though it is not core-minimized.
                return l_false;
            }
            if (hit->result == l_true && (!witnesses || hit->has_witnesses)) {
                m_stats.m_num_cache_hits++;
                if (witnesses)
                    for (unsigned i = 0; i < hit->wit_vars.size(); ++i)
                        witnesses->insert(hit->wit_vars.get(i), hit->wit_words.get(i));
                return l_true;
            }
            // Cached `l_true` without witnesses; recompute so the witness
            // map can be recorded too.
        }

        m_mon_trail.push_scope();
        on_scope_exit pop_scratch([&]() { m_mon_trail.pop_scope(1); });
        for (auto const& fi : fed)
            m_mon.add(fi.term, fi.regex, fi.dep);
        m_mon.set_budget(budget);
        lbool result = m_mon.check();
        m_stats.m_num_asked++;
        if (order)
            ++m_stats.m_num_ordered_asked;
        if (result == l_false) {
            eq_tree::dep_tracker core_dep = nullptr;
            for (void* d : m_mon.core())
                core_dep = mf.dm().mk_join(core_dep, static_cast<eq_tree::dep_tracker>(d));
            all_dep = core_dep;
            cache_insert(key, l_false, nullptr);
        }
        else if (result == l_true) {
            if (witnesses) {
                if (m_mon.materialize_all(*witnesses) != l_true)
                    result = l_undef;
                else
                    cache_insert(key, l_true, witnesses);
            }
            else {
                // Retain the candidate before the scratch scope is popped;
                // only the ordinary, phase-gated split may apply it.
                expr_substitution cached_witnesses(m);
                if (m_mon.materialize_all(cached_witnesses) == l_true)
                    cache_insert(key, l_true, &cached_witnesses);
                else
                    cache_insert(key, l_true, nullptr);
            }
        }
        return result;
    }

    bool mem_leaf_split::iterator::next(eq_tree::edge& out) {
        if (m_offered)
            return false;
        m_offered = true;
        auto ac = get_ambient(m_n);
        // This is the unchanged branch, so the only mutation is the
        // trailed decline guard.
        ac.trail().push(value_trail<bool>(m_owner.m_declined_here, true));
        ac.mem_facet_ref().prefer_short_witness(false);
        out = eq_tree::edge("mem-leaf-decline", m_dep, true, 0);
        return true;
    }

    lbool mem_leaf_split::root_refute(mem_facet const& mf, eq_tree::dep_tracker& dep, bool& checked) {
        unsigned asked = m_stats.m_num_asked;
        unsigned cache_hits = m_stats.m_num_cache_hits;
        lbool r = ask(mf, m_budget_root, dep, nullptr);
        checked = asked != m_stats.m_num_asked || cache_hits != m_stats.m_num_cache_hits;
        if (checked)
            m_stats.m_num_root_asked++;
        if (r == l_false) {
            SASSERT(checked);
            m_stats.m_num_root_refuted++;
            m_stats.m_num_refuted++;
            return l_false;
        }
        return l_undef;
    }

    scoped_ptr<eq_tree::split_iterator_i> mem_leaf_split::split(eq_tree::node& n, unsigned cost, eq_tree::edge& out, bool& has_more, bool& committed) {
        has_more = false;
        committed = false;
        if (m_declined_here)
            return nullptr;
        auto ac = get_ambient(n);
        if (!ac.fparams().m_seq_monadic_leaf)
            return nullptr;
        // Ordinary asks run only after equations and disequations are
        // settled. The exception is a root-only, refutation-only ask,
        // retried every `seq.monadic_leaf_root_period` visits while
        // equations are still pending (see `m_pending_visits`'s comment);
        // not trailed, since it is meant to throttle across the whole
        // outer search rather than per-branch.
        bool eqs_done = ac.eq_facet_ref().is_satisfied() && ac.deq_facet_ref().is_satisfied();
        auto& mf = ac.mem_facet_ref();
        if (eqs_done && mf.short_witness_pending()) {
            eq_tree::dep_tracker dep = nullptr;
            auto& sf = ac.solver_facet_ref();
            auto& af = ac.assumption_facet_ref();
            expr_mark seen;
            for (auto const& sm : mf.memberships()) {
                if (!sm.active() || sm.m_str.size() != 1 || seen.is_marked(sm.m_str.get(0)))
                    continue;
                expr* var = sm.m_str.get(0);
                seen.mark(var);
                expr_ref length(u.str.mk_length(var), m);
                expr_ref bound(sf.get_arith_util().mk_le(length, sf.get_arith_util().mk_int(16)), m);
                auto bound_dep = af.add_assumption(bound, ac.context(), nullptr, symbol("seq-mem-short-witness-split"));
                sf.add_constraint(bound, bound_dep, nullptr, symbol("seq-mem-short-witness-split"));
                dep = mf.dm().mk_join(dep, bound_dep);
            }
            mf.prefer_short_witness(false);
            out = eq_tree::edge("mem-length-bounds", dep, true, 0);
            has_more = true;
            committed = true;
            ++m_stats.m_num_committed;
            return alloc(iterator, n, dep, *this);
        }
        bool root_ask = false;
        if (!eqs_done && ac.fparams().m_seq_monadic_leaf_root) {
            unsigned period = ac.fparams().m_seq_monadic_leaf_root_period;
            root_ask = (period == 0) ? (m_pending_visits == 0) : (m_pending_visits % period == 0);
            ++m_pending_visits;
        }
        if (!eqs_done && !root_ask)
            return nullptr;
        eq_tree::dep_tracker dep = nullptr;
        expr_substitution witnesses(m);
        unsigned budget = (!eqs_done && root_ask) ? ac.fparams().m_seq_monadic_leaf_budget_root : m_budget;
        lbool r = ask(mf, budget, dep, eqs_done ? &witnesses : nullptr);
        if (r == l_undef)
            return nullptr;   // nothing to feed, or gave up before deciding
        has_more = true;
        if (r == l_false) {
            m_stats.m_num_refuted++;
            n.set_conflict(stx::br_plugin_base, dep);
            return nullptr;
        }
        SASSERT(r == l_true);
        if (witnesses.empty())
            return nullptr;   // nothing to pin (all memberships already single-variable)
        // Child A: pin every variable to its witness word via a fresh
        // equation.
        auto& ef = ac.eq_facet_ref();
        for (auto const& entry : witnesses.sub()) {
            expr* var = &entry.get_key();
            expr_ref_vector lhs(m, 1, &var), rhs(m);
            u.str.get_concat_units(entry.get_value(), rhs);
            ef.add_equation(lhs, rhs, dep, nullptr, symbol("seq-mem-witness-split"));
        }
        out = eq_tree::edge("mem-leaf", dep, true, cost);
        committed = true;
        m_stats.m_num_committed++;
        // Child B: unchanged alternative, offered by the iterator.
        return alloc(iterator, n, dep, *this);
    }

    // -- mem_var_bounds_propagation --

    stx::simplify_result mem_var_bounds_propagation::propagate(eq_tree::node& n) {
        m_stats.m_num_propagate++;
        auto ac = get_ambient(n);
        auto& mf = ac.mem_facet_ref();
        bool changed = false;
        unsigned head = mf.bounds_qhead();
        unsigned end = mf.memberships().size();
        while (head < end) {
            str_mem sm = mf.memberships()[head++];
            if (!sm.active())
                continue;
            for (expr* var : sm.m_str) {
                if (!ac.is_var(var) || m_done.is_marked(var))
                    continue;
                sort* elem_sort = nullptr;
                if (!u.is_seq(var->get_sort(), elem_sort))
                    continue;
                expr_ref len(u.str.mk_length(var), m);
                rational lo, hi;
                eq_tree::dep_tracker lo_dep = nullptr, hi_dep = nullptr;
                // Only forward bounds that fit indexed regex-loop parameters.
                bool has_lo = ac.lower_bound(len, lo, lo_dep) && lo.is_unsigned();
                bool has_hi = ac.upper_bound(len, hi, hi_dep) && hi.is_unsigned();
                // No bound known yet: leave `var` unmarked so a later
                // membership mentioning it (e.g. from a split or
                // substitution) gets another chance.
                if (!has_lo && !has_hi)
                    continue;

                sort* re_sort = u.re.mk_re(var->get_sort());
                app* full_char = u.re.mk_full_char(re_sort);
                expr* state = nullptr;
                unsigned lo_u = has_lo ? lo.get_unsigned() : 0;
                if (has_lo && has_hi) {
                    // An infeasible range is an arithmetic conflict; leave
                    // it to `arith_propagation`.
                    if (hi < lo)
                        continue;
                    state = u.re.mk_loop_proper(full_char, lo_u, hi.get_unsigned());
                }
                else if (has_lo)
                    state = u.re.mk_loop(full_char, lo_u);
                else /* has_hi only */
                    state = u.re.mk_loop_proper(full_char, 0, hi.get_unsigned());

                eq_tree::dep_tracker dep = nullptr;
                if (has_lo)
                    dep = mf.dm().mk_join(dep, lo_dep);
                if (has_hi)
                    dep = mf.dm().mk_join(dep, hi_dep);

                str_mem derived(m, var, view::membership(state, m), dep);
                if (mf.dm().proofs_enabled())
                    derived.m_proof = mf.dm().mk_proof(symbol("seq-mem-length-bounds"), derived.fact(u), dep,
                                                     { sm.m_proof.get() });
                mf.add(derived, symbol("seq-mem-length-bounds"));
                // `m_done` is a plugin-local, whole-search cache (variable
                // identity is global), so it is unwound with the shared
                // trail.
                m_trail.push(done_trail(m_done, var));
                m_done.mark(var);
                changed = true;
                m_stats.m_num_added++;
            }
        }
        if (head != mf.bounds_qhead()) {
            mf.advance_bounds_qhead(head);
            changed = true;
        }
        return changed ? stx::simplify_result::proceed : stx::simplify_result::noop;
    }

    // -- mem_parikh_split --

    scoped_ptr<eq_tree::split_iterator_i> mem_parikh_split::split(eq_tree::node& n, unsigned cost, eq_tree::edge& out, bool& has_more, bool& committed) {
        has_more = false;
        committed = false;
        auto ac = get_ambient(n);
        if (!ac.fparams().m_seq_mem_parikh)
            return nullptr;
        auto& mf = ac.mem_facet_ref();
        if (mf.is_structurally_satisfied())
            return nullptr;

        // Group plain single-variable memberships by variable. Reach views
        // and multi-token strings are skipped.
        obj_map<expr, len_abs> lens;
        obj_map<expr, eq_tree::dep_tracker> deps;
        obj_map<expr, unsigned> counts;
        for (auto const& sm : mf.memberships()) {
            if (!sm.active())
                continue;
            if (!sm.is_plain() || sm.m_str.size() != 1)
                continue;
            expr* var = sm.m_str.get(0);
            if (!ac.is_var(var))
                continue;
            len_abs const cur = u.re.get_info(sm.m_view.m_state).len();
            len_abs combined;
            eq_tree::dep_tracker dep = sm.m_dep;
            unsigned cnt = 1;
            len_abs prior;
            if (lens.find(var, prior)) {
                combined = prior.meet(cur);
                eq_tree::dep_tracker prior_dep = nullptr;
                deps.find(var, prior_dep);
                dep = mf.dm().mk_join(prior_dep, sm.m_dep);
                counts.find(var, cnt);
                cnt++;
            }
            else
                combined = cur;
            lens.insert(var, combined);
            deps.insert(var, dep);
            counts.insert(var, cnt);
        }

        for (auto const& [var, la] : lens) {
            m_stats.m_num_checks++;
            unsigned cnt = 0;
            counts.find(var, cnt);
            if (cnt < 2)
                continue; // a single membership's own length range cannot be self-contradictory
            if (!la.is_empty())
                continue;
            eq_tree::dep_tracker dep = nullptr;
            deps.find(var, dep);
            m_stats.m_num_refuted++;
            n.set_conflict(stx::br_plugin_base, dep);
            return nullptr;
        }
        return nullptr;
    }

}
