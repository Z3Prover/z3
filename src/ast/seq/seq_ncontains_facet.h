/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_ncontains_facet.h

Abstract:

    Negative `str.contains` facet.

    Positive `str.contains(h,n)` is reduced elsewhere to an equation
    `h = x.n.y`. This facet handles only the negative form
    `not contains(h,n)`.

    `ncontains_facet` owns pending haystack/needle obligations as flattened
    token lists. Substitutions are broadcast through `subst_sink_i` so each
    obligation stays synchronized with the current representatives.

    `ncontains_propagation` performs a length gate and a deterministic
    prefix-unrolling search. A determined match is a conflict; mismatches can
    remove unit-token prefixes or discharge all-unit words. Starts inside
    variable-length tokens stay pending. An empty needle is an immediate conflict.

    `ncontains_split` tries a shorter haystack as a sufficient case, retaining
    the negative obligation in the complementary length case.

    `ncontains_equal_split` is a completion step: it runs on a node that no
    other plugin can extend, which the search would otherwise leave undecided.
    It compares the two lengths of one retained obligation. With equal
    lengths the obligation is the disequation h != n; a longer haystack
    retains it. No case introduces fresh variables.

    `m_ncs` is append-only: removing or replacing an obligation only flips
    `m_active`, and replacements append a shortened obligation to the end.
    `m_qhead` records the first obligation that still needs scanning;
    `apply_subst` rewinds it when a substitution can invalidate an earlier
    "no further progress" verdict.

Author:

    Nikolaj Bjorner (nbjorner) 2026
    Clemens Eisenhofer 2026
    Margus Veanes 2026

--*/
#pragma once

#include "ast/ast.h"
#include "ast/seq_decl_plugin.h"
#include "ast/arith_decl_plugin.h"
#include "ast/seq/seq_eq_facet.h"
#include "util/stx_search_tree.h"
#include "util/trail.h"
#include <algorithm>
#include <functional>

namespace seq {

    // One pending negative-containment obligation: `m_needle` does not
    // occur as an infix of `m_haystack`, represented as flattened token
    // lists so substitutions keep it in sync.
    //
    // The representation is append-only. Removing or replacing an
    // obligation just flips `m_active`; replacements append the shortened
    // obligation to the end. Iterators must skip inactive entries.
    struct str_ncontains : public stx::constraint_i {
        expr_ref_vector m_haystack;
        expr_ref_vector m_needle;
        eq_tree::dep_tracker m_dep;
        proof_ref       m_proof;
        bool            m_active = true;
        // The str.contains term that the obligation negates, or null. An
        // obligation that replaces this one keeps it. The facet does not
        // interpret it: see ncontains_equal_split.
        expr_ref        m_origin;
        str_ncontains(expr_ref_vector const& h, expr_ref_vector const& n, eq_tree::dep_tracker dep = nullptr, proof* pr = nullptr,
                      expr* origin = nullptr) :
            m_haystack(h), m_needle(n), m_dep(dep), m_proof(pr, h.get_manager()), m_origin(origin, h.get_manager()) {}
        bool active() const { return m_active; }
        expr_ref fact(seq_util& u) const;

        // -- stx::constraint_i (unsat-cache identity) --
        // Identity is (haystack, needle) - directional, unlike
        // eq_facet::equation, so no canonical lhs/rhs swap is needed
        // (h not-contains n and n not-contains h are different facts).
        // `clone()` intentionally drops `m_dep`/`m_proof`/`m_active`/`m_origin`
        // - see stx::constraint_i's class comment.
        uint64_t hash() const override;
        bool equals(stx::constraint_i const& other) const override;
        stx::constraint_i* clone() const override { return alloc(str_ncontains, m_haystack, m_needle); }
        void* dep_handle() const override { return m_dep; }
    };

    /**
     * Facet holding a set of pending negative str.contains obligations.
     * See module comment for the propagation responsibilities.
     */
    class ncontains_facet : public stx::facet_i, public subst_sink_i {
        ast_manager& m;
        seq_util&    u;
        eq_tree::dep_manager_t& m_dm;
        vector<str_ncontains> m_ncs;
        // First obligation not yet known to be at a fixed point for the
        // current node. `ncontains_propagation` scans only
        // `[m_qhead, m_ncs.size())`. `apply_subst` rewinds it to the
        // earliest touched active obligation. Literal needles can also be
        // revisited after model completion attempts on settled word equations.
        unsigned m_qhead = 0;

    public:
        ncontains_facet(trail_stack& trail, ast_manager& m, seq_util& u, eq_tree::dep_manager_t& dm) :
            facet_i(trail), m(m), u(u), m_dm(dm) { m_dm.set_manager(m); }

        ast_manager& get_manager() const { return m; }
        seq_util& get_seq_util() const { return u; }
        eq_tree::dep_manager_t& dm() const { return m_dm; }

        // Trailed add. `origin` is the str.contains term that the obligation
        // negates, if there is one (see str_ncontains::m_origin). Without
        // one the obligation is not a guard for ncontains_equal_split.
        void add_ncontains(expr_ref_vector const& h, expr_ref_vector const& n, eq_tree::dep_tracker dep = nullptr,
                           proof* pr = nullptr, symbol const& rule = symbol("seq-ncontains-add"),
                           expr* origin = nullptr);
        // Convenience overload: splits haystack/needle into concat units
        // and delegates to the trailed vector form above.
        void add_ncontains(expr* haystack, expr* needle, eq_tree::dep_tracker dep = nullptr,
                           proof* pr = nullptr, symbol const& rule = symbol("seq-ncontains-add")) {
            expr_ref_vector hts(m), nts(m);
            u.str.get_concat_units(haystack, hts);
            u.str.get_concat_units(needle, nts);
            add_ncontains(hts, nts, dep, pr, rule);
        }

        vector<str_ncontains> const& ncontains() const { return m_ncs; }
        unsigned qhead() const { return m_qhead; }

        // Advance `m_qhead` forward. Trailed.
        void advance_qhead(unsigned head);

        // Rewind `m_qhead` to `idx` when a substitution touches an
        // already-scanned obligation. Trailed.
        void rewind_qhead(unsigned idx);

        // Drop `idx`'s obligation by flipping `m_active`. Trailed.
        void remove(unsigned idx, symbol const& rule = symbol("seq-ncontains-discharge"));

        // Replace `idx` with a fresh obligation over `new_haystack`.
        // Used when deterministic prefix-unrolling strips a leading run.
        void replace_with_tail(unsigned idx, expr_ref_vector const& new_haystack);

        // Broadcast a substitution so haystack and needle stay in sync with
        // the shared variable pool. Joins `subst_dep` into the touched
        // obligation's dependency. The exact new fact's proof is separately
        // trailed even when `subst_dep` is null.
        void apply_subst(expr* var, expr_ref_vector const& repl, eq_tree::dep_tracker subst_dep) override;

        // -- stx::facet_i --
        stx::facet_i* clone(trail_stack& trail) const override;
        bool is_satisfied() const override { return std::all_of(m_ncs.begin(), m_ncs.end(), [](str_ncontains const& nc) { return !nc.active(); }); }
        std::ostream& display(std::ostream& out) const override;

        // -- unsat-cache signature --
        // An active `not contains(h,n)` obligation determines
        // (in)consistency directly (see is_satisfied()), so it always
        // participates.
        bool contributes_to_signature() const override { return true; }
        void append_constraints(vector<stx::constraint_i const*>& out) const override;
    };

    // Length-gate propagation plus deterministic prefix-unrolling. Each
    // step either shortens the haystack, decides the obligation, or leaves
    // it pending until substitutions resolve more token equalities.
    // Incremental via `f.qhead()`: only `[qhead, ncontains().size())` is
    // scanned each call.
    class ncontains_propagation : public eq_tree::propagation_plugin_i {
        ast_manager&  m;
        seq_util&     u;
        arith_util&   a;
        struct stats {
            unsigned m_num_propagate = 0;
            void reset() { *this = stats(); }
        };
        stats m_stats;
    public:
        ncontains_propagation(ast_manager& m, seq_util& u, arith_util& a) :
            m(m), u(u), a(a) {}
        char const* name() const override { return "ncontains-propagate"; }
        stx::simplify_result propagate(eq_tree::node& n) override;
        void collect_statistics(::statistics& st) const override { st.update("seq-ncontains-propagate num calls", m_stats.m_num_propagate); }
        void reset_statistics() override { m_stats.reset(); }
    };

    class ncontains_split : public eq_tree::split_plugin_i {
        ast_manager& m;
        seq_util& u;
        unsigned m_num_splits = 0;

        void apply_case(eq_tree::node& n, unsigned idx, expr* condition, bool shorter, eq_tree::edge& out);

        class iterator : public eq_tree::split_iterator_i {
            eq_tree::node& m_n;
            ncontains_split& m_owner;
            unsigned m_idx;
            expr_ref m_condition;
            bool m_pending = true;
        public:
            iterator(eq_tree::node& n, ncontains_split& owner, unsigned idx, expr* condition, ast_manager& m) :
                m_n(n), m_owner(owner), m_idx(idx), m_condition(condition, m) {}
            bool next(eq_tree::edge& out) override;
        };

    public:
        ncontains_split(ast_manager& m, seq_util& u) : m(m), u(u) {}
        char const* name() const override { return "ncontains-split"; }
        scoped_ptr<eq_tree::split_iterator_i> split(
            eq_tree::node& n, unsigned cost, eq_tree::edge& out, bool& has_more, bool& committed) override;
        void collect_statistics(::statistics& st) const override { st.update("seq-ncontains-split num splits", m_num_splits); }
        void reset_statistics() override { m_num_splits = 0; }
    };

    // Completion step for the obligations that `ncontains_split` retains.
    // Register it as the last completion plugin: it then runs only on a node
    // that the search would report as undecided, and the nodes above that
    // node are the ones the search has without this step.
    //
    // It takes one obligation and compares the lengths of haystack h and
    // needle n. The three cases are exhaustive, and each adds its condition
    // as an assumption of its own:
    //   |h| < |n|: the obligation holds
    //   |h| = |n|: the obligation is the disequation h != n
    //   |h| > |n|: the obligation is retained
    // On a node that `ncontains_split` has declined, the length constraints
    // imply |h| >= |n| for every obligation, and the first case is refuted
    // at once. The step needs that case all the same: its refutation has
    // the assumptions under which |h| >= |n| holds, and the conflict of a
    // node whose cases are all refuted must depend on them.
    // The step can only complete a node if every retained obligation gets
    // one of the first two cases. It declines the node otherwise, that is,
    // if some obligation
    //   - has a haystack that the length constraints force to be longer, or
    //   - negates a term for which `is_reduction_guard` holds. The clauses
    //     that define str.replace, str.indexof and seq.last_indexof have a
    //     case "the pattern does not occur". An input that nests such terms
    //     has many obligations of that kind, and comparing their lengths
    //     multiplies its search (#7110).
    class ncontains_equal_split : public eq_tree::split_plugin_i {
        ast_manager& m;
        seq_util& u;
        std::function<bool(expr*)> m_is_reduction_guard;
        bool m_enabled = true;
        unsigned m_num_splits = 0;

        enum class length_case { shorter, equal, longer };

        // `ge` is |h| >= |n| and `le` is |h| <= |n| for obligation `idx`.
        void apply_case(eq_tree::node& n, unsigned idx, expr* ge, expr* le, length_case c, eq_tree::edge& out);

        // Branch resumption backtracks to the same node state, so idx
        // remains valid across iterator steps.
        class iterator : public eq_tree::split_iterator_i {
            eq_tree::node& m_n;
            ncontains_equal_split& m_owner;
            unsigned m_idx;
            expr_ref m_ge, m_le;
            svector<length_case> m_cases;
            unsigned m_pos = 0;
        public:
            iterator(eq_tree::node& n, ncontains_equal_split& owner, unsigned idx, expr* ge, expr* le, ast_manager& m) :
                m_n(n), m_owner(owner), m_idx(idx), m_ge(ge, m), m_le(le, m) {}
            void push_back(length_case c) { m_cases.push_back(c); }
            bool next(eq_tree::edge& out) override;
        };

    public:
        ncontains_equal_split(ast_manager& m, seq_util& u, std::function<bool(expr*)> const& is_reduction_guard) :
            m(m), u(u), m_is_reduction_guard(is_reduction_guard) {}
        char const* name() const override { return "ncontains-equal-split"; }
        // While it is off the step declines every node.
        void set_enabled(bool f) { m_enabled = f; }
        unsigned num_splits() const { return m_num_splits; }
        scoped_ptr<eq_tree::split_iterator_i> split(
            eq_tree::node& n, unsigned cost, eq_tree::edge& out, bool& has_more, bool& committed) override;
        void collect_statistics(::statistics& st) const override { st.update("seq-ncontains-equal-split num splits", m_num_splits); }
        void reset_statistics() override { m_num_splits = 0; }
    };

} // namespace seq
