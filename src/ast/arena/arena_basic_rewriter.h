/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once
#include "ast/arena/arena_rewriter_plugin.h"
#include "params/bool_rewriter_params.hpp"
#include "params/arith_rewriter_params.hpp"
#include "util/params.h"
#include <unordered_map>

namespace arena {

class basic_rewriter : public rewriter_plugin {
    cached_params<bool_rewriter_params> m_bool_params;
    cached_params<arith_rewriter_params> m_arith_params;
    bool_rewriter_params const& bool_params() const { return m_bool_params.get(*this); }
    // Generated getters scan local and global parameter lists per call: snapshot the
    // options reduce() reads per node, refreshed when either list changes (a2t7).
    struct options { bool flat = false, sort_disjunctions = false, elim_and = false, ite_extra_rules = false,
                     blast_distinct = false, distinct_done = true, arith_difference_done = false,
                     arena_distinct_single = true, junction_done = true, sort_changed_only = true,
                     merge_clauses = true, aig_rules = true; };
    mutable options m_options;
    mutable unsigned m_options_generation = 0, m_options_global = 0;
    options const& opt() const {
        unsigned global = gparams::generation();
        if (m_options_generation != m_params_generation || m_options_global != global) {
            auto const& p = bool_params();
            m_options = {p.flat(), p.sort_disjunctions(), p.elim_and(), p.ite_extra_rules(), p.blast_distinct(),
                         m_params->get_bool("arena_distinct_done", true)};
            m_options.arena_distinct_single = m_params->get_bool("arena_distinct_single", true);
            m_options.junction_done = m_params->get_bool("arena_junction_done", true);
            m_options.sort_changed_only = m_params->get_bool("arena_sort_changed_only", true);
            m_options.merge_clauses = m_params->get_bool("arena_merge_clauses", true);
            m_options.aig_rules = m_params->get_bool("arena_aig_rules", true);
            // With these arithmetic options at their defaults, legacy arith_rewriter leaves
            // (= x y) over two distinct uninterpreted Int/Real atoms unchanged in either order (N3b.6).
            auto const& a = m_arith_params.get(*this);
            m_options.arith_difference_done = m_options.distinct_done &&
                m_params->get_bool("arena_arith_distinct_done", true) &&
                !a.arith_lhs() && !a.eq2ineq() && !m_params->get_bool("sort_eq", false) &&
                !m_arena_params->arith_eq_isolate() && !m_arena_params->factor();
            m_options_generation = m_params_generation;
            m_options_global = global;
        }
        return m_options;
    }
    rewrite_builder& b;
    unsigned m_aig_depth = 0;
    // sort_eq is a local-only option; re-read it only when the local parameters change.
    mutable unsigned m_sort_eq_generation = 0;
    mutable bool m_sort_eq = false;
    bool sort_eq() const {
        if (m_sort_eq_generation != m_params_generation) {
            m_sort_eq = m_params->get_bool("sort_eq", false);
            m_sort_eq_generation = m_params_generation;
        }
        return m_sort_eq;
    }
    // final is set when the result is a rebuilt junction over a subset of args, which junction
    // maps to itself: no operand was flattened, so the operands are reduced children.
    node_id junction(decl_kind kind, argument_view args, node_id original = node_id{}, bool* final = nullptr);
    node_id equality(node_id x, node_id y, node_id original = node_id{});
    // N8.4: with sort_changed_only, kept clauses are merged through an order-insensitive key
    // (hash of the sorted operand ids) instead of being rebuilt sorted. Entries are checked
    // structurally on use, so rollbacks and recycled ids cannot return a wrong clause.
    std::unordered_map<uint64_t, vector<node_id>> m_clauses;
    unsigned m_clause_entries = 0;
    // Returns an earlier live clause over the same operands, or registers `original` (when given)
    // and returns it. A null original only looks up.
    node_id merge_clause(node_id original, sbuffer<node_id, 16> const& operands);
    bool single_use(node_id n) const;
    bool private_use(node_id n) const;
    bool simple_condition(node_id n) const;
    node_id conditional(node_id c, node_id t, node_id e);
    mutable family_id m_datatype_family = null_family_id;
    bool final_difference(node_id n) const;
    bool value_leaf(node_id n) const;
    bool ite_values_fit(node_id x, node_id y, unsigned& pairs, bool& shared) const;
    bool ite_leaves_differ(node_id x, node_id v) const;
    node_id ite_values_eq(node_id x, node_id y);
public:
    explicit basic_rewriter(rewrite_builder& builder, params_ref const& params = params_ref()): rewriter_plugin(params), b(builder) {}
    family_id get_family_id() const override { return b.m.get_basic_family_id(); }
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
    br_status reduce_args(func_decl* d, argument_view args, node_id& result) override;
    // True if e is a binary distinct that reduce() turns into the final (not (= y x)): two
    // different uninterpreted applications of a non-Bool sort accepted by final_difference.
    bool root_difference_final(expr* e) const;
};

}
