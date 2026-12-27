/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena2/arena2_builder.h"
#include "util/gparams.h"
#include "util/params.h"
#include <optional>
#include <utility>

namespace arena2 {

class rewriter_plugin {
protected:
    scoped_ptr<params_ref> m_params;
    std::optional<arena_params> m_arena_params;
    unsigned m_params_generation = 1;
    // Generated parameter views copy the global module under a lock when constructed;
    // build them once per local or global parameter change rather than per rewritten node.
    template<class P> class cached_params {
        mutable std::optional<P> m_value;
        mutable unsigned m_generation = 0, m_global = 0;
    public:
        P const& get(rewriter_plugin const& owner) const {
            unsigned global = gparams::generation();
            if (!m_value || m_generation != owner.m_params_generation || m_global != global) {
                m_value.reset();
                m_value.emplace(*owner.m_params);
                m_generation = owner.m_params_generation;
                m_global = global;
            }
            return *m_value;
        }
    };
    // Generated parameter getters scan the local and global parameter lists on every call.
    // Plugins snapshot the options they read per node and refresh them when this reports a
    // local or global parameter change since the snapshot (a2t7, a2t12).
    bool options_stale(unsigned& generation, unsigned& global) const {
        unsigned current = gparams::generation();
        if (generation == m_params_generation && global == current) return false;
        generation = m_params_generation;
        global = current;
        return true;
    }
    explicit rewriter_plugin(params_ref const& params = params_ref()):
        m_params(alloc(params_ref, params)), m_arena_params(std::in_place, *m_params) {}
public:
    using candidate_ids = sbuffer<unsigned, 4>;
    virtual ~rewriter_plugin() = default;
    // Called before a top-level rewrite; true requests lazy cache invalidation.
    virtual bool prepare(rewrite_arena_bridge&) { return false; }
    virtual family_id get_family_id() const = 0;
    // A null rule leaves the caller's default label in effect.
    virtual std::pair<br_status, symbol> reduce(node_id n, node_id& result) = 0;
    virtual std::pair<br_status, symbol> reduce_eq(node_id lhs, node_id rhs, node_id& result) {
        return {BR_FAILED, symbol::null};
    }
    // Like reduce() on d(args), without building d(args) first (a2t20). Returns BR_FAILED when
    // the plugin has no argument-level rule for d; then the caller builds d(args) and calls
    // reduce(). A result equal to d(args) means no rule applied.
    virtual br_status reduce_args(func_decl* d, argument_view args, node_id& result) { return BR_FAILED; }
    // Stable rule IDs are replayed against the original node after trial rollback.
    // Matching is read-only; application only constructs nodes, without changing plugin state or existing nodes.
    virtual void get_candidates(node_id, candidate_ids&) const {}
    virtual bool apply_candidate(node_id, unsigned, node_id&, symbol&) { return false; }
    virtual void updt_params(params_ref const& params) {
        scoped_ptr<params_ref> updated(alloc(params_ref, params));
        m_arena_params.emplace(*updated);
        m_params = updated.detach();
        ++m_params_generation;
    }
};

}
