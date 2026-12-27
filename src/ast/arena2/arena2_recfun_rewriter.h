/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once
#include "ast/arena2/arena2_rewriter_plugin.h"
#include "ast/recfun_decl_plugin.h"
#include "util/obj_hashtable.h"

namespace arena2 {
class recfun_rewriter : public rewriter_plugin {
    struct instruction {
        func_decl* decl = nullptr;
        unsigned variable = 0;
        vector<unsigned> children;
    };
    struct program {
        vector<instruction> code;
        bool supported = true;
        bool recursive = false;
        bool uninterpreted = false;
    };
    rewrite_builder& b;
    recfun::util u;
    func_decl_ref_vector m_pins;
    // Programs are compiled on first use and are valid for definition generation m_generation.
    obj_map<func_decl, unsigned> m_index;
    vector<program> m_programs;
    unsigned m_generation = 0;
    unsigned m_unfolds = 0;
    bool ground_value(node_id n) const;
    program const* compile(func_decl* f);
public:
    explicit recfun_rewriter(rewrite_builder& builder, params_ref const& p = params_ref());
    family_id get_family_id() const override { return u.get_family_id(); }
    // Definitions are observed at operation boundaries: a definition change since the last
    // refresh makes reduction decline until the next one. Each definition is compiled to a
    // declaration-only template when first reduced; templates retain no arena handles.
    bool refresh_definitions();
    bool prepare(rewrite_arena_bridge&) override { return refresh_definitions(); }
    void updt_params(params_ref const& p) override;
    std::pair<br_status, symbol> reduce(node_id n, node_id& result) override;
};
}
