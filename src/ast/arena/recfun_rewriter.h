/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once
#include "ast/arena/rewriter_plugin.h"
#include "ast/recfun_decl_plugin.h"
#include "util/obj_hashtable.h"

namespace arena {
class recfun_rewriter : public rewriter_plugin {
    struct instruction {
        func_decl* decl = nullptr;
        unsigned variable = 0;
        vector<unsigned> children;
    };
    struct program {
        vector<instruction> code;
        bool recursive = false;
        bool uninterpreted = false;
    };
    rewrite_builder& b;
    recfun::util u;
    func_decl_ref_vector m_pins;
    func_decl_ref_vector m_definition_pins;
    expr_ref_vector m_body_pins;
    obj_map<func_decl, expr*> m_definition_rhs;
    obj_map<func_decl, unsigned> m_index;
    vector<program> m_programs;
    unsigned m_unfolds = 0;
    bool m_templates_valid = false;
    bool ground_value(node_id n) const;
public:
    explicit recfun_rewriter(rewrite_builder& builder, params_ref const& p = params_ref());
    family_id get_family_id() const override { return u.get_family_id(); }
    // The pinned AST snapshot is inspected only at operation boundaries.
    // Reduction uses declaration-only templates and retains no arena handles.
    bool refresh_definitions();
    bool prepare(rewrite_arena_bridge&) override { return refresh_definitions(); }
    void updt_params(params_ref const& p) override;
    br_status reduce(node_id n, node_id& result) override;
};
}
