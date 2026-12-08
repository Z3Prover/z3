/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/recfun_rewriter.h"
#include "ast/datatype_decl_plugin.h"
#include "params/rewriter_params.hpp"
#include "util/map.h"

namespace arena {
recfun_rewriter::recfun_rewriter(rewrite_builder& builder, params_ref const& p):
    rewriter_plugin(p), b(builder), u(builder.m), m_pins(builder.m),
    m_definition_pins(builder.m), m_body_pins(builder.m) { refresh_definitions(); }

void recfun_rewriter::updt_params(params_ref const& p) {
    rewriter_plugin::updt_params(p);
    m_unfolds = 0;
}

bool recfun_rewriter::refresh_definitions() {
    m_unfolds = 0;
    auto functions = u.get_rec_funs();
    bool changed = !m_templates_valid || functions.size() != m_definition_rhs.size();
    for (auto* f : functions) {
        if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        expr* previous = nullptr;
        if (!m_definition_rhs.find(f, previous) || previous != u.get_def(f).get_rhs()) changed = true;
    }
    if (!changed) return false;
    // A canceled compilation must be retried even if the definition set has
    // subsequently returned to the previous snapshot.
    m_templates_valid = false;
    m_index.reset(); m_programs.reset(); m_pins.reset();
    for (auto* f : functions) {
        auto* rhs = u.get_def(f).get_rhs();
        if (!rhs) continue;
        struct frame { expr* term; bool expanded; };
        vector<frame> todo;
        obj_map<expr, unsigned> indices;
        program p;
        bool supported = true;
        todo.push_back({rhs, false});
        while (!todo.empty() && supported) {
            if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto [term, expanded] = todo.back(); todo.pop_back();
            if (indices.contains(term)) continue;
            if (is_quantifier(term)) { supported = false; break; }
            if (!expanded && is_app(term)) {
                todo.push_back({term, true});
                for (auto* child : *to_app(term)) todo.push_back({child, false});
                continue;
            }
            instruction op;
            if (is_var(term)) {
                op.variable = to_var(term)->get_idx();
                if (op.variable >= f->get_arity()) { supported = false; break; }
            }
            else {
                auto* app = to_app(term);
                op.decl = app->get_decl();
                m_pins.push_back(op.decl);
                p.recursive |= op.decl->get_family_id() == get_family_id();
                p.uninterpreted |= op.decl->get_family_id() == null_family_id;
                for (auto* child : *app) op.children.push_back(indices[child]);
            }
            indices.insert(term, p.code.size());
            p.code.push_back(std::move(op));
        }
        if (!supported) continue;
        m_pins.push_back(f);
        m_index.insert(f, m_programs.size());
        m_programs.push_back(std::move(p));
    }
    m_definition_rhs.reset(); m_definition_pins.reset(); m_body_pins.reset();
    for (auto* f : functions) {
        auto* rhs = u.get_def(f).get_rhs();
        m_definition_rhs.insert(f, rhs);
        m_definition_pins.push_back(f);
        if (rhs) m_body_pins.push_back(rhs);
    }
    m_templates_valid = true;
    return true;
}

bool recfun_rewriter::ground_value(node_id n) const {
    datatype::util dt(b.m);
    u_map<bool> seen;
    vector<node_id> todo;
    todo.push_back(n);
    while (!todo.empty()) {
        if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto next = b.a.find(todo.back()); todo.pop_back();
        if (seen.contains(next.index)) continue;
        seen.insert(next.index, true);
        if (b.a.get_kind(next) != AST_APP) return false;
        auto* f = b.a.get_decl(next);
        if (dt.is_constructor(f)) {
            for (auto arg : b.args_view(next)) todo.push_back(arg);
            continue;
        }
        rational value;
        if (!b.is_true(next) && !b.is_false(next) && !b.numeral(next, value) && !b.bv_numeral(next, value)) return false;
    }
    return true;
}

br_status recfun_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id()) return BR_FAILED;
    if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    if (!m_templates_valid) return BR_FAILED;
    unsigned index;
    if (!m_index.find(b.a.get_decl(n), index)) return BR_FAILED;
    auto const& p = m_programs[index];
    rewriter_params params(*m_params);
    if (m_unfolds >= params.max_recfun_unfoldings() || (!params.unfold_recursive_functions() && p.uninterpreted))
        return BR_FAILED;
    auto args = b.args_view(n);
    if (p.recursive) {
        if (args.empty()) return BR_FAILED;
        for (auto arg : args) if (!ground_value(arg)) return BR_FAILED;
    }
    ++m_unfolds;
    vector<node_id> values;
    for (auto const& op : p.code) {
        if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (!op.decl) values.push_back(args[args.size() - op.variable - 1]);
        else {
            vector<node_id> children;
            for (auto child : op.children) children.push_back(values[child]);
            values.push_back(b.a.mk_app(op.decl, children));
        }
    }
    result = values.back(); return BR_REWRITE_FULL;
}
}
