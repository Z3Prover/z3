/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena2/arena2_recfun_rewriter.h"
#include "ast/datatype_decl_plugin.h"
#include "params/rewriter_params.hpp"
#include "util/map.h"

namespace arena2 {
recfun_rewriter::recfun_rewriter(rewrite_builder& builder, params_ref const& p):
    rewriter_plugin(p), b(builder), u(builder.m), m_pins(builder.m), m_generation(u.get_generation()) {}

void recfun_rewriter::updt_params(params_ref const& p) {
    rewriter_plugin::updt_params(p);
    m_unfolds = 0;
}

bool recfun_rewriter::refresh_definitions() {
    m_unfolds = 0;
    if (u.get_generation() == m_generation) return false;
    m_generation = u.get_generation();
    m_index.reset(); m_programs.reset(); m_pins.reset();
    return true;
}

recfun_rewriter::program const* recfun_rewriter::compile(func_decl* f) {
    unsigned index;
    if (m_index.find(f, index)) return &m_programs[index];
    if (!u.has_def(f)) return nullptr;
    auto* rhs = u.get_def(f).get_rhs();
    if (!rhs) return nullptr;
    struct frame { expr* term; bool expanded; };
    vector<frame> todo;
    obj_map<expr, unsigned> indices;
    program p;
    todo.push_back({rhs, false});
    while (!todo.empty() && p.supported) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto [term, expanded] = todo.back(); todo.pop_back();
        if (indices.contains(term)) continue;
        if (is_quantifier(term)) { p.supported = false; break; }
        if (!expanded && is_app(term)) {
            todo.push_back({term, true});
            for (auto* child : *to_app(term)) todo.push_back({child, false});
            continue;
        }
        instruction op;
        if (is_var(term)) {
            op.variable = to_var(term)->get_idx();
            if (op.variable >= f->get_arity()) { p.supported = false; break; }
        }
        else {
            auto* app = to_app(term);
            op.decl = app->get_decl();
            p.recursive |= op.decl->get_family_id() == get_family_id();
            p.uninterpreted |= op.decl->get_family_id() == null_family_id;
            for (auto* child : *app) op.children.push_back(indices[child]);
        }
        indices.insert(term, p.code.size());
        p.code.push_back(std::move(op));
    }
    // Pin only after a completed compilation: a canceled one is retried.
    if (p.supported) {
        for (auto const& op : p.code)
            if (op.decl) m_pins.push_back(op.decl);
    }
    else p.code.reset();
    m_pins.push_back(f);
    m_index.insert(f, m_programs.size());
    m_programs.push_back(std::move(p));
    return &m_programs.back();
}

bool recfun_rewriter::ground_value(node_id n) const {
    datatype::util dt(b.m);
    u_map<bool> seen;
    vector<node_id> todo;
    todo.push_back(n);
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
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

std::pair<br_status, symbol> recfun_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id()) return {BR_FAILED, symbol::null};
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    if (u.get_generation() != m_generation) return {BR_FAILED, symbol::null};
    auto const* compiled = compile(b.a.get_decl(n));
    if (!compiled || !compiled->supported) return {BR_FAILED, symbol::null};
    auto const& p = *compiled;
    rewriter_params params(*m_params);
    if (m_unfolds >= params.max_recfun_unfoldings() || (!params.unfold_recursive_functions() && p.uninterpreted))
        return {BR_FAILED, symbol::null};
    auto args = b.args_view(n);
    if (p.recursive) {
        if (args.empty()) return {BR_FAILED, symbol::null};
        for (auto arg : args) if (!ground_value(arg)) return {BR_FAILED, symbol::null};
    }
    ++m_unfolds;
    vector<node_id> values;
    for (auto const& op : p.code) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (!op.decl) values.push_back(args[args.size() - op.variable - 1]);
        else {
            vector<node_id> children;
            for (auto child : op.children) children.push_back(values[child]);
            values.push_back(b.mk_app(op.decl, children));
        }
    }
    result = values.back(); return {BR_REWRITE_FULL, symbol::null};
}
}
