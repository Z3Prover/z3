/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/rewrite_builder.h"
#include "ast/array_decl_plugin.h"
#include "ast/datatype_decl_plugin.h"
#include "ast/finite_set_decl_plugin.h"
#include "ast/seq_decl_plugin.h"
#include "util/map.h"

namespace arena {

uint64_t structural_index::hash(node_id n) {
    vector<node_id> todo{b.a.find(n)};
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto current = todo.back();
        if (m_hashes.contains(current.index)) { todo.pop_back(); continue; }
        bool ready = true;
        for (auto child : b.args_view(current)) {
            child = b.a.find(child);
            if (!m_hashes.contains(child.index)) { todo.push_back(child); ready = false; }
        }
        if (!ready) continue;
        uint64_t h = b.a.get_sort(current)->get_id();
        auto combine = [&](uint64_t v) { h ^= v + UINT64_C(0x9e3779b97f4a7c15) + (h << 6) + (h >> 2); };
        combine(b.a.get_kind(current));
        if (b.a.get_kind(current) == AST_APP) combine(b.a.get_decl(current)->get_id());
        else if (b.a.get_kind(current) == AST_VAR) combine(b.a.get_var_index(current));
        combine(b.a.num_args(current));
        for (auto child : b.args_view(current)) combine(m_hashes.at(b.a.find(child).index));
        m_hashes.emplace(current.index, h);
        todo.pop_back();
    }
    return m_hashes.at(b.a.find(n).index);
}

bool structural_index::contains(node_id n) {
    auto it = m_buckets.find(hash(n));
    if (it == m_buckets.end()) return false;
    for (auto prior : it->second)
        if (b.equal(prior, n)) return true;
    return false;
}

bool structural_index::insert(node_id n) {
    auto& bucket = m_buckets[hash(n)];
    for (auto prior : bucket)
        if (b.equal(prior, n)) return false;
    bucket.push_back(n);
    return true;
}

vector<node_id> rewrite_builder::copy_args(node_id n) const {
    vector<node_id> result;
    for (auto child : args_view(n)) result.push_back(child);
    return result;
}

bool rewrite_builder::is(node_id n, family_id family, decl_kind kind) const {
    return a.get_kind(n) == AST_APP && is_decl_of(a.get_decl(n), family, kind);
}

bool rewrite_builder::numeral(node_id n, rational& value) const {
    if (!is_arith(n, OP_NUM))
        return false;
    value = a.get_decl(n)->get_parameter(0).get_rational();
    return true;
}

bool rewrite_builder::bv_numeral(node_id n, rational& value) const {
    if (is_bv(n, OP_BIT0) || is_bv(n, OP_BIT1)) {
        value = rational(is_bv(n, OP_BIT1) ? 1 : 0);
        return true;
    }
    if (!is_bv(n, OP_BV_NUM))
        return false;
    value = a.get_decl(n)->get_parameter(0).get_rational();
    value = bv.norm(value, bv.get_bv_size(a.get_sort(n)));
    return true;
}

bool rewrite_builder::distinct(node_id x, node_id y) const {
    struct pair { node_id x, y; };
    sbuffer<pair, 8> todo;
    todo.push_back({x, y});
    u64_map<bool> seen;
    while (!todo.empty()) {
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto [x, y] = todo.back(); todo.pop_back();
        x = a.find(x);
        y = a.find(y);
        if (x == y || a.get_sort(x) != a.get_sort(y) ||
            a.get_kind(x) != AST_APP || a.get_kind(y) != AST_APP)
            continue;
        rational vx, vy;
        if ((numeral(x, vx) && numeral(y, vy)) || (bv_numeral(x, vx) && bv_numeral(y, vy))) {
            if (vx != vy) return true;
            continue;
        }
        auto* dx = a.get_decl(x);
        auto* dy = a.get_decl(y);
        if (!a.num_args(x) && !a.num_args(y)) {
            if (dx == dy) continue;
            app_ref ax(m.mk_const(dx), m), ay(m.mk_const(dy), m);
            if (m.are_distinct(ax, ay)) return true;
            continue;
        }
        auto family = dx->get_family_id();
        if (family == null_family_id || family != dy->get_family_id()) continue;
        auto kx = dx->get_decl_kind(), ky = dy->get_decl_kind();
        bool injective = false;
        if (family == m.get_family_id("datatype") && kx == OP_DT_CONSTRUCTOR && ky == OP_DT_CONSTRUCTOR) {
            if (dx != dy) return true;
            injective = true;
        }
        else if (family == m.get_family_id("seq")) {
            if ((kx == OP_SEQ_EMPTY && ky == OP_SEQ_UNIT) || (kx == OP_SEQ_UNIT && ky == OP_SEQ_EMPTY))
                return true;
            injective = kx == OP_SEQ_UNIT && ky == OP_SEQ_UNIT;
        }
        else if (family == m.get_family_id("finite_set")) {
            if ((kx == OP_FINITE_SET_EMPTY && ky == OP_FINITE_SET_SINGLETON) ||
                (kx == OP_FINITE_SET_SINGLETON && ky == OP_FINITE_SET_EMPTY))
                return true;
            injective = kx == OP_FINITE_SET_SINGLETON && ky == OP_FINITE_SET_SINGLETON;
        }
        else if (family == m.get_family_id("array"))
            injective = kx == OP_CONST_ARRAY && ky == OP_CONST_ARRAY;
        else if (family == arith.get_family_id())
            injective = kx == OP_COMPLEX && ky == OP_COMPLEX;
        if (injective && a.num_args(x) == a.num_args(y)) {
            if (x.index > y.index) std::swap(x, y);
            uint64_t key = (uint64_t(x.index) << 32) | y.index;
            if (seen.contains(key)) continue;
            seen.insert(key, true);
            for (unsigned i = 0; i < a.num_args(x); ++i)
                todo.push_back({a.arg(x, i), a.arg(y, i)});
        }
    }
    return false;
}

bool rewrite_builder::equal(node_id x, node_id y) const {
    struct pair { node_id x, y; };
    vector<pair> todo;
    todo.push_back({x, y});
    u64_map<bool> seen;
    while (!todo.empty()) {
        auto p = todo.back();
        todo.pop_back();
        p.x = a.find(p.x);
        p.y = a.find(p.y);
        if (p.x == p.y)
            continue;
        uint64_t key = (uint64_t(p.x.index) << 32) | p.y.index;
        if (seen.contains(key))
            continue;
        seen.insert(key, true);
        a.count(&rewrite_arena::statistics::comparison_pairs);
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (a.get_sort(p.x) != a.get_sort(p.y) || a.get_kind(p.x) != a.get_kind(p.y) ||
            a.num_args(p.x) != a.num_args(p.y))
            return false;
        switch (a.get_kind(p.x)) {
        case AST_VAR:
            if (a.get_var_index(p.x) != a.get_var_index(p.y))
                return false;
            break;
        case AST_QUANTIFIER:
            if (!a.same_binder(p.x, p.y))
                return false;
            break;
        default:
            if (a.get_decl(p.x) != a.get_decl(p.y))
                return false;
            break;
        }
        for (unsigned i = 0; i < a.num_args(p.x); ++i)
            todo.push_back({a.arg(p.x, i), a.arg(p.y, i)});
    }
    return true;
}

int rewrite_builder::compare(node_id x, node_id y) const {
    struct pair { node_id x, y; };
    vector<pair> todo;
    todo.push_back({x, y});
    u64_map<bool> seen;
    while (!todo.empty()) {
        auto p = todo.back();
        todo.pop_back();
        p.x = a.find(p.x);
        p.y = a.find(p.y);
        if (p.x == p.y)
            continue;
        uint64_t key = (uint64_t(p.x.index) << 32) | p.y.index;
        if (seen.contains(key))
            continue;
        seen.insert(key, true);
        a.count(&rewrite_arena::statistics::comparison_pairs);
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto kx = a.get_kind(p.x), ky = a.get_kind(p.y);
        if (kx != ky)
            return kx < ky ? -1 : 1;
        if (kx == AST_QUANTIFIER && !a.same_binder(p.x, p.y))
            return p.x.index < p.y.index ? -1 : 1;
        unsigned dx = kx == AST_APP ? a.get_decl(p.x)->get_id() :
                      kx == AST_VAR ? a.get_var_index(p.x) : a.get_quantifier_template(p.x)->get_id();
        unsigned dy = ky == AST_APP ? a.get_decl(p.y)->get_id() :
                      ky == AST_VAR ? a.get_var_index(p.y) : a.get_quantifier_template(p.y)->get_id();
        if (dx != dy)
            return dx < dy ? -1 : 1;
        if (a.num_args(p.x) != a.num_args(p.y))
            return a.num_args(p.x) < a.num_args(p.y) ? -1 : 1;
        for (unsigned i = a.num_args(p.x); i > 0; --i)
            todo.push_back({a.arg(p.x, i - 1), a.arg(p.y, i - 1)});
    }
    return 0;
}

node_id rewrite_builder::mk(family_id family, decl_kind kind, argument_view args,
                            unsigned num_params, parameter const* params, sort* range) {
    return mk_core(m_hash_consing, family, kind, args, num_params, params, range);
}

node_id rewrite_builder::mk_app(func_decl* decl, argument_view args) {
    sbuffer<node_id, 3> children;
    if (!args.contiguous())
        for (auto arg : args) children.push_back(arg);
    auto* data = args.contiguous() ? args.data() : children.data();
    return m_hash_consing ? a.mk_shared_app(decl, args.size(), data) : a.mk_app(decl, args.size(), data);
}

node_id rewrite_builder::mk_shared(family_id family, decl_kind kind, argument_view args,
                                   unsigned num_params, parameter const* params, sort* range) {
    return mk_core(true, family, kind, args, num_params, params, range);
}

node_id rewrite_builder::mk_core(bool shared, family_id family, decl_kind kind, argument_view args,
                                unsigned num_params, parameter const* params, sort* range) {
    if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    if (family == arith.get_family_id() && (kind == OP_DIV || kind == OP_IDIV) && args.size() > 2) {
        auto mark = a.mark();
        try {
            auto result = args[0];
            for (unsigned i = 1; i < args.size(); ++i)
                result = mk_core(shared, family, kind, {result, args[i]}, num_params, params, range);
            return result;
        }
        catch (...) {
            a.rollback(mark);
            throw;
        }
    }
    ptr_buffer<sort, 3> domain;
    sbuffer<node_id, 3> children;
    for (auto arg : args)
        domain.push_back(a.get_sort(arg));
    if (!args.contiguous())
        for (auto arg : args) children.push_back(arg);
    func_decl_ref decl(m.mk_func_decl(family, kind, num_params, params, domain.size(), domain.data(), range), m);
    auto* data = args.contiguous() ? args.data() : children.data();
    return shared ? a.mk_shared_app(decl, args.size(), data) : a.mk_app(decl, args.size(), data);
}

node_id rewrite_builder::number(rational const& value, sort* s) {
    parameter params[] = {parameter(value), parameter(arith.is_int(s) ? 1 : 0)};
    return mk(arith.get_family_id(), OP_NUM, {}, 2, params, s);
}

node_id rewrite_builder::bv_number(rational const& value, unsigned width) {
    parameter params[] = {parameter(bv.norm(value, width)), parameter(static_cast<int>(width))};
    return mk_bv(OP_BV_NUM, {}, 2, params);
}

node_id rewrite_builder::negate(node_id n) {
    if (is_true(n))
        return boolean(false);
    if (is_false(n))
        return boolean(true);
    if (is_basic(n, OP_NOT))
        return a.arg(n, 0);
    return mk_basic(OP_NOT, {n});
}

}
