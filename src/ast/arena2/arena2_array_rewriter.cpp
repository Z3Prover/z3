/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena2/arena2_array_rewriter.h"
#include "ast/arena2/arena2_der_rewriter.h"
#include "params/array_rewriter_params.hpp"

namespace arena2 {

lbool array_rewriter::compare_indices(argument_view x, argument_view y, unsigned count) const {
    bool unknown = false;
    for (unsigned i = 1; i <= count; ++i) {
        if (b.equal(x[i], y[i])) continue;
        if (b.distinct(x[i], y[i]))
            return l_false;
        unknown = true;
    }
    return unknown ? l_undef : l_true;
}

node_id array_rewriter::mk_with_array(decl_kind k, argument_view args, node_id array) {
    sbuffer<node_id, 3> children;
    children.push_back(array);
    for (unsigned i = 1; i < args.size(); ++i) children.push_back(args[i]);
    return mk(k, children);
}

// A settled value node (its expression is its normal form), as legacy's are_values test.
bool array_rewriter::value_index(node_id n) const {
    n = b.a.find(n);
    return b.a.is_settled(n) && b.m.is_value(b.a.get_expr(n));
}

// A term with exactly one query use that is not shared: the arena counterpart of legacy's
// get_ref_count() == 1. Outside a query (no query uses) nothing is private.
bool array_rewriter::private_use(node_id n) const {
    return b.a.query_uses(n) == 1 && b.can_flatten(n);
}

// Bounded lookahead: the select reaches a value through constant arrays, stores with
// decided indices and ites whose arms both resolve.
bool array_rewriter::select_resolves(argument_view args, node_id branch, unsigned& budget) const {
    while (budget > 0) {
        --budget;
        if (is(branch, OP_CONST_ARRAY)) return true;
        if (b.is_basic(branch, OP_ITE))
            return select_resolves(args, b.a.arg(branch, 1), budget) && select_resolves(args, b.a.arg(branch, 2), budget);
        if (!is(branch, OP_STORE)) return false;
        auto cmp = compare_indices(args, b.args_view(branch), args.size() - 1);
        if (cmp == l_true) return true;
        if (cmp == l_undef) return false;
        branch = b.a.arg(branch, 0);
    }
    return false;
}

bool array_rewriter::push_select_ite(argument_view args, node_id ite) const {
    unsigned budget = 16;
    auto yes = b.a.arg(ite, 1), no = b.a.arg(ite, 2);
    bool yes_resolves = select_resolves(args, yes, budget), no_resolves = select_resolves(args, no, budget);
    if (yes_resolves && no_resolves) return true;
    return private_use(ite) && ((yes_resolves && private_use(yes)) || (no_resolves && private_use(no)));
}

br_status array_rewriter::select(argument_view args, node_id& result, symbol& rule) {    auto const& p = opt();
    auto current = args[0];
    if (b.a.get_kind(current) == AST_QUANTIFIER &&
        is_lambda(b.a.get_quantifier_template(current)) &&
        b.a.num_decls(current) == args.size() - 1) {
        vector<node_id> bindings;
        for (unsigned i = args.size(); --i > 0;) bindings.push_back(args[i]);
        result = arena_der_rewriter(b).instantiate(b.a.arg(current, 0), bindings);
        return BR_REWRITE_FULL;
    }
    while (is(current, OP_STORE)) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto stored = b.args_view(current);
        auto cmp = compare_indices(args, stored, args.size() - 1);
        if (cmp == l_true) { result = stored.back(); return BR_DONE; }
        if (cmp == l_false) { current = stored[0]; continue; }
        // Imported from legacy (N10.2): value indices that are neither equal nor provably
        // distinct, e.g. compound sequence or array values, also expand.
        bool values = !p.blast_select_store && !is(stored[0], OP_CONST_ARRAY);
        for (unsigned i = 1; values && i < args.size(); ++i)
            values = value_index(args[i]) && value_index(stored[i]);
        // Legacy expand_select_store also expands over a store chain whose base is read only
        // by this store (ref_count 1); arena2 asks for one private query use (N10.5).
        bool private_base = p.expand_select_store && is(stored[0], OP_STORE) && private_use(stored[0]);
        if (!opt().private_store &&
            (p.blast_select_store || values || private_base ||
             (p.expand_select_store && !is(stored[0], OP_STORE)) || is(stored[0], OP_CONST_ARRAY))) {
            if (values) rule = symbol("arena.array.select-store-values");
            else if (private_base) rule = symbol("arena.array.select-store-private");
            vector<node_id> equalities;
            for (unsigned i = 1; i < args.size(); ++i)
                equalities.push_back(b.mk_basic(OP_EQ, {stored[i], args[i]}));
            auto condition = equalities.size() == 1 ? equalities[0] : b.mk_basic(OP_AND, equalities);
            auto fallback = mk_with_array(OP_SELECT, args, stored[0]);
            result = b.mk_basic(OP_ITE, {condition, stored.back(), fallback});
            return BR_REWRITE_FULL;
        }
        break;
    }
    if (is(current, OP_CONST_ARRAY)) { result = b.a.arg(current, 0); return BR_DONE; }
    if (is(current, OP_ARRAY_MAP)) {
        auto mapped = current;
        auto* f = arrays.get_map_func_decl(b.a.get_decl(mapped));
        vector<node_id> values;
        for (auto array : b.args_view(mapped)) {
            values.push_back(mk_with_array(OP_SELECT, args, array));
        }
        result = b.mk_app(f, values);
        return BR_REWRITE_FULL;
    }
    if (is(current, OP_AS_ARRAY)) {
        auto* f = arrays.get_as_array_func_decl(b.a.get_decl(current));
        sbuffer<node_id, 3> indices;
        for (auto index : args.subview(1, args.size() - 1)) indices.push_back(index);
        result = b.mk_app(f, indices);
        return BR_REWRITE1;
    }
    // Legacy also pushes a select into an ite with a branch read only by that ite (N10.5).
    // arena2 pushes only when it makes progress: into a private ite through a private branch
    // where the select resolves, or into any ite whose branches both resolve. Pushing into a
    // shared ite otherwise builds a parallel ite tree per read index while the original stays
    // (the legacy condition grew 29 of 40 changed pipeline outputs and timed out twice).
    if (b.is_basic(current, OP_ITE) && (p.expand_select_ite || (!p.private_store && push_select_ite(args, current)))) {
        if (!p.expand_select_ite) rule = symbol("arena.array.select-ite-progress");
        auto branch = b.args_view(current);
        auto yes = mk_with_array(OP_SELECT, args, branch[1]);
        auto no = mk_with_array(OP_SELECT, args, branch[2]);
        result = b.mk_basic(OP_ITE, {branch[0], yes, no});
        return BR_REWRITE_FULL;
    }
    if (current != args[0]) { result = mk_with_array(OP_SELECT, args, current); return BR_REWRITE1; }
    return BR_FAILED;
}

// Imported from the legacy array_rewriter (ARENA2_PLAN.md 19.11 N10.1):
// store(store(...store(store(a, i, v), j1, w1)..., jk, wk), i, u)
//   -> store(store(...store(a, j1, w1)..., jk, wk), i, u)
// when every jm is provably different from i; at most 10 stores are inspected.
// Unlike legacy, every rebuilt or dropped store must be private (b.can_flatten): squashing
// below a shared store duplicates its chain (QF_ABV dwp try5 grew 8% in N10.1's first build).
bool array_rewriter::squash_store(argument_view args, node_id& result) {
    vector<node_id> parents;
    node_id a = args[0];
    for (unsigned rounds = 0; is(a, OP_STORE) && rounds < 10; ++rounds) {
        if (!b.can_flatten(a)) return false;
        auto nested = b.args_view(a);
        auto cmp = compare_indices(args, nested, args.size() - 2);
        if (cmp == l_undef) return false;
        if (cmp == l_true) {
            result = nested[0];
            for (unsigned i = parents.size(); i-- > 0;) result = mk_with_array(OP_STORE, b.args_view(parents[i]), result);
            result = mk_with_array(OP_STORE, args, result);
            return true;
        }
        parents.push_back(a);
        a = nested[0];
    }
    return false;
}

br_status array_rewriter::store(argument_view args, node_id& result, symbol& rule) {
    if (is(args[0], OP_STORE)) {
        auto nested = b.args_view(args[0]);
        auto cmp = compare_indices(args, nested, args.size() - 2);
        if (cmp == l_true) {
            result = mk_with_array(OP_STORE, args, nested[0]);
            return BR_REWRITE_FULL;
        }
        if (cmp == l_false && opt().sort_store) {
            int order = 0;
            for (unsigned i = 1; !order && i + 1 < args.size(); ++i) order = b.compare(args[i], nested[i]);
            if (order < 0) {
                auto inner = mk_with_array(OP_STORE, args, nested[0]);
                result = mk_with_array(OP_STORE, nested, inner);
                return BR_REWRITE_FULL;
            }
        }
        if (cmp == l_false && squash_store(args, result)) {
            rule = symbol("arena.array.squash-store");
            return BR_REWRITE2;
        }
    }
    if (is(args[0], OP_CONST_ARRAY) && b.equal(b.a.arg(args[0], 0), args.back())) {
        result = args[0];
        return BR_DONE;
    }
    if (is(args.back(), OP_SELECT)) {
        auto selected = b.args_view(args.back());
        if (selected.size() + 1 == args.size() && b.equal(args[0], selected[0]) &&
            compare_indices(args, selected, args.size() - 2) == l_true) {
            result = args[0];
            return BR_DONE;
        }
    }
    return BR_FAILED;
}

node_id array_rewriter::mk_bool_map(decl_kind op, argument_view operands) {
    ptr_buffer<sort, 3> domain;
    domain.resize(operands.size(), b.m.mk_bool_sort());
    func_decl_ref f(b.m.mk_func_decl(b.m.get_basic_family_id(), op, 0, nullptr,
                                   domain.size(), domain.data()), b.m);
    parameter param(f.get());
    return b.mk(get_family_id(), OP_ARRAY_MAP, operands, 1, &param);
}

bool array_rewriter::is_bool_map(node_id n, decl_kind op) const {
    if (!is(n, OP_ARRAY_MAP)) return false;
    auto* f = arrays.get_map_func_decl(b.a.get_decl(n));
    return f->get_family_id() == b.m.get_basic_family_id() && f->get_decl_kind() == op;
}

// map rules imported from the legacy array_rewriter (ARENA2_PLAN.md 19.11 N10.3).
std::pair<br_status, symbol> array_rewriter::reduce_map(node_id n, node_id& result) {
    auto* decl = b.a.get_decl(n);
    auto* f = arrays.get_map_func_decl(decl);
    vector<node_id> operands;
    for (auto arg : b.args_view(n)) operands.push_back(arg);
    // map_f(store(a1, I, v1), ..., const(c), ...) -> store(map_f(a1, ..., const(c), ...), I, f(v1, ..., c, ...));
    // with constant arrays only, const(f(c1, ..., cn)).
    node_id first_store{};
    bool same = true;
    for (auto arg : operands) {
        if (is(arg, OP_CONST_ARRAY)) continue;
        if (!is(arg, OP_STORE)) { same = false; break; }
        if (first_store == node_id{}) { first_store = arg; continue; }
        auto x = b.args_view(arg), y = b.args_view(first_store);
        same = x.size() == y.size();
        for (unsigned j = 1; same && j + 1 < x.size(); ++j) same = b.equal(x[j], y[j]);
        if (!same) break;
    }
    if (same) {
        vector<node_id> bases, values, indices;
        for (auto arg : operands) {
            if (is(arg, OP_CONST_ARRAY)) {
                bases.push_back(arg);
                values.push_back(b.a.arg(arg, 0));
                continue;
            }
            auto x = b.args_view(arg);
            bases.push_back(x[0]);
            values.push_back(x.back());
        }
        if (first_store != node_id{}) {
            auto y = b.args_view(first_store);
            for (unsigned j = 1; j + 1 < y.size(); ++j) indices.push_back(y[j]);
        }
        auto value = b.mk_app(f, values);
        if (first_store == node_id{}) {
            parameter s(b.a.get_sort(n));
            result = b.mk(get_family_id(), OP_CONST_ARRAY, {value}, 1, &s);
            return {BR_REWRITE_FULL, symbol::null};
        }
        vector<node_id> children;
        children.push_back(b.mk_app(decl, bases));
        for (auto i : indices) children.push_back(i);
        children.push_back(value);
        result = mk(OP_STORE, children);
        return {BR_REWRITE_FULL, symbol("arena.array.map-store")};
    }
    // map_f(lambda x. b1, ..., const(c), ...) -> lambda x. f(b1, ..., c, ...)
    node_id lambda{};
    for (auto arg : operands) {
        if (is(arg, OP_CONST_ARRAY)) continue;
        if (b.a.get_kind(arg) == AST_QUANTIFIER && is_lambda(b.a.get_quantifier_template(arg))) {
            lambda = arg;
            continue;
        }
        lambda = node_id{};
        break;
    }
    if (lambda != node_id{}) {
        unsigned bound = b.a.num_decls(lambda);
        arena_der_rewriter der(b);
        vector<node_id> bodies;
        for (auto arg : operands) {
            auto body = b.a.arg(arg, 0);
            bodies.push_back(is(arg, OP_CONST_ARRAY) ? der.shift_vars(body, bound) : body);
        }
        auto body = b.mk_app(f, bodies);
        result = b.a.mk_quantifier(b.a.get_quantifier_template(lambda), body);
        return {BR_REWRITE_FULL, symbol("arena.array.map-lambda")};
    }
    if (f->get_family_id() != b.m.get_basic_family_id()) return {BR_FAILED, symbol::null};
    auto k = f->get_decl_kind();
    if (k == OP_NOT && operands.size() == 1 && is_bool_map(operands[0], OP_NOT)) {
        result = b.a.arg(operands[0], 0);
        return {BR_DONE, symbol("arena.array.map-not-not")};
    }
    if (k == OP_AND || k == OP_OR) return reduce_junction(n, k == OP_AND, result);
    return {BR_FAILED, symbol::null};
}

// AND/OR maps: flatten private nested maps of the same operator, drop duplicates, detect
// a complemented operand (a & !a = false, a | !a = true), and for AND drop conjuncts from
// a private negated conjunction: a & !(a & b) -> a & !b.
std::pair<br_status, symbol> array_rewriter::reduce_junction(node_id n, bool conjunction, node_id& result) {
    auto op = conjunction ? OP_AND : OP_OR;
    identity_index seen(b);
    vector<node_id> todo, es;
    for (auto arg : b.args_view(n)) todo.push_back(arg);
    bool change = false;
    for (unsigned i = 0; i < todo.size(); ++i) {
        auto e = todo[i];
        if (seen.contains(e)) { change = true; continue; }
        seen.insert(e);
        if (is_bool_map(e, op) && b.can_flatten(e)) {
            change = true;
            for (auto arg : b.args_view(e)) todo.push_back(arg);
        }
        else
            es.push_back(e);
    }
    auto constant = [&](bool value) {
        auto element = b.boolean(value);
        parameter s(b.a.get_sort(n));
        return b.mk(get_family_id(), OP_CONST_ARRAY, {element}, 1, &s);
    };
    for (unsigned j = 0; j < es.size(); ++j) {
        if (!is_bool_map(es[j], OP_NOT)) continue;
        auto inner = b.a.arg(es[j], 0);
        if (seen.contains(inner)) {
            result = constant(!conjunction);
            return {BR_DONE, symbol(conjunction ? "arena.array.map-and-complement" : "arena.array.map-or-complement")};
        }
        if (!conjunction || !is_bool_map(inner, OP_AND) || !b.can_flatten(inner) || !b.can_flatten(es[j])) continue;
        vector<node_id> rest;
        for (auto g : b.args_view(inner))
            if (!seen.contains(g)) rest.push_back(g);
        if (rest.size() == b.a.num_args(inner)) continue;
        if (rest.empty()) {
            result = constant(false);
            return {BR_DONE, symbol("arena.array.map-and-complement")};
        }
        auto reduced = rest.size() == 1 ? rest[0] : mk_bool_map(OP_AND, rest);
        es[j] = mk_bool_map(OP_NOT, {reduced});
        change = true;
    }
    if (!change) return {BR_FAILED, symbol::null};
    result = es.size() == 1 ? es[0] : mk_bool_map(op, es);
    return {BR_REWRITE1, symbol(conjunction ? "arena.array.map-and-flatten" : "arena.array.map-or-flatten")};
}

std::pair<br_status, symbol> array_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != get_family_id()) return {BR_FAILED, symbol::null};
    auto args = b.args_view(n);
    auto kind = b.a.get_decl(n)->get_decl_kind();
    if ((kind == OP_SET_UNION || kind == OP_SET_INTERSECT) && args.size() == 1) {
        result = args[0];
        return {BR_DONE, symbol::null};
    }
    auto map = [&](decl_kind op, argument_view operands) { return mk_bool_map(op, operands); };
    switch (kind) {
    case OP_SELECT: {
        symbol rule;
        auto st = select(args, result, rule);
        return {st, rule};
    }
    case OP_STORE: {
        symbol rule;
        auto st = store(args, result, rule);
        return {st, rule};
    }
    case OP_ARRAY_MAP:
        return reduce_map(n, result);
    case OP_SET_UNION:
        result = map(OP_OR, args);
        return {BR_REWRITE_FULL, symbol::null};
    case OP_SET_INTERSECT:
        result = map(OP_AND, args);
        return {BR_REWRITE_FULL, symbol::null};
    case OP_SET_COMPLEMENT:
        result = map(OP_NOT, args);
        return {BR_REWRITE_FULL, symbol::null};
    case OP_SET_DIFFERENCE: {
        auto complement = map(OP_NOT, {args[1]});
        result = map(OP_AND, {args[0], complement});
        return {BR_REWRITE_FULL, symbol::null};
    }
    case OP_SET_SUBSET: {
        auto intersection = map(OP_AND, args);
        result = b.mk_basic(OP_EQ, {intersection, args[0]});
        return {BR_REWRITE_FULL, symbol::null};
    }
    default: return {BR_FAILED, symbol::null};
    }
}

bool array_rewriter::is_lambda_node(node_id n) const {
    return b.a.get_kind(n) == AST_QUANTIFIER && is_lambda(b.a.get_quantifier_template(n));
}

// forall x. body over the binders of lambda, marked "generated" like the legacy rewriter.
node_id array_rewriter::mk_generated_forall(node_id lambda, node_id body) {
    quantifier* q = b.a.get_quantifier_template(lambda);
    ptr_buffer<sort> sorts;
    buffer<symbol> names;
    for (unsigned i = 0; i < q->get_num_decls(); ++i) {
        sorts.push_back(q->get_decl_sort(i));
        names.push_back(q->get_decl_name(i));
    }
    quantifier_ref t(b.m.mk_quantifier(forall_k, sorts.size(), sorts.data(), names.data(), b.m.mk_true(), 0,
                                       symbol::null, symbol("generated")), b.m);
    return b.a.mk_quantifier(t, body);
}

// lhs = rhs over store chains with constant bases c and d: the arrays agree at every
// stored index of either side and c = d.
node_id array_rewriter::store_pointwise(node_id lhs, node_id rhs, node_id lhs_base, node_id rhs_base) {
    vector<node_id> fmls, indices;
    for (auto side : {lhs, rhs}) {
        for (auto e = side; is(e, OP_STORE); e = b.a.arg(e, 0)) {
            indices.reset();
            indices.push_back(lhs);
            auto view = b.args_view(e);
            for (unsigned j = 1; j + 1 < view.size(); ++j) indices.push_back(view[j]);
            auto l = mk(OP_SELECT, indices);
            indices[0] = rhs;
            auto r = mk(OP_SELECT, indices);
            fmls.push_back(b.mk_basic(OP_EQ, {l, r}));
        }
    }
    auto v = b.a.arg(lhs_base, 0);
    auto w = b.a.arg(rhs_base, 0);
    fmls.push_back(b.mk_basic(OP_EQ, {v, w}));
    return fmls.size() == 1 ? fmls[0] : b.mk_basic(OP_AND, fmls);
}

// store(...store(a, I1, v1)..., Ik, vk) -> lambda X. ite(X = Ik, vk, ... ite(X = I1, v1, a[X]))
node_id array_rewriter::expand_store(node_id s) {
    sort* srt = b.a.get_sort(s);
    unsigned arity = get_array_arity(srt);
    vector<node_id> stores;
    for (; is(s, OP_STORE); s = b.a.arg(s, 0)) stores.push_back(s);
    arena_der_rewriter der(b);
    ptr_buffer<sort> sorts;
    buffer<symbol> names;
    vector<node_id> vars, select;
    for (unsigned i = 0; i < arity; ++i) {
        sorts.push_back(get_array_domain(srt, i));
        names.push_back(symbol(i));
        vars.push_back(b.mk_var(arity - i - 1, get_array_domain(srt, i)));
    }
    select.push_back(der.shift_vars(s, arity));
    for (auto v : vars) select.push_back(v);
    auto result = mk(OP_SELECT, select);
    for (unsigned k = stores.size(); k-- > 0;) {
        vector<node_id> eqs;
        for (unsigned i = 0; i < arity; ++i) {
            auto index = der.shift_vars(b.a.arg(stores[k], i + 1), arity);
            eqs.push_back(b.mk_basic(OP_EQ, {vars[i], index}));
        }
        auto value = der.shift_vars(b.a.arg(stores[k], arity + 1), arity);
        auto condition = eqs.size() == 1 ? eqs[0] : b.mk_basic(OP_AND, eqs);
        result = b.mk_basic(OP_ITE, {condition, value, result});
    }
    quantifier_ref t(b.m.mk_lambda(sorts.size(), sorts.data(), names.data(), b.a.get_expr(result)), b.m);
    return b.a.mk_quantifier(t, result);
}

// Legacy counts reference counts of the bases; arena2 counts query uses.
bool array_rewriter::is_expandable_store(node_id s) const {
    unsigned count = 0, depth = 0;
    for (; is(s, OP_STORE); ++depth) {
        s = b.a.arg(s, 0);
        count += b.a.query_uses(s);
    }
    return depth >= 3 && count <= 2 * depth;
}

std::pair<br_status, symbol> array_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    if (is(lhs, OP_CONST_ARRAY) && is(rhs, OP_CONST_ARRAY)) {
        result = b.mk_basic(OP_EQ, {b.a.arg(lhs, 0), b.a.arg(rhs, 0)});
        return {BR_REWRITE1, symbol::null};
    }
    // Extensionality (N10.4): const(v) = lambda X. t and lambda X. s = lambda X. t become foralls.
    if (is(rhs, OP_CONST_ARRAY) && is_lambda_node(lhs)) std::swap(lhs, rhs);
    if (is(lhs, OP_CONST_ARRAY) && is_lambda_node(rhs)) {
        auto value = arena_der_rewriter(b).shift_vars(b.a.arg(lhs, 0), b.a.num_decls(rhs));
        auto body = b.mk_basic(OP_EQ, {b.a.arg(rhs, 0), value});
        result = mk_generated_forall(rhs, body);
        return {BR_REWRITE_FULL, symbol("arena.array.eq-lambda")};
    }
    if (is_lambda_node(lhs) && is_lambda_node(rhs)) {
        auto* l = b.a.get_quantifier_template(lhs);
        auto* r = b.a.get_quantifier_template(rhs);
        bool same = l->get_num_decls() == r->get_num_decls();
        for (unsigned i = 0; same && i < l->get_num_decls(); ++i) same = l->get_decl_sort(i) == r->get_decl_sort(i);
        if (same) {
            auto body = b.mk_basic(OP_EQ, {b.a.arg(lhs, 0), b.a.arg(rhs, 0)});
            result = mk_generated_forall(lhs, body);
            return {BR_REWRITE_FULL, symbol("arena.array.eq-lambda")};
        }
    }
    if (!is(lhs, OP_STORE)) std::swap(lhs, rhs);
    if (is(lhs, OP_STORE) && b.equal(b.a.arg(lhs, 0), rhs)) {
        auto args = b.args_view(lhs);
        auto value = args.back();
        auto selected = mk(OP_SELECT, args.subview(0, args.size() - 1));
        result = b.mk_basic(OP_EQ, {selected, value});
        return {BR_REWRITE_FULL, symbol::null};
    }
    // Store chains over constant arrays (N10.4, legacy mk_eq_core).
    unsigned num_lhs = 0, num_rhs = 0;
    auto lhs_base = lhs, rhs_base = rhs;
    for (; is(lhs_base, OP_STORE); ++num_lhs) lhs_base = b.a.arg(lhs_base, 0);
    for (; is(rhs_base, OP_STORE); ++num_rhs) rhs_base = b.a.arg(rhs_base, 0);
    bool const_bases = is(lhs_base, OP_CONST_ARRAY) && is(rhs_base, OP_CONST_ARRAY);
    sort* array_sort = b.a.get_sort(lhs);
    unsigned arity = get_array_arity(array_sort);
    unsigned num_stores = num_lhs + num_rhs;
    // Some index outside the stores exists, so the constants must agree.
    auto domain_is_larger_than = [&]() {
        rational size(1);
        for (unsigned i = 0; i < arity; ++i) {
            sort* d = get_array_domain(array_sort, i);
            if (b.m.is_uninterp(d)) continue;
            if (d->is_infinite()) return true;
            if (d->is_very_big()) return false;
            size *= rational(d->get_num_elements().size(), rational::ui64());
            if (size > rational(num_stores, rational::ui64())) return true;
        }
        return false;
    };
    auto has_large_domain = [&]() {
        uint64_t size = 1;
        for (unsigned i = 0; i < arity; ++i) {
            sort* d = get_array_domain(array_sort, i);
            if (b.m.is_uninterp(d)) continue;
            if (d->is_infinite() || d->is_very_big()) return true;
            auto n = d->get_num_elements().size();
            if (n > num_stores) return true;
            size *= n;
            if (size > num_stores) return true;
        }
        return false;
    };
    if (const_bases && num_stores > 0 && domain_is_larger_than()) {
        result = store_pointwise(lhs, rhs, lhs_base, rhs_base);
        return {BR_REWRITE_FULL, symbol("arena.array.eq-store-const")};
    }
    // Stores indexed by values are evaluated in a fixed finite universe; expanding them into
    // lambdas would only produce quantifiers.
    auto has_value_indices = [&](node_id e) {
        for (; is(e, OP_STORE); e = b.a.arg(e, 0))
            for (unsigned i = 1; i <= arity; ++i)
                if (!value_index(b.a.arg(e, i))) return false;
        return true;
    };
    if (const_bases && num_stores > 0 && !(has_value_indices(lhs) && has_value_indices(rhs))) {
        for (unsigned i = 0; i < arity; ++i) {
            if (!b.m.is_uninterp(get_array_domain(array_sort, i))) continue;
            // The stores may cover the entire uninterpreted domain.
            auto l = expand_store(lhs);
            auto r = expand_store(rhs);
            result = b.mk_basic(OP_EQ, {l, r});
            return {BR_REWRITE_FULL, symbol("arena.array.eq-store-lambda")};
        }
    }
    if (opt().expand_store_eq && const_bases && num_stores > 0 && has_large_domain()) {
        result = store_pointwise(lhs, rhs, lhs_base, rhs_base);
        return {BR_REWRITE_FULL, symbol("arena.array.eq-store-const")};
    }
    if (opt().expand_nested_stores) {
        bool expand_lhs = is_expandable_store(lhs), expand_rhs = is_expandable_store(rhs);
        if (expand_lhs || expand_rhs) {
            auto l = expand_lhs ? expand_store(lhs) : lhs;
            auto r = expand_rhs ? expand_store(rhs) : rhs;
            result = b.mk_basic(OP_EQ, {l, r});
            return {BR_REWRITE_FULL, symbol("arena.array.eq-nested-stores")};
        }
    }
    if (opt().expand_store_eq) {
        auto left = lhs, right = rhs;
        vector<node_id> stores;
        while (is(left, OP_STORE)) { stores.push_back(left); left = b.a.arg(left, 0); }
        while (is(right, OP_STORE)) { stores.push_back(right); right = b.a.arg(right, 0); }
        if (!stores.empty() && b.equal(left, right)) {
            vector<node_id> equalities;
            for (auto st : stores) {
                auto args = b.args_view(st);
                auto indices = args.subview(0, args.size() - 1);
                auto l = mk_with_array(OP_SELECT, indices, lhs);
                auto r = mk_with_array(OP_SELECT, indices, rhs);
                equalities.push_back(b.mk_basic(OP_EQ, {l, r}));
            }
            result = equalities.size() == 1 ? equalities[0] : b.mk_basic(OP_AND, equalities);
            return {BR_REWRITE_FULL, symbol::null};
        }
    }
    return {BR_FAILED, symbol::null};
}

}
