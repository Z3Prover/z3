/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arena_builder.h"
#include "ast/array_decl_plugin.h"
#include "ast/datatype_decl_plugin.h"
#include "ast/finite_set_decl_plugin.h"
#include "ast/seq_decl_plugin.h"
#include "util/map.h"
#include "util/obj_hashtable.h"
#include <algorithm>

namespace arena {

uint64_t structural_index::hash(node_id n) { return hash(n, max_depth); }

uint64_t structural_index::hash(node_id n, unsigned depth) {
    n = b.a.find(n);
    uint64_t key = (uint64_t(n.index) << 3) | depth;
    uint64_t h;
    if (m_hashes.find(key, h)) return h;
    if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    h = b.a.get_sort(n)->get_id();
    auto combine = [&](uint64_t v) { h ^= v + UINT64_C(0x9e3779b97f4a7c15) + (h << 6) + (h >> 2); };
    combine(b.a.get_kind(n));
    if (b.a.get_kind(n) == AST_APP) combine(b.a.get_decl(n)->get_id());
    else if (b.a.get_kind(n) == AST_VAR) combine(b.a.get_var_index(n));
    unsigned num_args = b.a.num_args(n);
    combine(num_args);
    if (depth > 0)
        for (unsigned i = 0; i < num_args && i < max_fanout; ++i) combine(hash(b.a.arg(n, i), depth - 1));
    m_hashes.insert(key, h);
    return h;
}

bool identity_index::contains(node_id n) const {
    n = b.a.find(n);
    if (wide()) return m_ids_ptr->contains(n.index);
    // Like the legacy pointer test over hash-consed representatives. Leaves are also
    // compared structurally, which catches unshared duplicates such as two rows for
    // the same variable; deeper unshared duplicates only keep a redundant operand.
    bool leaf = b.a.num_args(n) == 0;
    for (auto prior : m_small)
        if (prior == n || (leaf && b.a.num_args(prior) == 0 && b.equal(prior, n, structural_pairs)))
            return true;
    return false;
}

bool identity_index::insert(node_id n) {
    if (contains(n)) return false;
    n = b.a.find(n);
    if (!wide()) {
        m_small.push_back(n);
        if (wide())
            for (auto prior : m_small) ids().insert(prior.index, true);
        return true;
    }
    ids().insert(n.index, true);
    return true;
}

uint64_t structural_index::full_hash(node_id root) {
    root = b.a.find(root);
    uint64_t h;
    if (m_full.find(root.index, h)) return h;
    sbuffer<node_id, 16> todo;
    todo.push_back(root);
    while (!todo.empty()) {
        auto n = todo.back();
        if (m_full.contains(n.index)) { todo.pop_back(); continue; }
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        unsigned num_args = b.a.num_args(n);
        bool pending = false;
        for (unsigned i = 0; i < num_args; ++i) {
            auto child = b.a.find(b.a.arg(n, i));
            if (!m_full.contains(child.index)) { todo.push_back(child); pending = true; }
        }
        if (pending) continue;
        todo.pop_back();
        h = b.a.get_sort(n)->get_id();
        auto combine = [&](uint64_t v) { h ^= v + UINT64_C(0x9e3779b97f4a7c15) + (h << 6) + (h >> 2); };
        combine(b.a.get_kind(n));
        if (b.a.get_kind(n) == AST_APP) combine(b.a.get_decl(n)->get_id());
        else if (b.a.get_kind(n) == AST_VAR) combine(b.a.get_var_index(n));
        combine(num_args);
        for (unsigned i = 0; i < num_args; ++i) combine(m_full.find(b.a.find(b.a.arg(n, i)).index));
        m_full.insert(n.index, h);
    }
    return m_full.find(root.index);
}

bool structural_index::may_equal(node_id x, node_id y) {
    x = b.a.find(x);
    y = b.a.find(y);
    return x == y || full_hash(x) == full_hash(y);
}

bool structural_index::contains(node_id n) {
    auto it = m_buckets.find(hash(n));
    if (it == m_buckets.end()) return false;
    for (auto prior : it->second)
        if (may_equal(prior, n) && b.equal(prior, n)) return true;
    return false;
}

bool structural_index::insert(node_id n) {
    auto& bucket = m_buckets[hash(n)];
    for (auto prior : bucket)
        if (may_equal(prior, n) && b.equal(prior, n)) return false;
    bucket.push_back(n);
    return true;
}

vector<node_id> rewrite_builder::copy_args(node_id n) const {
    vector<node_id> result;
    for (auto child : args_view(n)) result.push_back(child);
    return result;
}

bool rewrite_builder::numeral(node_id n, rational& value) const {
    auto* d = a.app_decl(n);
    if (!d || !is_decl_of(d, arith.get_family_id(), OP_NUM))
        return false;
    value = d->get_parameter(0).get_rational();
    return true;
}

bool rewrite_builder::bv_numeral(node_id n, rational& value) const {
    auto* d = a.app_decl(n);
    if (!d || d->get_family_id() != bv.get_family_id())
        return false;
    switch (d->get_decl_kind()) {
    case OP_BIT0: value = rational(0); return true;
    case OP_BIT1: value = rational(1); return true;
    // Numeral declarations are normalized modulo 2^width when they are created.
    case OP_BV_NUM: value = d->get_parameter(0).get_rational(); return true;
    default: return false;
    }
}

bool rewrite_builder::distinct(node_id x, node_id y) const {
    struct pair { node_id x, y; };
    sbuffer<pair, 8> todo;
    todo.push_back({x, y});
    // Injective descents are rare; allocate their memo only when one occurs.
    scoped_ptr<u64_map<bool>> seen;
    while (!todo.empty()) {
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto [x, y] = todo.back(); todo.pop_back();
        x = a.find(x);
        y = a.find(y);
        if (x == y || a.get_sort(x) != a.get_sort(y) ||
            a.get_kind(x) != AST_APP || a.get_kind(y) != AST_APP)
            continue;
        // Settled nodes are their expressions: the manager decides value disequality.
        if (a.is_settled(x) && a.is_settled(y) && m.are_distinct(a.get_expr(x), a.get_expr(y)))
            return true;
        rational vx, vy;
        if ((numeral(x, vx) && numeral(y, vy)) || (bv_numeral(x, vx) && bv_numeral(y, vy))) {
            if (vx != vy) return true;
            continue;
        }
        auto* dx = a.get_decl(x);
        auto* dy = a.get_decl(y);
        if (!a.num_args(x) && !a.num_args(y)) {
            // A constant node is its expression (no argument views); uninterpreted constants
            // are never unique values.
            if (dx == dy || dx->get_family_id() == null_family_id || dy->get_family_id() == null_family_id)
                continue;
            if (m.are_distinct(a.get_expr(x), a.get_expr(y))) return true;
            continue;
        }
        auto family = dx->get_family_id();
        if (family == null_family_id || family != dy->get_family_id()) continue;
        auto kx = dx->get_decl_kind(), ky = dy->get_decl_kind();
        bool injective = false;
        if (family == m_datatype_family && kx == OP_DT_CONSTRUCTOR && ky == OP_DT_CONSTRUCTOR) {
            if (dx != dy) return true;
            injective = true;
        }
        else if (family == m_seq_family) {
            if ((kx == OP_SEQ_EMPTY && ky == OP_SEQ_UNIT) || (kx == OP_SEQ_UNIT && ky == OP_SEQ_EMPTY))
                return true;
            injective = kx == OP_SEQ_UNIT && ky == OP_SEQ_UNIT;
        }
        else if (family == m_finite_set_family) {
            if ((kx == OP_FINITE_SET_EMPTY && ky == OP_FINITE_SET_SINGLETON) ||
                (kx == OP_FINITE_SET_SINGLETON && ky == OP_FINITE_SET_EMPTY))
                return true;
            injective = kx == OP_FINITE_SET_SINGLETON && ky == OP_FINITE_SET_SINGLETON;
        }
        else if (family == m_array_family)
            injective = kx == OP_CONST_ARRAY && ky == OP_CONST_ARRAY;
        else if (family == arith.get_family_id())
            injective = kx == OP_COMPLEX && ky == OP_COMPLEX;
        if (injective && a.num_args(x) == a.num_args(y)) {
            if (x.index > y.index) std::swap(x, y);
            uint64_t key = (uint64_t(x.index) << 32) | y.index;
            if (!seen) seen = alloc(u64_map<bool>);
            if (seen->contains(key)) continue;
            seen->insert(key, true);
            for (unsigned i = 0; i < a.num_args(x); ++i)
                todo.push_back({a.arg(x, i), a.arg(y, i)});
        }
    }
    return false;
}

namespace {
    // Exact pair memo without allocation for short comparisons: the first pairs are
    // kept inline and scanned linearly; long comparisons spill into a hash map.
    class pair_memo {
        static constexpr unsigned inline_limit = 64;
        sbuffer<uint64_t, inline_limit> m_small;
        scoped_ptr<u64_map<bool>> m_large;
    public:
        // Returns false if the pair was already seen.
        bool insert(node_id x, node_id y) {
            uint64_t key = (uint64_t(x.index) << 32) | y.index;
            if (!m_large) {
                for (auto k : m_small)
                    if (k == key) return false;
                if (m_small.size() < inline_limit) {
                    m_small.push_back(key);
                    return true;
                }
                m_large = alloc(u64_map<bool>);
                for (auto k : m_small) m_large->insert(k, true);
            }
            if (m_large->contains(key)) return false;
            m_large->insert(key, true);
            return true;
        }
    };
}

namespace {
    // The shallow key of a representative: kind, declaration/variable/binder identity,
    // arity and depth. Each comparison step reads it once.
    struct row_shape { ast_kind kind; unsigned key, num_args, depth; };
    row_shape shape_of(rewrite_arena const& a, node_id n) {
        auto kind = a.get_kind(n);
        unsigned key = kind == AST_APP ? a.get_decl(n)->get_id() :
                       kind == AST_VAR ? a.get_var_index(n) : a.get_quantifier_template(n)->get_id();
        return {kind, key, a.num_args(n), a.depth(n)};
    }
}

lbool rewrite_builder::try_equal(node_id x, node_id y, unsigned max_pairs) const {
    struct pair { node_id x, y; };
    auto shallow = [&](node_id x, node_id y) {
        if (a.get_sort(x) != a.get_sort(y) || a.get_kind(x) != a.get_kind(y) || a.num_args(x) != a.num_args(y))
            return false;
        switch (a.get_kind(x)) {
        case AST_VAR: return a.get_var_index(x) == a.get_var_index(y);
        case AST_QUANTIFIER: return a.same_binder(x, y);
        default: return a.get_decl(x) == a.get_decl(y);
        }
    };
    // Decide the common cases without allocating the traversal state.
    x = a.find(x);
    y = a.find(y);
    if (x == y) return l_true;
    if (!shallow(x, y)) return l_false;
    // Hash-consed normal forms over unmoved classes are equal only if identical.
    if (a.is_settled(x) && a.is_settled(y)) return l_false;
    unsigned n = a.num_args(x);
    bool children_equal = true;
    for (unsigned i = 0; i < n && children_equal; ++i)
        children_equal = a.find(a.arg(x, i)) == a.find(a.arg(y, i));
    if (children_equal) return l_true;
    sbuffer<pair, 16> todo;
    todo.push_back({x, y});
    pair_memo seen;
    while (!todo.empty()) {
        auto p = todo.back();
        todo.pop_back();
        p.x = a.find(p.x);
        p.y = a.find(p.y);
        if (p.x == p.y || !seen.insert(p.x, p.y))
            continue;
        a.count(&rewrite_arena::statistics::equality_pairs);
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (!shallow(p.x, p.y))
            return l_false;
        if (max_pairs-- == 0)
            return l_undef;
        for (unsigned i = 0; i < a.num_args(p.x); ++i)
            todo.push_back({a.arg(p.x, i), a.arg(p.y, i)});
    }
    return l_true;
}

int rewrite_builder::compare(node_id x, node_id y) const {
    auto shallow_shapes = [&](node_id x, row_shape const& sx, node_id y, row_shape const& sy) {
        if (sx.kind != sy.kind)
            return sx.kind < sy.kind ? -1 : 1;
        if (sx.kind == AST_QUANTIFIER && !a.same_binder(x, y))
            return x.index < y.index ? -1 : 1;
        if (sx.key != sy.key)
            return sx.key < sy.key ? -1 : 1;
        if (sx.num_args != sy.num_args)
            return sx.num_args < sy.num_args ? -1 : 1;
        // Like ast_lt, order by depth before descending. An expression's depth is fixed,
        // so the order stays a strict weak ordering after replacement.
        if (sx.depth != sy.depth)
            return sx.depth < sy.depth ? -1 : 1;
        return 0;
    };
    auto shallow = [&](node_id x, node_id y) {
        return shallow_shapes(x, shape_of(a, x), y, shape_of(a, y));
    };
    // Like ast_lt, compare lexicographically: descend into the first child pair that
    // differs by identity, and continue with the next differing pair only when that
    // subtree is structurally equal (unshared duplicates). The walk uses an inline frame
    // stack, and pair memoization bounds the work on DAGs with many unshared duplicates.
    struct frame { node_id x, y; unsigned next, count; };
    x = a.find(x);
    y = a.find(y);
    if (x == y)
        return 0;
    auto sx = shape_of(a, x), sy = shape_of(a, y);
    if (int r = shallow_shapes(x, sx, y, sy))
        return r;
    // Distinct representatives are nearly always structurally different, so first
    // descend through the first differing child pairs without traversal state, as
    // ast_lt does. Only a structurally equal pair on that path (an unshared duplicate)
    // requires the full lexicographic walk.
    unsigned descended = 0;
    for (node_id dx = x, dy = y;;) {
        unsigned first = 0, count = sx.num_args;
        node_id cx, cy;
        for (; first < count; ++first) {
            cx = a.find(a.arg(dx, first));
            cy = a.find(a.arg(dy, first));
            if (cx != cy) break;
        }
        if (first == count) {
            if (dx == x)
                return 0;
            break;
        }
        ++descended;
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto scx = shape_of(a, cx), scy = shape_of(a, cy);
        if (int r = shallow_shapes(cx, scx, cy, scy)) {
            for (unsigned i = 0; i < descended; ++i)
                a.count(&rewrite_arena::statistics::comparison_descents);
            return r;
        }
        dx = cx;
        dy = cy;
        sx = scx;
        sy = scy;
    }
    a.count(&rewrite_arena::statistics::comparison_walks);
    sbuffer<frame, 16> todo;
    todo.push_back({x, y, 0, a.num_args(x)});
    pair_memo seen;
    while (!todo.empty()) {
        auto& f = todo.back();
        if (f.next == f.count) {
            todo.pop_back();
            continue;
        }
        unsigned i = f.next++;
        auto cx = a.find(a.arg(f.x, i));
        auto cy = a.find(a.arg(f.y, i));
        if (cx == cy || !seen.insert(cx, cy))
            continue;
        a.count(&rewrite_arena::statistics::comparison_pairs);
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (int r = shallow(cx, cy))
            return r;
        if (unsigned n = a.num_args(cx))
            todo.push_back({cx, cy, 0, n});
    }
    return 0;
}

void rewrite_builder::sort_nodes(unsigned size, node_id* nodes) const {
    if (size <= 2) {
        if (size == 2 && compare(nodes[1], nodes[0]) < 0)
            std::swap(nodes[0], nodes[1]);
        return;
    }
    // compare is lexicographic over the preorder of shallow keys (kind, declaration or
    // variable index, arity, depth): it descends only into children that differ by
    // identity, and identical children have identical preorders. So a preorder prefix,
    // read once per operand, decides most comparisons without walking the terms again;
    // compare decides when a prefix runs out or reaches a binder.
    static constexpr unsigned prefix_nodes = 8;
    struct entry { uint64_t head, tail; };
    struct key { node_id rep; unsigned begin, size; bool complete; };
    sbuffer<key, 16> keys;
    sbuffer<entry, 64> entries;
    sbuffer<node_id, 16> stack;
    for (unsigned k = 0; k < size; ++k) {
        key current{a.find(nodes[k]), entries.size(), 0, true};
        stack.reset();
        stack.push_back(current.rep);
        while (!stack.empty()) {
            auto n = stack.back();
            auto shape = shape_of(a, n);
            if (current.size == prefix_nodes || shape.kind == AST_QUANTIFIER) {
                current.complete = false;
                break;
            }
            stack.pop_back();
            entries.push_back({(uint64_t(shape.kind) << 32) | shape.key, (uint64_t(shape.num_args) << 32) | shape.depth});
            ++current.size;
            for (unsigned i = shape.num_args; i-- > 0;)
                stack.push_back(a.find(a.arg(n, i)));
        }
        keys.push_back(current);
    }
    auto cmp = [&](key const& x, key const& y) {
        if (x.rep == y.rep)
            return 0;
        unsigned n = std::min(x.size, y.size);
        for (unsigned i = 0; i < n; ++i) {
            auto const& ex = entries[x.begin + i];
            auto const& ey = entries[y.begin + i];
            if (ex.head != ey.head)
                return ex.head < ey.head ? -1 : 1;
            if (ex.tail != ey.tail)
                return ex.tail < ey.tail ? -1 : 1;
        }
        // Equal complete preorders are structurally equal terms (unshared duplicates).
        if (x.complete && y.complete)
            return 0;
        return compare(x.rep, y.rep);
    };
    auto lt = [&](unsigned i, unsigned j) { return cmp(keys[i], keys[j]) < 0; };
    sbuffer<unsigned, 16> order;
    for (unsigned i = 0; i < size; ++i)
        order.push_back(i);
    if (std::is_sorted(order.begin(), order.end(), lt))
        return;
    std::sort(order.begin(), order.end(), lt);
    sbuffer<node_id, 16> sorted;
    for (unsigned i : order)
        sorted.push_back(nodes[i]);
    std::copy(sorted.begin(), sorted.end(), nodes);
}

node_id rewrite_builder::mk_app(func_decl* decl, argument_view args) {
    sbuffer<node_id, 3> children;
    if (!args.contiguous())
        for (auto arg : args) children.push_back(arg);
    auto* data = args.contiguous() ? args.data() : children.data();
    return mk_shared_app(decl, args.size(), data);
}

node_id rewrite_builder::mk(family_id family, decl_kind kind, argument_view args,
                            unsigned num_params, parameter const* params, sort* range) {
    if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    if (family == arith.get_family_id() && (kind == OP_DIV || kind == OP_IDIV) && args.size() > 2) {
        auto mark = a.mark();
        try {
            auto result = args[0];
            for (unsigned i = 1; i < args.size(); ++i)
                result = mk(family, kind, {result, args[i]}, num_params, params, range);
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
    func_decl_ref decl(m);
    if (num_params == 0 && !range)
        decl = mk_decl(family, kind, domain.size(), domain.data());
    else
        decl = m.mk_func_decl(family, kind, num_params, params, domain.size(), domain.data(), range);
    auto* data = args.contiguous() ? args.data() : children.data();
    return mk_shared_app(decl, args.size(), data);
}

node_id rewrite_builder::mk_like(node_id original, family_id family, decl_kind kind, argument_view args) {
    if (original.valid()) {
        auto o = a.find(original);
        auto* d = a.app_decl(o);
        if (d && d->get_family_id() == family && d->get_decl_kind() == kind && d->get_num_parameters() == 0 &&
            a.num_args(o) == args.size()) {
            bool same = true;
            for (unsigned i = 0; i < args.size() && same; ++i)
                same = a.find(a.arg(o, i)) == a.find(args[i]);
            if (same) return o;
        }
    }
    return mk(family, kind, args);
}

// Declaration plugins return the same declaration for the same parameter-free signature,
// so it is looked up once per family, kind and domain, which covers wide n-ary
// applications with a uniform domain.
func_decl* rewrite_builder::mk_decl(family_id family, decl_kind kind, unsigned arity, sort* const* domain) {
    using cache = decl_cache;
    unsigned stored = std::min(arity, cache::max_sorts);
    bool cacheable = true;
    for (unsigned i = cache::max_sorts; i < arity && cacheable; ++i)
        cacheable = domain[i] == domain[0];
    if (!cacheable)
        return m.mk_func_decl(family, kind, 0, nullptr, arity, domain, nullptr);
    if (!m_decls) m_decls = alloc(decl_cache, m);
    uint64_t h = (uint64_t(unsigned(family)) * 0x9e3779b1u) ^ (uint64_t(kind) << 20) ^ arity;
    for (unsigned i = 0; i < stored; ++i)
        h = h * 1099511628211ull ^ domain[i]->get_id();
    auto& e = m_decls->entries[(h ^ (h >> 29)) % cache::capacity];
    if (e.decl && e.family == family && e.kind == kind && e.arity == arity) {
        bool same = true;
        for (unsigned i = 0; i < stored && same; ++i) same = e.sorts[i] == domain[i];
        if (same) return e.decl;
    }
    auto* decl = m.mk_func_decl(family, kind, 0, nullptr, arity, domain, nullptr);
    if (!decl) return decl;
    if (!m_decls->pinned.contains(decl)) {
        m_decls->pinned.insert(decl);
        m_decls->pins.push_back(decl);
    }
    for (unsigned i = 0; i < stored; ++i)
        if (!m_decls->pinned_sorts.contains(domain[i])) {
            m_decls->pinned_sorts.insert(domain[i]);
            m_decls->sort_pins.push_back(domain[i]);
        }
    e.decl = decl;
    e.family = family;
    e.kind = kind;
    e.arity = arity;
    for (unsigned i = 0; i < cache::max_sorts; ++i) e.sorts[i] = i < stored ? domain[i] : nullptr;
    return decl;
}

node_id rewrite_builder::number(rational const& value, sort* s) {
    bool is_int = arith.is_int(s);
    // Small numerals recur in every sum and comparison (coefficients -1, 0, 1); their
    // parameterized declarations are looked up once rather than hashed per use (a2t7).
    using cache = decl_cache;
    if (value.is_int() && value.is_small() && value.get_int64() >= -cache::small_numeral && value.get_int64() <= cache::small_numeral &&
        (is_int || arith.is_real(s))) {
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (!m_decls) m_decls = alloc(decl_cache, m);
        auto& slot = m_decls->numerals[value.get_int64() + cache::small_numeral][is_int];
        if (!slot) {
            parameter params[] = {parameter(value), parameter(is_int ? 1 : 0)};
            func_decl_ref decl(m.mk_func_decl(arith.get_family_id(), OP_NUM, 2, params, 0, static_cast<sort* const*>(nullptr), s), m);
            m_decls->pins.push_back(decl);
            slot = decl;
        }
        if (slot->get_range() == s) return mk_shared_app(slot, 0, nullptr);
    }
    parameter params[] = {parameter(value), parameter(is_int ? 1 : 0)};
    return mk(arith.get_family_id(), OP_NUM, {}, 2, params, s);
}

node_id rewrite_builder::bv_number(rational const& value, unsigned width) {
    rational v = bv.norm(value, width);
    // Like small Int numerals, recurring bit-vector numerals (bits, masks, offsets) reuse
    // their declaration instead of hashing a parameterized one per use.
    if (v.is_unsigned()) {
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (!m_decls) m_decls = alloc(decl_cache, m);
        uint64_t key = (static_cast<uint64_t>(width) << 32) | v.get_unsigned();
        func_decl* decl = nullptr;
        if (!m_decls->bv_numerals.find(key, decl)) {
            parameter params[] = {parameter(v), parameter(static_cast<int>(width))};
            func_decl_ref d(m.mk_func_decl(bv.get_family_id(), OP_BV_NUM, 2, params, 0, static_cast<sort* const*>(nullptr)), m);
            m_decls->pins.push_back(d);
            decl = d;
            m_decls->bv_numerals.insert(key, decl);
        }
        return mk_shared_app(decl, 0, nullptr);
    }
    parameter params[] = {parameter(v), parameter(static_cast<int>(width))};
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
