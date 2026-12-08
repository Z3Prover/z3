/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arena_der_rewriter.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "util/map.h"
#include <functional>
#include <limits>
#include <stdexcept>

namespace arena {

namespace {

struct der {
    rewrite_builder& b;
    rewrite_arena& a;
    rewrite_arena_bridge bridge;
    using mapper = std::function<node_id(node_id, unsigned)>;

    explicit der(rewrite_builder& b): b(b), a(b.a), bridge(a) {}

    void tick() { if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG); }

    unsigned add_depth(unsigned depth, unsigned amount) {
        if (depth > std::numeric_limits<unsigned>::max() - amount)
            throw std::overflow_error("arena DER binder depth overflow");
        return depth + amount;
    }

    vector<node_id> children(node_id n) {
        auto args = b.args(n);
        if (a.get_kind(n) == AST_QUANTIFIER) {
            auto* q = a.get_quantifier_template(n);
            for (unsigned i = 0; i < q->get_num_patterns(); ++i)
                args.push_back(bridge.import_expr(q->get_pattern(i)));
            for (unsigned i = 0; i < q->get_num_no_patterns(); ++i)
                args.push_back(bridge.import_expr(q->get_no_pattern(i)));
        }
        return args;
    }

    node_id rebuild(node_id n, vector<node_id> const& old, vector<node_id> const& args) {
        if (old == args) return n;
        if (a.get_kind(n) != AST_QUANTIFIER) return a.mk_app(a.get_decl(n), args);
        auto* q = a.get_quantifier_template(n);
        quantifier_ref metadata(q, b.m);
        bool annotations_changed = false;
        for (unsigned i = 1; i < args.size(); ++i) annotations_changed |= args[i] != old[i];
        if (annotations_changed) {
            expr_ref_vector pats(b.m), no_pats(b.m);
            for (unsigned i = 0; i < q->get_num_patterns(); ++i)
                pats.push_back(bridge.export_expr(args[1 + i]));
            for (unsigned i = 0; i < q->get_num_no_patterns(); ++i)
                no_pats.push_back(bridge.export_expr(args[1 + q->get_num_patterns() + i]));
            metadata = b.m.update_quantifier(q, pats.size(), pats.data(), no_pats.size(), no_pats.data(), q->get_expr());
        }
        return a.mk_quantifier(metadata, args[0]);
    }

    vector<node_id> transform(vector<node_id> const& roots, mapper const& map, bool rewrite = false) {
        struct frame {
            node_id n;
            unsigned depth, next = 0;
            vector<node_id> args, result;
        };
        auto key = [](node_id n, unsigned depth) { return (uint64_t(n.index) << 32) | depth; };
        u64_map<node_id> memo;
        vector<node_id> results;
        vector<frame> todo;
        for (auto root : roots) {
            root = a.find(root);
            todo.push_back({root, 0, 0, children(root), {}});
            while (!todo.empty()) {
                tick();
                auto& f = todo.back();
                auto k = key(f.n, f.depth);
                if (memo.contains(k)) { todo.pop_back(); continue; }
                if (a.get_kind(f.n) == AST_VAR) {
                    memo.insert(k, map(f.n, f.depth));
                    todo.pop_back();
                    continue;
                }
                if (f.next < f.args.size()) {
                    unsigned depth = f.depth;
                    if (a.get_kind(f.n) == AST_QUANTIFIER)
                        depth = add_depth(depth, a.get_quantifier_template(f.n)->get_num_decls());
                    auto child = a.find(f.args[f.next]);
                    node_id result;
                    if (memo.find(key(child, depth), result)) {
                        f.result.push_back(result);
                        ++f.next;
                    }
                    else todo.push_back({child, depth, 0, children(child), {}});
                    continue;
                }
                auto result = rebuild(f.n, f.args, f.result);
                if (rewrite && a.get_kind(result) == AST_QUANTIFIER) result = eliminate(result);
                memo.insert(k, result);
                todo.pop_back();
            }
            results.push_back(memo.find(key(root, 0)));
        }
        return results;
    }

    template<typename F> void free_vars(vector<node_id> const& roots, F&& visit) {
        struct entry { node_id n; unsigned depth; };
        vector<entry> todo;
        u64_map<bool> seen;
        for (auto root : roots) todo.push_back({root, 0});
        while (!todo.empty()) {
            tick();
            auto [n, depth] = todo.back(); todo.pop_back();
            n = a.find(n);
            uint64_t key = (uint64_t(n.index) << 32) | depth;
            if (seen.contains(key)) continue;
            seen.insert(key, true);
            if (a.get_kind(n) == AST_VAR) {
                unsigned index = a.get_var_index(n);
                if (index >= depth) visit(index - depth);
                continue;
            }
            if (a.get_kind(n) == AST_QUANTIFIER)
                depth = add_depth(depth, a.get_quantifier_template(n)->get_num_decls());
            for (auto child : children(n)) todo.push_back({child, depth});
        }
    }

    vector<node_id> substitute(vector<node_id> const& roots, vector<node_id> const& substitution) {
        u64_map<node_id> shifted;
        return transform(roots, [&](node_id n, unsigned depth) {
            unsigned index = a.get_var_index(n);
            if (index < depth || index - depth >= substitution.size()) return n;
            unsigned slot = index - depth;
            auto replacement = substitution[slot];
            if (replacement == node_id{}) return n;
            if (!depth) return replacement;
            uint64_t key = (uint64_t(slot) << 32) | depth;
            node_id result;
            if (shifted.find(key, result)) return result;
            result = transform({replacement}, [&](node_id v, unsigned cutoff) {
                unsigned idx = a.get_var_index(v);
                return idx < cutoff ? v : a.mk_var(add_depth(idx, depth), a.get_sort(v));
            })[0];
            shifted.insert(key, result);
            return result;
        });
    }

    bool bound(node_id n, unsigned num_decls) {
        return a.get_kind(n) == AST_VAR && a.get_var_index(n) < num_decls;
    }

    bool definition(node_id literal, unsigned num_decls, bool existential, unsigned& index, node_id& value) {
        bool negative = false;
        while (b.is_basic(literal, OP_NOT)) { negative = !negative; literal = a.arg(literal, 0); }
        if (bound(literal, num_decls) && b.is_bool(literal)) {
            index = a.get_var_index(literal);
            value = b.boolean(existential != negative);
            return true;
        }
        if (!b.is_basic(literal, OP_EQ)) return false;
        auto lhs = a.arg(literal, 0), rhs = a.arg(literal, 1);
        bool equality = existential != negative;
        if (b.is_bool(lhs)) {
            auto variable = [&](node_id n) { return bound(n, num_decls) || (b.is_basic(n, OP_NOT) && bound(a.arg(n, 0), num_decls)); };
            if (!variable(lhs)) std::swap(lhs, rhs);
            if (!variable(lhs)) return false;
            bool negated_var = b.is_basic(lhs, OP_NOT);
            if (negated_var) lhs = a.arg(lhs, 0);
            index = a.get_var_index(lhs);
            value = equality != negated_var ? rhs : b.negate(rhs);
            return true;
        }
        if (!equality) return false;
        if (!bound(lhs, num_decls)) std::swap(lhs, rhs);
        if (!bound(lhs, num_decls)) return false;
        index = a.get_var_index(lhs);
        value = rhs;
        return true;
    }

    node_id junction(bool existential, vector<node_id> const& args) {
        vector<node_id> result;
        for (auto arg : args) {
            if ((existential && b.is_false(arg)) || (!existential && b.is_true(arg))) return arg;
            if ((existential && b.is_true(arg)) || (!existential && b.is_false(arg))) continue;
            result.push_back(arg);
        }
        if (result.empty()) return b.boolean(existential);
        if (result.size() == 1) return result[0];
        return b.mk_basic(existential ? OP_AND : OP_OR, result);
    }

    node_id eliminate_one(node_id n) {
        auto* q = a.get_quantifier_template(n);
        if (is_lambda(q)) return n;
        bool existential = is_exists(q);
        unsigned count = q->get_num_decls();
        vector<node_id> definitions(count), literals, todo{a.arg(n, 0)};
        unsigned_vector positions;
        u_map<bool> flattened;
        while (!todo.empty()) {
            tick();
            auto literal = todo.back(); todo.pop_back();
            if (b.is_basic(literal, existential ? OP_AND : OP_OR)) {
                if (flattened.contains(literal.index)) continue;
                flattened.insert(literal.index, true);
                for (unsigned i = a.num_args(literal); i-- > 0;) todo.push_back(a.arg(literal, i));
            }
            else literals.push_back(literal);
        }
        for (auto literal : literals) {
            tick();
            unsigned index;
            node_id value;
            if (definition(literal, count, existential, index, value) && definitions[index] == node_id{}) {
                definitions[index] = value;
                positions.push_back(index);
            }
            else positions.push_back(UINT_MAX);
        }
        vector<unsigned_vector> dependencies(count);
        for (unsigned i = 0; i < count; ++i)
            if (definitions[i] != node_id{})
                free_vars({definitions[i]}, [&](unsigned j) { if (j < count && definitions[j] != node_id{}) dependencies[i].push_back(j); });
        struct frame { unsigned index, next = 0; };
        vector<frame> stack;
        unsigned_vector state, order;
        state.resize(count, 0);
        for (unsigned i = 0; i < count; ++i) {
            if (definitions[i] == node_id{} || state[i]) continue;
            state[i] = 1;
            stack.push_back({i});
            while (!stack.empty()) {
                tick();
                auto& f = stack.back();
                if (f.next < dependencies[f.index].size()) {
                    unsigned j = dependencies[f.index][f.next++];
                    if (definitions[j] == node_id{} || state[j] == 2) continue;
                    if (state[j] == 1) { definitions[j] = {}; continue; }
                    state[j] = 1;
                    stack.push_back({j});
                }
                else {
                    if (definitions[f.index] != node_id{}) order.push_back(f.index);
                    state[f.index] = 2;
                    stack.pop_back();
                }
            }
        }
        if (order.empty()) return n;
        vector<node_id> substitution(count);
        for (unsigned i : order) substitution[i] = substitute({definitions[i]}, substitution)[0];
        vector<node_id> kept;
        for (unsigned i = 0; i < literals.size(); ++i)
            if (positions[i] == UINT_MAX || definitions[positions[i]] == node_id{}) kept.push_back(literals[i]);
        auto roots = children(n);
        roots[0] = junction(existential, kept);
        roots = substitute(roots, substitution);
        unsigned_vector used;
        used.resize(count, 0);
        bool ground = true;
        free_vars({roots[0]}, [&](unsigned index) { ground = false; if (index < count) used[index] = 1; });
        if (!ground)
            for (unsigned i = 1; i < roots.size(); ++i)
                free_vars({roots[i]}, [&](unsigned index) { if (index < count) used[index] = 1; });
        unsigned_vector renaming(count, UINT_MAX);
        unsigned remaining = 0;
        for (unsigned i = 0; i < count; ++i) if (used[i]) renaming[i] = remaining++;
        roots = transform(ground ? vector<node_id>{roots[0]} : roots, [&](node_id v, unsigned depth) {
            unsigned index = a.get_var_index(v);
            if (index < depth) return v;
            unsigned relative = index - depth;
            unsigned renamed = relative < count ? renaming[relative] : relative - (count - remaining);
            if (renamed == UINT_MAX) throw std::logic_error("arena DER removed a used variable");
            unsigned target = add_depth(depth, renamed);
            return index == target ? v : a.mk_var(target, a.get_sort(v));
        });
        if (!remaining) return roots[0];
        ptr_vector<sort> sorts;
        svector<symbol> names;
        for (unsigned i = 0; i < count; ++i)
            if (used[count - i - 1]) { sorts.push_back(q->get_decl_sort(i)); names.push_back(q->get_decl_name(i)); }
        expr_ref_vector pats(b.m), no_pats(b.m);
        for (unsigned i = 0; i < q->get_num_patterns(); ++i) pats.push_back(bridge.export_expr(roots[1 + i]));
        for (unsigned i = 0; i < q->get_num_no_patterns(); ++i)
            no_pats.push_back(bridge.export_expr(roots[1 + q->get_num_patterns() + i]));
        // Only binder metadata is global: the transformed body remains in the arena.
        quantifier_ref metadata(b.m.mk_quantifier(q->get_kind(), sorts.size(), sorts.data(), names.data(), b.m.mk_true(),
            q->get_weight(), q->get_qid(), q->get_skid(), pats.size(), pats.data(), no_pats.size(), no_pats.data()), b.m);
        return a.mk_quantifier(metadata, roots[0]);
    }

    node_id eliminate(node_id n) {
        while (a.get_kind(n) == AST_QUANTIFIER) {
            tick();
            auto next = eliminate_one(n);
            if (next == n) break;
            n = next;
        }
        return n;
    }

    node_id rewrite(node_id n) {
        for (;;) {
            auto next = transform({n}, [](node_id v, unsigned) { return v; }, true)[0];
            if (next == n) return n;
            n = next;
        }
    }
};

}

br_status arena_der_rewriter::reduce(node_id n, node_id& result) {
    n = b.a.find(n);
    result = n;
    if (b.a.get_kind(n) != AST_QUANTIFIER) return BR_FAILED;
    auto mark = b.a.mark();
    try {
        result = der(b).eliminate(n);
        if (result == n) { b.a.rollback(mark); return BR_FAILED; }
        return BR_REWRITE_FULL;
    }
    catch (...) { b.a.rollback(mark); result = n; throw; }
}

void arena_der_rewriter::operator()(node_id root, node_id& result) {
    root = b.a.find(root);
    auto mark = b.a.mark();
    result = root;
    try {
        result = der(b).rewrite(root);
        if (result != root) b.a.replace(root, result, symbol("arena.der"));
        else b.a.rollback(mark);
    }
    catch (...) { b.a.rollback(mark); result = root; throw; }
}

}
