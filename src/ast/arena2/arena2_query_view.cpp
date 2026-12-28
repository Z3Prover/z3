/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena2/arena2_query_view.h"
#include <algorithm>
#include <unordered_map>
#include <vector>

namespace arena2 {

uint64_t query_cost::weight(rewrite_builder const& b, func_decl* decl, unsigned arity, bool arithmetic_only) {
    auto kind = decl->get_decl_kind();
    if (decl->get_family_id() == b.bv.get_family_id() && b.bv.is_bv_sort(decl->get_range())) {
        uint64_t width = b.bv.get_bv_size(decl->get_range());
        if (kind == OP_BMUL) return mul(mul(width, width), arity ? arity - 1 : 0);
        if (kind == OP_BADD || (!arithmetic_only &&
            (kind == OP_BSUB || kind == OP_BAND || kind == OP_BOR || kind == OP_BXOR)))
            return mul(width, arity ? arity - 1 : 0);
        if (!arithmetic_only && (kind == OP_BNEG || kind == OP_BNOT)) return width;
    }
    if (!arithmetic_only && decl->get_family_id() == b.m.get_basic_family_id() &&
        kind == OP_EQ && arity == 2 && b.bv.is_bv_sort(decl->get_domain(0)))
        return b.bv.get_bv_size(decl->get_domain(0));
    return 0;
}

query_view::query_view(rewrite_builder& b, unsigned max_nodes, ast_ref_vector& pins, unsigned_vector const& frozen,
                       arith_weights const& weights) {
    using signature = std::pair<unsigned, std::vector<unsigned>>;
    struct signature_hash {
        size_t operator()(signature const& s) const {
            uint64_t h = s.first;
            for (unsigned c : s.second) h = (h ^ c) * UINT64_C(1099511628211);
            return static_cast<size_t>(h ^ (h >> 32));
        }
    };
    // Canonical ids follow insertion order, so the container's iteration order is irrelevant.
    std::unordered_map<signature, unsigned, signature_hash> canonical;
    node_index_map<unsigned> ids, root_counts;
    auto& a = b.a;
    uint64_t visits = 0;
    auto visit = [&] {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (++visits > uint64_t(max_nodes) * 4) throw budget{};
    };
    unsigned nodes = 0;
    // Frozen versions are priced without the arithmetic tier: they are the same in every view.
    auto intern = [&](func_decl* decl, std::vector<unsigned> const& children, uint64_t arith = 0) {
        if (++nodes > max_nodes) throw budget{};
        signature key{decl->get_id(), children};
        auto [it, fresh] = canonical.emplace(key, static_cast<unsigned>(canonical.size()));
        pins.push_back(decl);
        if (fresh) {
            shape.push_back(key.first);
            shape.push_back(static_cast<unsigned>(children.size()));
            for (unsigned child : children) shape.push_back(child);
            ++cost.nodes;
            cost.edges = query_cost::add(cost.edges, children.size());
            cost.gates = query_cost::add(cost.gates, query_cost::weight(b, decl, static_cast<unsigned>(children.size())));
            cost.arith = query_cost::add(cost.arith, arith);
        }
        return it->second;
    };
    node_index_map<unsigned> versions;
    struct version_frame { unsigned version, next = 0; };
    vector<version_frame> version_todo;
    for (unsigned root : frozen) {
        version_todo.push_back({root});
        while (!version_todo.empty()) {
            visit();
            auto& f = version_todo.back();
            if (versions.contains(f.version)) { version_todo.pop_back(); continue; }
            auto metadata = a.proof_metadata(f.version);
            if (metadata.tag == rewrite_arena::proof_record::kind::replacement) {
                unsigned target;
                if (versions.find(metadata.target_version, target)) {
                    versions.insert(f.version, target); version_todo.pop_back();
                }
                else version_todo.push_back({metadata.target_version});
                continue;
            }
            if (f.next < metadata.child_count) {
                auto child = a.proof_child(f.version, f.next++);
                if (!versions.contains(child)) version_todo.push_back({child});
                continue;
            }
            auto* decl = a.proof_decl(f.version);
            if (!decl) throw budget{};
            std::vector<unsigned> children;
            for (unsigned i = 0; i < metadata.child_count; ++i) children.push_back(versions.find(a.proof_child(f.version, i)));
            versions.insert(f.version, intern(decl, children));
            version_todo.pop_back();
        }
    }
    for (unsigned slot = 0; slot < a.num_root_slots(); ++slot) {
        visit();
        auto n = a.root(slot);
        if (n == node_id{}) continue;
        unsigned count = 0;
        root_counts.find(n.index, count);
        root_counts.insert(n.index, count + 1);
    }
    struct frame { node_id node; unsigned slot, next = 0; node_id parent; unsigned argument = 0; };
    vector<frame> todo;
    for (unsigned slot = 0; slot < a.num_root_slots(); ++slot) {
        auto root = a.root(slot);
        if (root == node_id{} || ids.contains(root.index)) continue;
        todo.push_back({root, slot});
        while (!todo.empty()) {
            visit();
            auto& f = todo.back();
            if (ids.contains(f.node.index)) { todo.pop_back(); continue; }
            if (a.get_kind(f.node) != AST_APP) throw budget{};
            if (f.next < a.num_args(f.node)) {
                unsigned index = f.next++;
                auto child = a.arg(f.node, index);
                if (ids.contains(child.index)) continue;
                todo.push_back({child, f.slot, 0, f.node, index});
                continue;
            }
            auto* decl = a.get_decl(f.node);
            std::vector<unsigned> children;
            for (unsigned i = 0; i < a.num_args(f.node); ++i) children.push_back(ids.find(a.arg(f.node, i).index));
            unsigned id = intern(decl, children, query_cost::arith_weight(b, f.node, weights));
            ids.insert(f.node.index, id);
            unsigned roots = 0;
            root_counts.find(f.node.index, roots);
            positions.insert(f.node.index, sites.size());
            sites.push_back({f.node, f.slot, a.query_uses(f.node), roots, id, f.parent, f.argument});
            todo.pop_back();
        }
    }
    shape.push_back(UINT_MAX);
    for (unsigned root : frozen) shape.push_back(versions.find(root));
    shape.push_back(UINT_MAX);
    for (unsigned slot = 0; slot < a.num_root_slots(); ++slot) {
        auto root = a.root(slot);
        shape.push_back(root == node_id{} ? UINT_MAX : ids.find(root.index));
    }
    shape.push_back(UINT_MAX);
    for (auto const& s : sites) {
        shape.push_back(s.canonical); shape.push_back(s.uses); shape.push_back(s.roots);
    }
}

query_view::delta query_view::compare(query_view const& after) const {
    delta result{cost, after.cost};
    node_set before_nodes;
    for (auto const& s : sites) before_nodes.insert(s.node);
    for (auto const& s : after.sites)
        if (before_nodes.contains(s.node)) ++result.surviving;
        else ++result.created;
    result.freed = sites.size() - result.surviving;
    return result;
}

unsigned_vector query_view::path(site const& source) const {
    unsigned_vector result;
    auto* current = &source;
    while (current->parent != node_id{}) {
        result.push_back(current->argument);
        current = &sites[positions.find(current->parent.index)];
    }
    std::reverse(result.begin(), result.end());
    return result;
}

}
