/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    rewrite_arena_proof.cpp

Abstract:

    Extract only the equality explanations reachable from a requested node.

--*/
#include "ast/arena/rewrite_arena_proof.h"
#include "util/map.h"
#include <stdexcept>

namespace arena {

struct rewrite_arena_proof_extractor::graph {
    struct equality {
        enum class kind { reflexivity, rewrite, congruence, transitivity };
        kind tag;
        expr* before;
        expr* after;
        symbol rule;
        unsigned begin;
        unsigned count;
    };
    svector<equality> equalities;
    unsigned_vector dependencies;
    unsigned root = 0;
};

scoped_ptr<rewrite_arena_proof_extractor::graph> rewrite_arena_proof_extractor::build(rewrite_arena::node_id id) const {
    if (!m_arena.contains(id))
        throw std::invalid_argument("arena explanation requires a live node");
    using kind = rewrite_arena::proof_record::kind;
    using equality_kind = graph::equality::kind;
    struct goal { unsigned from; unsigned to; };
    auto key = [](goal g) { return (uint64_t(g.from) << 32) | g.to; };
    goal root{m_arena.proof_origin(id), m_arena.proof_version(m_arena.find(id))};
    vector<goal> todo;
    todo.push_back(root);
    u64_map<unsigned> memo;
    scoped_ptr<graph> result(alloc(graph));
    while (!todo.empty()) {
        auto current = todo.back();
        if (memo.contains(key(current))) {
            todo.pop_back();
            continue;
        }
        auto from = m_arena.get_proof_record(current.from);
        auto to = m_arena.get_proof_record(current.to);
        equality_kind tag = equality_kind::reflexivity;
        symbol rule;
        vector<goal> children;
        if (from.after != to.after) {
            if (from.node != to.node) {
                auto last = m_arena.proof_version(from.node);
                auto link = m_arena.get_proof_record(last);
                if (link.tag != kind::replacement)
                    throw std::invalid_argument("disconnected arena equality explanation");
                tag = equality_kind::transitivity;
                children.push_back({current.from, last});
                children.push_back({link.target_version, current.to});
            }
            else if (to.previous != current.from) {
                if (to.previous == rewrite_arena::proof_record::no_premise)
                    throw std::invalid_argument("invalid arena version ancestry");
                tag = equality_kind::transitivity;
                children.push_back({current.from, to.previous});
                children.push_back({to.previous, current.to});
            }
            else if (to.tag == kind::replacement) {
                tag = equality_kind::rewrite;
                rule = to.rule;
            }
            else if (to.tag == kind::congruence) {
                tag = equality_kind::congruence;
                for (unsigned i = 0; i < to.child_count; ++i) {
                    unsigned a = m_arena.proof_child(current.from, i);
                    unsigned b = m_arena.proof_child(current.to, i);
                    if ((i == 0 && is_quantifier(to.after)) ||
                        m_arena.get_proof_record(a).after != m_arena.get_proof_record(b).after)
                        children.push_back({a, b});
                }
            }
            else
                throw std::invalid_argument("arena explanation has no equality reason");
        }
        bool ready = true;
        for (auto child : children) {
            if (!memo.contains(key(child))) {
                todo.push_back(child);
                ready = false;
            }
        }
        if (!ready)
            continue;
        unsigned begin = result->dependencies.size();
        for (auto child : children)
            result->dependencies.push_back(memo.find(key(child)));
        unsigned index = result->equalities.size();
        result->equalities.push_back({tag, from.after, to.after, rule, begin, children.size()});
        memo.insert(key(current), index);
        todo.pop_back();
    }
    result->root = memo.find(key(root));
    return result;
}

proof_ref rewrite_arena_proof_extractor::extract(rewrite_arena::node_id id) const {
    ast_manager& m = m_arena.manager();
    if (!m.proofs_enabled())
        throw std::invalid_argument("arena proof extraction requires a proof-enabled manager");
    auto explanation = build(id);
    proof_ref_vector proofs(m);
    for (auto const& equality : explanation->equalities) {
        proof_ref result(m);
        proof_ref_vector premises(m);
        for (unsigned i = 0; i < equality.count; ++i)
            premises.push_back(proofs.get(explanation->dependencies[equality.begin + i]));
        switch (equality.tag) {
        case graph::equality::kind::reflexivity:
            result = m.mk_reflexivity(equality.before);
            break;
        case graph::equality::kind::rewrite:
            result = m.mk_rewrite(equality.before, equality.after, equality.rule);
            break;
        case graph::equality::kind::transitivity:
            result = m.mk_transitivity(premises.get(0), premises.get(1));
            break;
        case graph::equality::kind::congruence:
            if (is_app(equality.before))
                result = m.mk_congruence(to_app(equality.before), to_app(equality.after), premises.size(), premises.data());
            else {
                proof_ref bound(m.mk_bind_proof(to_quantifier(equality.before), premises.get(0)), m);
                result = m.mk_quant_intro(to_quantifier(equality.before), to_quantifier(equality.after), bound);
            }
            break;
        }
        proofs.push_back(result);
    }
    return proof_ref(proofs.get(explanation->root), m);
}

svector<symbol> rewrite_arena_proof_extractor::justifications(rewrite_arena::node_id id) const {
    auto explanation = build(id);
    svector<symbol> result;
    for (auto const& equality : explanation->equalities) {
        if (!equality.rule.is_null() && !result.contains(equality.rule))
            result.push_back(equality.rule);
    }
    return result;
}

}
