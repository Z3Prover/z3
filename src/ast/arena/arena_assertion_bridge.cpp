/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/arena_assertion_bridge.h"
#include "ast/rewriter/rewriter_types.h"
#include <stdexcept>

namespace arena {

unsigned assertion_bridge::append(unsigned slot, version* value) {
    scoped_ptr<version> v(value);
    unsigned previous = slot == size() ? none : m_current[slot];
    m_undo.push_back({slot, previous});
    unsigned id = m_log.size();
    m_log.push_back(v.get());
    v.detach();
    if (previous == none) m_current.push_back(id);
    else {
        m_log[previous]->active = false;
        m_current[slot] = id;
    }
    return id;
}

void assertion_bridge::push() {
    m_scopes.push_back(m_undo.size());
    a.push();
}

void assertion_bridge::pop(unsigned n) {
    if (n > m_scopes.size()) throw std::invalid_argument("arena assertion scope underflow");
    if (!n) return;
    auto limit = m_scopes[m_scopes.size() - n];
    undo(limit);
    m_scopes.shrink(m_scopes.size() - n);
    a.pop(n);
}

void assertion_bridge::undo(unsigned limit) {
    while (m_undo.size() > limit) {
        auto u = m_undo.back(); m_undo.pop_back();
        unsigned discarded = m_current[u.slot];
        if (u.previous == none) m_current.pop_back();
        else {
            m_current[u.slot] = u.previous;
            m_log[u.previous]->active = true;
        }
        // Keep the ID tombstone, not the rolled-back version or its AST payloads.
        m_log.set(discarded, nullptr);
    }
}

unsigned assertion_bridge::assert_expr(expr* e, proof* p, expr_dependency* d) {
    if (!e || !m.is_bool(e)) throw std::invalid_argument("arena assertion must be Boolean");
    if (p && m.get_fact(p) != e) throw std::invalid_argument("arena assertion proof has a different fact");
    auto node = m_bridge.import_original(e);
    scoped_ptr<version> v(alloc(version, node, a.proof_origin(node), a.add_root(node)));
    v->seed = alloc(dependent_expr, m, e, p, d);
    if (p || d) ++m_justified_seeds;
    return append(size(), v.detach());
}

unsigned assertion_bridge::current(unsigned i) const {
    if (i >= size()) throw std::out_of_range("arena assertion index");
    return m_current[i];
}

unsigned assertion_bridge::assert_node(rewrite_arena::node_id node, proof* p, expr_dependency* d) {
    node = a.find(node);
    unsigned recipe = a.proof_version(node);
    expr_ref e(a.get_proof_record(recipe).after, m);
    if (!m.is_bool(e) || (p && m.get_fact(p) != e))
        throw std::invalid_argument("invalid arena assertion node or proof");
    scoped_ptr<version> v(alloc(version, node, recipe, a.add_root(node)));
    v->seed = alloc(dependent_expr, m, e, p, d);
    if (p || d) ++m_justified_seeds;
    return append(size(), v.detach());
}

assertion_bridge::version const& assertion_bridge::at(unsigned id) const {
    if (id >= m_log.size() || !m_log[id])
        throw std::out_of_range("invalid arena assertion version");
    return *m_log[id];
}

void assertion_bridge::refresh() {
    for (unsigned i = 0; i < size(); ++i) refresh(i);
}

void assertion_bridge::refresh(unsigned i) {
    auto const& old = at(current(i));
    if (old.retained) return;
    auto node = a.find(old.node);
    unsigned recipe = a.proof_version(node);
    if (recipe == old.recipe) return;
    auto* v = alloc(version, node, recipe, old.root);
    v->previous = current(i);
    append(i, v);
}

unsigned assertion_bridge::retain(unsigned i) {
    unsigned previous = current(i);
    auto const& old = at(previous);
    if (old.retained) return previous;
    auto* v = alloc(version, old.node, old.recipe, old.root);
    v->previous = previous;
    v->retained = true;
    unsigned result = append(i, v);
    a.remove_root(old.root);
    return result;
}

bool assertion_bridge::flatten() {
    bool created = false;
    auto is_basic = [&](rewrite_arena::node_id n, decl_kind k) {
        return a.get_kind(n) == AST_APP && a.get_decl(n)->get_family_id() == m.get_basic_family_id() &&
               a.get_decl(n)->get_decl_kind() == k;
    };
    for (unsigned i = 0; i < size(); ++i) {
        unsigned source = current(i);
        auto const& old = at(source);
        if (old.retained) continue;
        auto junction = old.node;
        // (not (or a1 .. an)) holds iff each (not ai) holds; (not (=> a b)) reaches the
        // arena as one root and normalizes to this shape, which hid a and (not b) from solving.
        bool negated = is_basic(junction, OP_NOT) && a.num_args(junction) == 1 && is_basic(a.arg(junction, 0), OP_OR);
        if (negated) junction = a.arg(junction, 0);
        else if (!is_basic(junction, OP_AND)) continue;
        if (!a.num_args(junction)) continue;
        unsigned old_root = old.root;
        for (unsigned j = 0; j < a.num_args(junction); ++j) {
            auto node = a.arg(junction, j);
            if (negated) {
                if (is_basic(node, OP_NOT) && a.num_args(node) == 1) node = a.arg(node, 0);
                else {
                    node = a.mk_app(m.mk_not_decl(), {node});
                    created = true;
                }
            }
            auto* v = alloc(version, node, a.proof_version(node), a.add_root(node));
            v->previous = source;
            v->projection = j;
            v->negated = negated;
            append(j ? size() : i, v);
        }
        a.remove_root(old_root);
        --i;
    }
    return created;
}

unsigned_vector assertion_bridge::premises(unsigned id) const {
    auto const& v = at(id);
    if (v.seed) return {};
    if (v.projection != none) {
        unsigned_vector result;
        result.push_back(v.previous);
        return result;
    }
    ++m_premise_queries;
    auto result = rewrite_arena_proof_extractor(a).assertions(at(v.previous).recipe, v.recipe);
    result.push_back(v.previous);
    return result;
}

dependent_expr const& assertion_bridge::read_version(unsigned id) {
    at(id);
    unsigned_vector todo;
    todo.push_back(id);
    while (!todo.empty()) {
        unsigned current = todo.back();
        auto& v = *m_log[current];
        if (v.cached) { todo.pop_back(); continue; }
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        unsigned_vector deps;
        if (m_justified_seeds || m.proofs_enabled()) deps = premises(current);
        else if (!v.seed) deps.push_back(v.previous);
        bool ready = true;
        for (auto dep : deps) {
            if (dep >= current) throw std::logic_error("cyclic arena assertion justification");
            if (!m_log[dep]->cached) { todo.push_back(dep); ready = false; }
        }
        if (!ready) continue;
        if (v.seed) {
            proof_ref p(v.seed->pr(), m);
            if (!p && m.proofs_enabled()) p = m.mk_asserted(v.seed->fml());
            v.cached = alloc(dependent_expr, m, v.seed->fml(), p, v.seed->dep());
        }
        else {
            auto const& previous = *m_log[v.previous]->cached;
            expr_dependency_ref dependency(previous.dep(), m);
            for (auto dep : deps) dependency = m.mk_join(dependency, m_log[dep]->cached->dep());
            proof_ref p(m);
            expr_ref term(a.get_proof_record(v.recipe).after, m);
            if (previous.pr()) {
                if (v.projection != none && v.negated) {
                    p = m.mk_not_or_elim(previous.pr(), v.projection);
                    // (not (not x)) projects to x.
                    if (m.get_fact(p) != term) p = m.mk_modus_ponens(p, m.mk_rewrite(m.get_fact(p), term));
                }
                else if (v.projection != none) p = m.mk_and_elim(previous.pr(), v.projection);
                else {
                    proof_ref equality = rewrite_arena_proof_extractor(a).extract(at(v.previous).recipe, v.recipe, this);
                    p = m.mk_modus_ponens(previous.pr(), equality);
                }
            }
            v.cached = alloc(dependent_expr, m, term, p, dependency);
        }
        todo.pop_back();
    }
    return *m_log[id]->cached;
}

proof_ref assertion_bridge::assertion_proof(unsigned id, expr* before, expr* after) {
    auto const& assertion = read_version(id);
    proof_ref p(assertion.pr(), m);
    if (!p) throw std::invalid_argument("missing arena assertion proof");
    expr* fact = m.get_fact(p);
    expr *x = nullptr, *y = nullptr;
    if (fact == before && m.is_true(after))
        return proof_ref(m.mk_iff_true(p), m);
    if (fact == after && m.is_true(before)) {
        p = m.mk_iff_true(p);
        return proof_ref(m.mk_symmetry(p), m);
    }
    if (!m.is_eq(fact, x, y)) {
        if (m.is_not(fact)) p = m.mk_iff_false(p);
        else p = m.mk_iff_true(p);
        fact = m.get_fact(p);
    }
    if (!m.is_eq(fact, x, y)) throw std::logic_error("invalid arena assertion equality");
    if (x == after && y == before) p = m.mk_symmetry(p);
    else if (x != before || y != after) throw std::logic_error("arena assertion equality endpoints differ");
    return p;
}

bool assertion_bridge::rewrite_justification(unsigned from, unsigned to, proof_ref& pr, expr_dependency_ref& dep) {
    pr.reset();
    dep.reset();
    if (!m_justified_seeds && !m.proofs_enabled()) return true;
    rewrite_arena_proof_extractor extractor(a);
    for (unsigned id : extractor.assertions(from, to)) {
        auto const& assertion = read_version(id);
        // A retained assertion refreshed to false no longer has the endpoints of its step.
        if (m.is_false(assertion.fml())) return false;
        expr_dependency_ref d(assertion.dep(), m);
        dep = m.mk_join(dep, d);
    }
    if (m.proofs_enabled()) pr = extractor.extract(from, to, this);
    return true;
}

}
