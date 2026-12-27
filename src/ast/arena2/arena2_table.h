/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_table.h

Abstract:

    Column store of hash-consed expressions with use lists.

    m_exprs[e->get_id()] == e for every inserted expression e; the expression's own
    arguments are its downward links. m_parents holds, per expression, the head of its
    use list: one cell per argument occurrence of an inserted parent. Insertions are
    bottom-up and are undone in reverse order, so the newest parent's cells are always
    the heads of their children's lists and rollback never unlinks from the middle of a
    list.

    Quantifier arguments are the body, then patterns, then no-patterns.

--*/
#pragma once

#include "ast/ast.h"
#include "util/vector.h"
#include <stdexcept>

namespace arena2 {

struct node_id {
    static constexpr unsigned null_index = UINT32_MAX;
    unsigned index = null_index;
    bool operator==(node_id const&) const = default;
    bool valid() const { return index != null_index; }
};
static_assert(sizeof(node_id) == sizeof(unsigned));

inline unsigned num_children(expr* e) {
    switch (e->get_kind()) {
    case AST_APP: return to_app(e)->get_num_args();
    case AST_QUANTIFIER: {
        auto* q = to_quantifier(e);
        return 1 + q->get_num_patterns() + q->get_num_no_patterns();
    }
    default: return 0;
    }
}

inline expr* child(expr* e, unsigned i) {
    if (is_app(e)) return to_app(e)->get_arg(i);
    auto* q = to_quantifier(e);
    if (i == 0) return q->get_expr();
    --i;
    if (i < q->get_num_patterns()) return q->get_pattern(i);
    return q->get_no_pattern(i - q->get_num_patterns());
}

class arena2_table {
public:
    static constexpr unsigned null_cell = UINT32_MAX;

    struct use {
        unsigned parent;              // expr id of the parent
        unsigned arg;                 // argument position in the parent
        unsigned next;                // next older cell for the same child
    };

    class use_iterator {
        arena2_table const* m_table;
        unsigned m_cell;
    public:
        use_iterator(arena2_table const* t, unsigned c): m_table(t), m_cell(c) {}
        use const& operator*() const { return m_table->m_uses[m_cell]; }
        use_iterator& operator++() { m_cell = m_table->m_uses[m_cell].next; return *this; }
        bool operator!=(use_iterator const& other) const { return m_cell != other.m_cell; }
        unsigned cell() const { return m_cell; }
    };

    struct use_range {
        use_iterator b, e;
        use_iterator begin() const { return b; }
        use_iterator end() const { return e; }
    };

private:
    ast_manager& m;
    expr_ref_vector m_exprs;
    svector<unsigned> m_parents;      // per expression id: newest use cell, or null_cell
    svector<use> m_uses;
    unsigned_vector m_inserted;

    void ensure(unsigned id) {
        if (id >= m_exprs.size()) {
            m_exprs.resize(id + 1);
            m_parents.resize(id + 1, null_cell);
        }
    }

public:
    explicit arena2_table(ast_manager& m): m(m), m_exprs(m) {}
    arena2_table(arena2_table const&) = delete;
    arena2_table& operator=(arena2_table const&) = delete;

    ast_manager& get_manager() const { return m; }

    bool contains(node_id n) const { return n.index < m_exprs.size() && m_exprs.get(n.index) != nullptr; }
    bool contains(expr* e) const { return e && contains(node_id{e->get_id()}); }
    expr* get(node_id n) const {
        if (!contains(n)) throw std::invalid_argument("invalid arena2 node");
        return m_exprs.get(n.index);
    }
    expr* get_unchecked(unsigned index) const { return m_exprs.get(index); }
    static node_id id_of(expr* e) { return {e->get_id()}; }

    // Number of inserted expressions; insertion order is rollback order.
    unsigned size() const { return m_inserted.size(); }
    node_id inserted(unsigned i) const { return {m_inserted[i]}; }
    // Size of the ID-indexed columns, for memory accounting.
    unsigned capacity() const { return m_exprs.size(); }
    unsigned num_cells() const { return m_uses.size(); }

    void reserve(unsigned max_id) {
        m_exprs.reserve(max_id + 1);
        m_parents.reserve(max_id + 1);
    }

    // Inserts e, whose children must already be inserted. Returns false if e was present.
    bool insert(expr* e) {
        unsigned id = e->get_id();
        ensure(id);
        if (m_exprs.get(id)) return false;
        unsigned n = num_children(e);
        for (unsigned i = 0; i < n; ++i)
            if (!contains(child(e, i)))
                throw std::invalid_argument("arena2 insertion requires inserted children");
        m_exprs.set(id, e);
        m_inserted.push_back(id);
        for (unsigned i = 0; i < n; ++i) {
            unsigned c = child(e, i)->get_id();
            m_uses.push_back({id, i, m_parents[c]});
            m_parents[c] = m_uses.size() - 1;
        }
        return true;
    }

    // Removes the newest insertions until size() == new_size.
    void shrink(unsigned new_size) {
        SASSERT(new_size <= m_inserted.size());
        while (m_inserted.size() > new_size) {
            unsigned id = m_inserted.back();
            expr* e = m_exprs.get(id);
            for (unsigned i = num_children(e); i-- > 0; ) {
                auto const& u = m_uses.back();
                SASSERT(u.parent == id && u.arg == i);
                auto& head = m_parents[child(e, i)->get_id()];
                SASSERT(head == m_uses.size() - 1);
                head = u.next;
                m_uses.pop_back();
            }
            SASSERT(m_parents[id] == null_cell);
            m_inserted.pop_back();
            m_exprs.set(id, nullptr);
        }
    }

    unsigned first_use(node_id n) const { return n.index < m_parents.size() ? m_parents[n.index] : null_cell; }
    // Walks the use list: linear in the number of uses.
    unsigned num_uses(node_id n) const {
        unsigned k = 0;
        for (unsigned c = first_use(n); c != null_cell; c = m_uses[c].next) ++k;
        return k;
    }
    use const& cell(unsigned c) const { return m_uses[c]; }

    // Argument occurrences, newest parent first; any insertion or rollback invalidates.
    use_range parents(node_id n) const {
        return {use_iterator(this, first_use(n)), use_iterator(this, null_cell)};
    }

    // Recomputes every use list from the inserted expressions.
    bool check_structure() const {
        svector<unsigned> counts(m_exprs.size(), 0u);
        unsigned cells = 0;
        for (unsigned i = 0; i < m_inserted.size(); ++i) {
            unsigned id = m_inserted[i];
            expr* e = m_exprs.get(id);
            if (!e || e->get_id() != id) return false;
            for (unsigned j = 0; j < num_children(e); ++j) {
                expr* c = child(e, j);
                if (!contains(c)) return false;
                ++counts[c->get_id()];
                ++cells;
            }
        }
        if (cells != m_uses.size()) return false;
        unsigned live = 0;
        for (unsigned id = 0; id < m_exprs.size(); ++id) {
            if (!m_exprs.get(id)) {
                if (m_parents[id] != null_cell) return false;
                continue;
            }
            ++live;
            unsigned n = 0;
            for (auto const& u : parents({id})) {
                if (!contains(node_id{u.parent}) || ++n > cells) return false;
                expr* p = m_exprs.get(u.parent);
                if (u.arg >= num_children(p) || child(p, u.arg)->get_id() != id) return false;
            }
            if (n != counts[id]) return false;
        }
        return live == m_inserted.size();
    }
};

}
