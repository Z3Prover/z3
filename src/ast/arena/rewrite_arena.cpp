/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    rewrite_arena.cpp

Abstract:

    Undoable, kind-tagged paged storage for transient rewrite terms.

--*/
#include "ast/arena/rewrite_arena.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/arena/rewrite_arena_proof.h"
#include "ast/bv_decl_plugin.h"
#include "ast/rewriter/rewriter_types.h"
#include "util/uint_set.h"
#include "util/buffer.h"
#include "util/map.h"
#include "util/scoped_ptr_vector.h"
#include <algorithm>
#include <array>
#include <limits>
#include <utility>
#include <stdexcept>
#include <type_traits>
#include <unordered_map>

namespace arena {

bool rewrite_arena::same_binder(quantifier* x, quantifier* y) {
    if (x == y)
        return true;
    if (x->get_kind() != y->get_kind() || x->get_weight() != y->get_weight() ||
        x->get_qid() != y->get_qid() || x->get_skid() != y->get_skid() ||
        x->get_num_decls() != y->get_num_decls() || x->get_num_patterns() != y->get_num_patterns() ||
        x->get_num_no_patterns() != y->get_num_no_patterns())
        return false;
    for (unsigned i = 0; i < x->get_num_decls(); ++i)
        if (x->get_decl_sort(i) != y->get_decl_sort(i) || x->get_decl_name(i) != y->get_decl_name(i))
            return false;
    for (unsigned i = 0; i < x->get_num_patterns(); ++i)
        if (x->get_pattern(i) != y->get_pattern(i))
            return false;
    for (unsigned i = 0; i < x->get_num_no_patterns(); ++i)
        if (x->get_no_pattern(i) != y->get_no_pattern(i))
            return false;
    return true;
}

struct rewrite_arena::imp {
    static constexpr unsigned page_shift = 8;
    static constexpr unsigned page_size = 1u << page_shift;
    static constexpr unsigned row_mask = (1u << node_id::kind_shift) - 1;
    static constexpr unsigned kind_count = static_cast<unsigned>(node_kind::invalid);
    using visited_set = std::array<uint_set, kind_count>;

    struct use_id {
        unsigned node_index = node_id::null_index;
        unsigned argument_index = 0;
        bool operator==(use_id const&) const = default;
        bool valid() const { return node_index != node_id::null_index; }
    };

    struct argument {
        // Construction identity is independent of the mutable rewrite target.
        node_id original;
        node_id target;
        use_id prev, next;
        bool linked = false;
    };

    struct node_state {
        node_id root;
        use_id first_use;
        unsigned proof_index = proof_record::no_premise;
        unsigned query_count = 0;
        unsigned query_index = ~0u;
        bool dirty = false;
        uint64_t hash = 0;
    };

    template<unsigned N> struct application_row {
        node_state state;
        func_decl* decl = nullptr;
        std::array<argument, N> args;
    };

    struct nullary_row {
        node_state state;
        func_decl* decl = nullptr;
    };

    struct variable_row {
        node_state state;
        sort* s = nullptr;
        unsigned index = 0;
    };

    struct quantifier_row {
        node_state state;
        quantifier* q = nullptr;
        scoped_ptr<vector<argument>> args;
        unsigned_vector declarations;
        unsigned patterns = 0;
        bool derived = false;
    };

    struct variadic_row {
        node_state state;
        func_decl* decl = nullptr;
        scoped_ptr<vector<argument>> args;
    };

    template<typename Row> class paged_table {
        struct page { std::array<Row, page_size> rows; };
        scoped_ptr_vector<page> m_pages;
        unsigned m_size = 0;
    public:
        unsigned size() const { return m_size; }
        Row& operator[](unsigned i) { return m_pages[i >> page_shift]->rows[i & (page_size - 1)]; }
        Row const& operator[](unsigned i) const { return m_pages[i >> page_shift]->rows[i & (page_size - 1)]; }
        Row& append() {
            if ((m_size & (page_size - 1)) == 0) {
                scoped_ptr<page> p(alloc(page));
                m_pages.push_back(p.get());
                p.detach();
            }
            return (*this)[m_size++];
        }
        void shrink(unsigned size) {
            while (m_size > size)
                (*this)[--m_size] = Row();
            m_pages.resize((m_size + page_size - 1) >> page_shift);
        }
    };

    struct node_undo { unsigned index; node_id root; use_id first_use; unsigned proof_index; bool dirty; uint64_t hash; };
    struct argument_undo { use_id id; argument old; };
    struct allocation_undo { node_kind kind; unsigned size; unsigned pins; };
    struct proof_undo { unsigned size; unsigned pins; unsigned children; };
    struct root_undo { unsigned size; unsigned index; node_id old; };
    struct query_undo { unsigned node_index; unsigned count; unsigned index; unsigned size; };
    struct admission_undo { unsigned size; };
    struct update_record {
        enum class tag_t { node, argument, allocation, proof, root, query, admission };
        uint64_t serial;
        tag_t tag;
        union {
            node_undo node_value;
            argument_undo argument_value;
            allocation_undo allocation_value;
            proof_undo proof_value;
            root_undo root_value;
            query_undo query_value;
            admission_undo admission_value;
        };
        update_record(uint64_t serial, node_undo const& u):
            serial(serial), tag(tag_t::node), node_value(u) {}
        update_record(uint64_t serial, argument_undo const& u):
            serial(serial), tag(tag_t::argument), argument_value(u) {}
        update_record(uint64_t serial, allocation_undo const& u):
            serial(serial), tag(tag_t::allocation), allocation_value(u) {}
        update_record(uint64_t serial, proof_undo const& u):
            serial(serial), tag(tag_t::proof), proof_value(u) {}
        update_record(uint64_t serial, root_undo const& u):
            serial(serial), tag(tag_t::root), root_value(u) {}
        update_record(uint64_t serial, query_undo const& u):
            serial(serial), tag(tag_t::query), query_value(u) {}
        update_record(uint64_t serial, admission_undo const& u):
            serial(serial), tag(tag_t::admission), admission_value(u) {}
    };
    static_assert(std::is_trivially_copyable_v<update_record>);

    struct scope {
        unsigned limit;
        uint64_t id;
    };

    ast_ref_vector pins;
    expr_ref_vector proof_terms;
    svector<proof_record> proof_journal;
    unsigned_vector proof_children;
    paged_table<variable_row> variables;
    paged_table<quantifier_row> quantifiers;
    paged_table<nullary_row> nullary;
    paged_table<application_row<1>> unary;
    paged_table<application_row<2>> binary;
    paged_table<application_row<3>> ternary;
    paged_table<variadic_row> variadic;
    svector<update_record> journal;
    svector<scope> scopes;
    ptr_vector<rewrite_arena_bridge> bridges;
    uint64_t next_token = 1;
    statistics* stats = nullptr;
    vector<node_id> roots;
    vector<node_id> reachable;
    struct admission_event {
        enum class kind { definition, replacement, root, remove } tag;
        node_id node, target;
        unsigned slot = 0;
        unsigned assertion = proof_record::no_premise;
    };
    bool admission_enabled = false;
    vector<admission_event> admission;
    std::unordered_map<unsigned, uint64_t> admission_births;
    uint64_t next_birth = 1;
    void admit(admission_event const& e) {
        if (!admission_enabled) return;
        save(admission_undo{admission.size()});
        admission.push_back(e);
    }

    void count(uint64_t statistics::* field) const { if (stats) ++(stats->*field); }

    void adjust_query(node_id id, unsigned amount, bool increase) {
        struct entry { node_id id; unsigned amount; };
        sbuffer<entry, 16> todo;
        todo.push_back({id, amount});
        while (!todo.empty()) {
            if (!pins.get_manager().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto [current, delta] = todo.back();
            todo.pop_back();
            count(&statistics::query_visits);
            auto& n = state(current.index);
            if (increase && n.query_count > std::numeric_limits<unsigned>::max() - delta)
                throw std::overflow_error("rewrite arena query use count exhausted");
            SASSERT(increase || n.query_count >= delta);
            save(query_undo{current.index, n.query_count, n.query_index, reachable.size()});
            unsigned before = n.query_count;
            if (increase) n.query_count += delta;
            else n.query_count -= delta;
            if (before && n.query_count) continue;
            if (increase) {
                unsigned index = reachable.size();
                reachable.push_back(current);
                if (stats) stats->peak_query_nodes = std::max<uint64_t>(stats->peak_query_nodes, reachable.size());
                n.query_index = index;
            }
            else {
                unsigned index = n.query_index;
                auto last = reachable.back();
                if (last != current) {
                    state(last.index).query_index = index;
                    reachable[index] = last;
                }
                reachable.pop_back();
                n.query_index = ~0u;
            }
            // Only a reachability transition changes the contribution of outgoing edges.
            for (unsigned i = 0; i < arity(current.index); ++i)
                todo.push_back({slot({current.index, i}).target, 1});
        }
    }

    struct signature {
        node_kind kind;
        func_decl* decl;
        sort* s;
        quantifier* q;
        unsigned var_index;
        sbuffer<uint32_t, 3> children;
        unsigned size() const { return children.size(); }
        uint32_t child(unsigned i) const { return children[i]; }
    };

    struct signature_probe {
        node_kind kind;
        func_decl* decl;
        sort* s;
        quantifier* q;
        unsigned var_index, count;
        node_id const* args;
        imp const* owner = nullptr;
        node_id node;
        unsigned size() const { return count; }
        uint32_t child(unsigned i) const {
            return owner ? owner->slot({node.index, i}).original.index : args[i].index;
        }
    };

    struct signature_hash {
        using is_transparent = void;
        template<typename Key>
        size_t operator()(Key const& key) const {
            size_t h = static_cast<unsigned>(key.kind);
            auto combine = [&](size_t v) { h ^= v + 0x9e3779b9u + (h << 6) + (h >> 2); };
            combine(std::hash<func_decl*>()(key.decl));
            combine(std::hash<sort*>()(key.s));
            combine(key.var_index);
            // Binder metadata is compared exactly, including on hash collisions.
            if (key.q) combine(key.q->get_kind());
            for (unsigned i = 0; i < key.size(); ++i) combine(key.child(i));
            return h;
        }
    };

    struct signature_equal {
        using is_transparent = void;
        template<typename X, typename Y>
        bool operator()(X const& x, Y const& y) const {
            if (x.kind != y.kind || x.decl != y.decl || x.s != y.s ||
                x.var_index != y.var_index || x.size() != y.size() ||
                (x.q != y.q && (!x.q || !y.q || !rewrite_arena::same_binder(x.q, y.q)))) return false;
            for (unsigned i = 0; i < x.size(); ++i)
                if (x.child(i) != y.child(i)) return false;
            return true;
        }
    };

    mutable std::unordered_map<signature, node_id, signature_hash, signature_equal> signatures;
    mutable std::array<unsigned, kind_count> signature_limits{};
    size_t node_limit = SIZE_MAX;

    explicit imp(ast_manager& m): pins(m), proof_terms(m) {}

    signature_probe make_signature(node_kind k, func_decl* decl, sort* s, quantifier* q,
                             unsigned index, unsigned count, node_id const* args) const {
        for (unsigned i = 0; i < count; ++i) {
            auto child = args[i];
            if (!contains(child))
                throw std::invalid_argument("invalid rewrite arena node");
            sort* expected = q ? q->get_expr()->get_sort() : decl->get_domain(decl->is_associative() ? 0 : i);
            if (sort_of(child.index) != expected)
                throw std::invalid_argument("rewrite arena argument sort mismatch");
        }
        return {k, decl, s, q, index, count, args};
    }

    signature_probe make_signature(node_id id) const {
        auto k = id.kind();
        // Template-only lookup must not alias a binder with arena-local metadata changes.
        bool derived = k == node_kind::quantifier && quantifiers[row(id.index)].derived;
        return {k, k >= node_kind::nullary ? declaration(id.index) : nullptr,
                              k == node_kind::var ? sort_of(id.index) : nullptr,
                              k == node_kind::quantifier ? quantifiers[row(id.index)].q : nullptr,
                              k == node_kind::var ? variables[row(id.index)].index : derived ? row(id.index) + 1 : 0,
                              k == node_kind::quantifier && !derived ? 1 : arity(id.index), nullptr, this, id};
    }

    node_id lookup(signature_probe const& key) const {
        for (unsigned k = 0; k < kind_count; ++k) {
            auto kind = static_cast<node_kind>(k);
            while (signature_limits[k] < size(kind)) {
                node_id id{encode(kind, signature_limits[k])};
                auto probe = make_signature(id);
                if (signatures.find(probe) == signatures.end()) {
                    signature owned{probe.kind, probe.decl, probe.s, probe.q, probe.var_index, {}};
                    for (unsigned i = 0; i < probe.size(); ++i) owned.children.push_back(probe.child(i));
                    signatures.emplace(std::move(owned), id);
                }
                ++signature_limits[k];
                count(&statistics::signature_visits);
            }
        }
        auto it = signatures.find(key);
        return it == signatures.end() ? node_id{} : it->second;
    }

    static node_kind kind(unsigned index) { return static_cast<node_kind>(index >> node_id::kind_shift); }
    static unsigned row(unsigned index) { return index & row_mask; }
    static unsigned encode(node_kind k, unsigned r) { return (static_cast<unsigned>(k) << node_id::kind_shift) | r; }

    unsigned size(node_kind k) const {
        switch (k) {
        case node_kind::var: return variables.size();
        case node_kind::quantifier: return quantifiers.size();
        case node_kind::nullary: return nullary.size();
        case node_kind::unary: return unary.size();
        case node_kind::binary: return binary.size();
        case node_kind::ternary: return ternary.size();
        case node_kind::variadic: return variadic.size();
        default: return 0;
        }
    }

    size_t num_nodes() const {
        size_t count = 0;
        for (unsigned k = 0; k < kind_count; ++k)
            count += size(static_cast<node_kind>(k));
        return count;
    }

    node_state& state(unsigned index) {
        unsigned r = row(index);
        switch (kind(index)) {
        case node_kind::var: return variables[r].state;
        case node_kind::quantifier: return quantifiers[r].state;
        case node_kind::nullary: return nullary[r].state;
        case node_kind::unary: return unary[r].state;
        case node_kind::binary: return binary[r].state;
        case node_kind::ternary: return ternary[r].state;
        case node_kind::variadic: return variadic[r].state;
        default: throw std::invalid_argument("invalid rewrite arena node kind");
        }
    }

    node_state const& state(unsigned index) const { return const_cast<imp*>(this)->state(index); }

    node_state& append(node_kind k) {
        switch (k) {
        case node_kind::var: return variables.append().state;
        case node_kind::quantifier: return quantifiers.append().state;
        case node_kind::nullary: return nullary.append().state;
        case node_kind::unary: return unary.append().state;
        case node_kind::binary: return binary.append().state;
        case node_kind::ternary: return ternary.append().state;
        case node_kind::variadic: return variadic.append().state;
        default: throw std::invalid_argument("invalid rewrite arena node kind");
        }
    }

    void shrink(node_kind k, unsigned size) {
        switch (k) {
        case node_kind::var: variables.shrink(size); break;
        case node_kind::quantifier: quantifiers.shrink(size); break;
        case node_kind::nullary: nullary.shrink(size); break;
        case node_kind::unary: unary.shrink(size); break;
        case node_kind::binary: binary.shrink(size); break;
        case node_kind::ternary: ternary.shrink(size); break;
        case node_kind::variadic: variadic.shrink(size); break;
        default: UNREACHABLE();
        }
    }

    func_decl*& declaration(unsigned index) {
        unsigned r = row(index);
        switch (kind(index)) {
        case node_kind::nullary: return nullary[r].decl;
        case node_kind::unary: return unary[r].decl;
        case node_kind::binary: return binary[r].decl;
        case node_kind::ternary: return ternary[r].decl;
        case node_kind::variadic: return variadic[r].decl;
        default: throw std::invalid_argument("rewrite arena node is not an application");
        }
    }

    func_decl* declaration(unsigned index) const { return const_cast<imp*>(this)->declaration(index); }

    sort* sort_of(unsigned index) const {
        switch (kind(index)) {
        case node_kind::var: return variables[row(index)].s;
        case node_kind::quantifier: return quantifiers[row(index)].q->get_sort();
        default: return declaration(index)->get_range();
        }
    }

    unsigned arity(unsigned index) const {
        switch (kind(index)) {
        case node_kind::var:
        case node_kind::nullary: return 0;
        case node_kind::unary: return 1;
        case node_kind::binary: return 2;
        case node_kind::ternary: return 3;
        case node_kind::quantifier: return quantifiers[row(index)].args->size();
        case node_kind::variadic: return variadic[row(index)].args->size();
        default: throw std::invalid_argument("invalid rewrite arena node kind");
        }
    }

    argument& slot(use_id u) {
        unsigned r = row(u.node_index);
        switch (kind(u.node_index)) {
        case node_kind::unary: return unary[r].args[u.argument_index];
        case node_kind::binary: return binary[r].args[u.argument_index];
        case node_kind::ternary: return ternary[r].args[u.argument_index];
        case node_kind::quantifier: return (*quantifiers[r].args)[u.argument_index];
        case node_kind::variadic: return (*variadic[r].args)[u.argument_index];
        default: throw std::invalid_argument("rewrite arena node has no arguments");
        }
    }

    argument const& slot(use_id u) const { return const_cast<imp*>(this)->slot(u); }
    node_id identity(unsigned index) const { return {index}; }
    node_id owner(use_id u) const { return identity(u.node_index); }

    uint64_t fresh() {
        if (next_token == std::numeric_limits<uint64_t>::max())
            throw std::overflow_error("rewrite arena identity exhausted");
        return next_token++;
    }

    checkpoint mark() const {
        checkpoint c;
        c.m_owner = this;
        c.m_position = journal.size();
        c.m_serial = journal.empty() ? 0 : journal.back().serial;
        c.m_scope = scopes.empty() ? 0 : scopes.back().id;
        return c;
    }

    void validate(checkpoint const& c) const {
        if (c.m_owner != this || c.m_scope != (scopes.empty() ? 0 : scopes.back().id) ||
            c.m_position > journal.size() ||
            c.m_serial != (c.m_position == 0 ? 0 : journal[c.m_position - 1].serial))
            throw std::invalid_argument("invalid rewrite arena checkpoint");
    }

    template<typename T> void save(T const& value) {
        journal.push_back(update_record(fresh(), value));
        if (stats) stats->peak_undo_bytes = std::max<uint64_t>(stats->peak_undo_bytes, journal.size() * sizeof(update_record));
    }
    void save_node(unsigned i) {
        auto const& n = state(i);
        save(node_undo{i, n.root, n.first_use, n.proof_index, n.dirty, n.hash});
    }
    void save_slot(use_id u) { save(argument_undo{u, slot(u)}); }

    void restore(unsigned position) {
        bool changed = journal.size() > position;
        while (journal.size() > position) {
            auto const& record = journal.back();
            switch (record.tag) {
            case update_record::tag_t::admission:
                admission.shrink(record.admission_value.size);
                break;
            case update_record::tag_t::node: {
                auto const& u = record.node_value;
                auto& n = state(u.index);
                n.root = u.root;
                n.first_use = u.first_use;
                n.proof_index = u.proof_index;
                n.dirty = u.dirty;
                n.hash = u.hash;
                break;
            }
            case update_record::tag_t::argument:
                slot(record.argument_value.id) = record.argument_value.old;
                break;
            case update_record::tag_t::allocation: {
                auto const& u = record.allocation_value;
                if (admission_enabled) admission_births.erase(encode(u.kind, u.size));
                auto& limit = signature_limits[static_cast<unsigned>(u.kind)];
                if (limit > u.size) {
                    node_id id{encode(u.kind, u.size)};
                    auto it = signatures.find(make_signature(id));
                    if (it != signatures.end() && it->second == id) signatures.erase(it);
                    limit = u.size;
                }
                shrink(u.kind, u.size);
                pins.shrink(u.pins);
                break;
            }
            case update_record::tag_t::proof:
                proof_journal.shrink(record.proof_value.size);
                proof_terms.shrink(record.proof_value.pins);
                proof_children.shrink(record.proof_value.children);
                break;
            case update_record::tag_t::root: {
                auto const& u = record.root_value;
                if (u.index < u.size) roots[u.index] = u.old;
                roots.shrink(u.size);
                break;
            }
            case update_record::tag_t::query: {
                auto const& u = record.query_value;
                node_id id{u.node_index};
                if (reachable.size() < u.size) {
                    if (u.index < reachable.size()) {
                        auto last = reachable[u.index];
                        state(last.index).query_index = reachable.size();
                        reachable.push_back(last);
                        reachable[u.index] = id;
                    }
                    else reachable.push_back(id);
                }
                else reachable.shrink(u.size);
                state(id.index).query_count = u.count;
                state(id.index).query_index = u.index;
                break;
            }
            }
            journal.pop_back();
        }
        if (changed) {
            for (auto* bridge : bridges)
                bridge->discard_removed();
        }
    }

    template<typename F> void mutate(F&& f) {
        unsigned begin = journal.size();
        try {
            f();
        }
        catch (...) {
            restore(begin);
            throw;
        }
    }

    bool contains(node_id id) const {
        return id.kind() != node_kind::invalid && row(id.index) < size(id.kind());
    }

    node_id find(node_id id) const {
        if (!contains(id))
            throw std::invalid_argument("invalid rewrite arena node");
        while (state(id.index).root != id)
        {
            count(&statistics::representative_hops);
            id = state(id.index).root;
        }
        return id;
    }

    void link(use_id u) {
        node_id target = slot(u).target;
        use_id head = state(target.index).first_use;
        save_slot(u);
        slot(u).prev = {};
        slot(u).next = head;
        slot(u).linked = true;
        if (head.valid()) {
            save_slot(head);
            slot(head).prev = u;
        }
        save_node(target.index);
        state(target.index).first_use = u;
    }

    void unlink(use_id u) {
        argument old = slot(u);
        if (old.prev.valid()) {
            save_slot(old.prev);
            slot(old.prev).next = old.next;
        }
        else {
            save_node(old.target.index);
            state(old.target.index).first_use = old.next;
        }
        if (old.next.valid()) {
            save_slot(old.next);
            slot(old.next).prev = old.prev;
        }
        save_slot(u);
        slot(u).prev = {};
        slot(u).next = {};
        slot(u).linked = false;
    }

    void retarget(use_id u, node_id value) {
        count(&statistics::edge_patches);
        unlink(u);
        save_slot(u);
        slot(u).target = value;
        link(u);
    }

    bool reaches(node_id from, node_id to) const {
        vector<node_id> todo{from};
        visited_set seen;
        while (!todo.empty()) {
            node_id id = find(todo.back());
            todo.pop_back();
            if (id == to)
                return true;
            auto& visited = seen[static_cast<unsigned>(id.kind())];
            if (visited.contains(row(id.index)))
                continue;
            visited.insert(row(id.index));
            for (unsigned i = 0; i < arity(id.index); ++i)
                todo.push_back(slot({id.index, i}).target);
        }
        return false;
    }

    sort* expected_sort(unsigned index, unsigned i) const {
        if (kind(index) == node_kind::quantifier)
            return i == 0 ? quantifiers[row(index)].q->get_expr()->get_sort() :
                sort_of(slot({index, i}).original.index);
        func_decl* decl = declaration(index);
        return decl->get_domain(decl->is_associative() ? 0 : i);
    }

    expr_ref binder_term(node_id id, expr* const* args) {
        auto const& row = quantifiers[imp::row(id.index)];
        auto* q = row.q;
        auto& m = pins.get_manager();
        unsigned no_patterns = row.args->size() - row.patterns - 1;
        if (row.declarations.empty())
            return expr_ref(m.update_quantifier(q, row.patterns, args + 1, no_patterns,
                                               args + 1 + row.patterns, args[0]), m);
        ptr_buffer<sort, 3> sorts;
        sbuffer<symbol, 3> names;
        for (auto index : row.declarations) {
            sorts.push_back(q->get_decl_sort(index));
            names.push_back(q->get_decl_name(index));
        }
        return expr_ref(m.mk_quantifier(q->get_kind(), sorts.size(), sorts.data(), names.data(), args[0],
            q->get_weight(), q->get_qid(), q->get_skid(), row.patterns, args + 1,
            no_patterns, args + 1 + row.patterns), m);
    }

    expr* version_term(unsigned version, bool exporting = false) {
        if (!pins.get_manager().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (exporting) count(&statistics::export_visits);
        if (proof_terms.get(version)) return proof_terms.get(version);
        struct frame { unsigned version; unsigned child = 0; };
        vector<frame> todo;
        todo.push_back({version});
        ptr_buffer<expr, 3> args;
        ast_manager& m = pins.get_manager();
        while (!todo.empty()) {
            if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            unsigned index = todo.back().version;
            if (proof_terms.get(index)) {
                todo.pop_back();
                continue;
            }
            auto const& record = proof_journal[index];
            if (record.tag == proof_record::kind::replacement) {
                if (!proof_terms.get(record.target_version)) {
                    todo.push_back({record.target_version});
                    continue;
                }
                proof_terms.set(index, proof_terms.get(record.target_version));
            }
            else {
                if (todo.back().child < record.child_count) {
                    unsigned child = proof_children[record.child_begin + todo.back().child++];
                    if (!proof_terms.get(child)) todo.push_back({child});
                    continue;
                }
                args.reset();
                for (unsigned i = 0; i < record.child_count; ++i)
                    args.push_back(proof_terms.get(proof_children[record.child_begin + i]));
                node_id id = record.node;
                expr_ref result(m);
                switch (id.kind()) {
                case node_kind::var:
                    result = m.mk_var(variables[row(id.index)].index, sort_of(id.index));
                    break;
                case node_kind::quantifier:
                    result = binder_term(id, args.data());
                    break;
                default:
                    result = m.mk_app(declaration(id.index), args.size(), args.data());
                    break;
                }
                proof_terms.set(index, result);
                count(exporting ? &statistics::export_visits : &statistics::materializations);
            }
            todo.pop_back();
        }
        return proof_terms.get(version);
    }

    uint64_t hash_of(node_id id) const {
        uint64_t h = sort_of(id.index)->get_id();
        auto combine = [&](uint64_t v) { h ^= v + UINT64_C(0x9e3779b97f4a7c15) + (h << 6) + (h >> 2); };
        auto kind = id.kind() == node_kind::var ? AST_VAR :
                    id.kind() == node_kind::quantifier ? AST_QUANTIFIER : AST_APP;
        combine(kind);
        if (kind == AST_APP) combine(declaration(id.index)->get_id());
        else if (kind == AST_VAR) combine(variables[row(id.index)].index);
        combine(arity(id.index));
        for (unsigned i = 0; i < arity(id.index); ++i)
            combine(state(find(slot({id.index, i}).target).index).hash);
        return h;
    }

    unsigned record(proof_record::kind tag, node_id node, node_id target,
                    symbol const& rule = symbol::null, unsigned assertion = proof_record::no_premise) {
        save(proof_undo{proof_journal.size(), proof_terms.size(), proof_children.size()});
        proof_terms.push_back(nullptr);
        unsigned index = proof_journal.size();
        unsigned previous = state(node.index).proof_index;
        unsigned target_version = proof_record::no_premise;
        unsigned begin = proof_children.size();
        if (tag == proof_record::kind::replacement)
            target_version = state(target.index).proof_index;
        else
            for (unsigned i = 0; i < arity(node.index); ++i) {
                proof_children.push_back(state(find(slot({node.index, i}).target).index).proof_index);
                count(&statistics::child_version_entries);
            }
        proof_journal.push_back({tag, node, target, nullptr, nullptr, rule, previous,
                                 target_version, begin, proof_children.size() - begin, assertion});
        save_node(node.index);
        state(node.index).proof_index = index;
        state(node.index).hash = tag == proof_record::kind::replacement ? state(target.index).hash : hash_of(node);
        state(node.index).dirty = false;
        count(&statistics::snapshots);
        if (tag == proof_record::kind::definition || tag == proof_record::kind::replacement)
            admit({tag == proof_record::kind::definition ? admission_event::kind::definition :
                   admission_event::kind::replacement, node, target, 0, assertion});
        if (stats) stats->peak_history_bytes = std::max<uint64_t>(stats->peak_history_bytes,
            proof_journal.size() * sizeof(proof_record) + proof_children.size() * sizeof(unsigned) +
            proof_terms.size() * sizeof(expr*));
        return index;
    }

    void invalidate_ancestors(node_id id) {
        vector<node_id> todo;
        for (auto u = state(id.index).first_use; u.valid(); u = slot(u).next)
            todo.push_back(owner(u));
        while (!todo.empty()) {
            auto current = todo.back();
            todo.pop_back();
            if (!pins.get_manager().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (state(current.index).dirty) continue;
            count(&statistics::ancestor_visits);
            save_node(current.index);
            state(current.index).dirty = true;
            for (auto u = state(current.index).first_use; u.valid(); u = slot(u).next)
                todo.push_back(owner(u));
        }
    }

    void ensure_version(node_id root) {
        if (!state(root.index).dirty) return;
        struct frame { node_id id; unsigned next = 0; };
        vector<frame> todo;
        todo.push_back({root});
        while (!todo.empty()) {
            if (!pins.get_manager().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto& f = todo.back();
            if (f.next < arity(f.id.index)) {
                auto child = find(slot({f.id.index, f.next++}).target);
                if (state(child.index).dirty) todo.push_back({child});
                continue;
            }
            record(proof_record::kind::congruence, f.id, {});
            todo.pop_back();
        }
    }

    node_id allocate(node_kind k, func_decl* decl, sort* s, quantifier* q,
                     unsigned var_index, unsigned count, node_id const* args,
                     node_id binder_source = {}, unsigned patterns = ~0u,
                     unsigned num_decls = ~0u, unsigned const* declarations = nullptr) {
        if (node_limit != SIZE_MAX && num_nodes() >= node_limit) throw rewrite_arena::node_limit{};
        if (size(k) > row_mask)
            throw std::overflow_error("rewrite arena node-kind limit exceeded");
        sbuffer<node_id, 3> children;
        for (unsigned i = 0; i < count; ++i) {
            node_id id = find(args[i]);
            sort* expected = q ? (i == 0 ? q->get_expr()->get_sort() : sort_of(id.index)) :
                decl->get_domain(decl->is_associative() ? 0 : i);
            if (sort_of(id.index) != expected)
                throw std::invalid_argument("rewrite arena argument sort mismatch");
            children.push_back(id);
        }
        node_id id;
        mutate([&] {
            for (auto child : children) ensure_version(child);
            unsigned r = size(k);
            save(allocation_undo{k, r, pins.size()});
            pins.push_back(decl ? static_cast<::ast*>(decl) : q ? static_cast<::ast*>(q) : s);
            id = {encode(k, r)};
            node_state& n = append(k);
            n.root = id;
            if (admission_enabled) {
                if (next_birth == UINT64_MAX) throw std::overflow_error("admission birth ID exhausted");
                admission_births.emplace(id.index, next_birth++);
            }
            if (k == node_kind::var) {
                variables[r].s = s;
                variables[r].index = var_index;
            }
            else if (k == node_kind::quantifier) {
                auto& row = quantifiers[r];
                row.q = q;
                row.args = alloc(vector<argument>, count);
                row.patterns = patterns == ~0u ? q->get_num_patterns() : patterns;
                row.derived = binder_source != node_id{};
                if (row.derived) {
                    auto const& source = quantifiers[imp::row(binder_source.index)];
                    if (num_decls == ~0u) row.declarations = source.declarations;
                    else for (unsigned i = 0; i < num_decls; ++i)
                        row.declarations.push_back(source.declarations.empty() ? declarations[i] : source.declarations[declarations[i]]);
                }
            }
            else {
                declaration(id.index) = decl;
                if (k == node_kind::variadic)
                    variadic[r].args = alloc(vector<argument>, count);
            }
            for (unsigned i = 0; i < count; ++i) {
                use_id u{id.index, i};
                // Allocation undo owns the initial, unpublished slot values.
                slot(u).original = args[i];
                slot(u).target = children[i];
                link(u);
            }
            record(proof_record::kind::definition, id, {});
            this->count(&statistics::allocations);
            if (stats) stats->peak_nodes = std::max<uint64_t>(stats->peak_nodes, num_nodes());
        });
        return id;
    }

    bool check_query_state() const {
        std::array<vector<size_t>, kind_count> counts;
        for (unsigned k = 0; k < kind_count; ++k)
            counts[k].resize(size(static_cast<node_kind>(k)));
        auto resolve = [&](node_id id) {
            size_t steps = 0;
            while (contains(id)) {
                auto next = state(id.index).root;
                if (next == id) return id;
                if (++steps > num_nodes()) break;
                id = next;
            }
            return node_id{};
        };
        vector<node_id> todo;
        auto visit = [&](node_id id) {
            id = resolve(id);
            if (id == node_id{}) return false;
            auto& count = counts[static_cast<unsigned>(id.kind())][row(id.index)];
            if (!count++) todo.push_back(id);
            return true;
        };
        for (auto id : roots)
            if (id != node_id{} && !visit(id)) return false;
        // Discover reachable parents from roots, never from cached query_count.
        while (!todo.empty()) {
            auto id = todo.back();
            todo.pop_back();
            for (unsigned i = 0; i < arity(id.index); ++i)
                if (!visit(slot({id.index, i}).target)) return false;
        }
        for (unsigned i = 0; i < reachable.size(); ++i) {
            auto id = reachable[i];
            if (!contains(id) || !counts[static_cast<unsigned>(id.kind())][row(id.index)] ||
                state(id.index).query_index != i)
                return false;
        }
        for (unsigned k = 0; k < kind_count; ++k) {
            for (unsigned r = 0; r < size(static_cast<node_kind>(k)); ++r) {
                node_id self{encode(static_cast<node_kind>(k), r)};
                auto const& n = state(self.index);
                if (counts[k][r] != n.query_count) return false;
                if (counts[k][r]) {
                    if (n.root != self || n.query_index >= reachable.size() ||
                        reachable[n.query_index] != self) return false;
                }
                else if (n.query_index != ~0u) return false;
                if (n.root != self) continue;
                if (n.proof_index >= proof_journal.size()) return false;
                auto const& version = proof_journal[n.proof_index];
                if (version.node != self) return false;
                if (n.dirty) continue;
                if (version.tag == proof_record::kind::replacement ||
                    version.child_count != arity(self.index) ||
                    version.child_begin > proof_children.size() ||
                    version.child_count > proof_children.size() - version.child_begin)
                    return false;
                for (unsigned i = 0; i < version.child_count; ++i) {
                    auto child = resolve(slot({self.index, i}).target);
                    if (child == node_id{}) return false;
                    auto const& current = state(child.index);
                    if (current.dirty || current.proof_index >= proof_journal.size() ||
                        proof_children[version.child_begin + i] != current.proof_index)
                        return false;
                }
            }
        }
        return true;
    }

    bool check_invariant() const {
        for (auto id : roots) if (id != node_id{} && !contains(id)) return false;
        for (auto const& [key, id] : signatures)
            if (!contains(id) || row(id.index) >= signature_limits[static_cast<unsigned>(id.kind())] ||
                !signature_equal{}(make_signature(id), key))
                return false;
        for (unsigned k = 0; k < kind_count; ++k) {
            auto kind = static_cast<node_kind>(k);
            if (signature_limits[k] > size(kind)) return false;
            for (unsigned r = 0; r < signature_limits[k]; ++r) {
                node_id id{encode(kind, r)};
                auto it = signatures.find(make_signature(id));
                if (it == signatures.end() || it->second.index > id.index) return false;
            }
        }
        if (proof_terms.size() != proof_journal.size())
            return false;
        for (unsigned i = 0; i < proof_journal.size(); ++i) {
            auto const& record = proof_journal[i];
            if (!contains(record.node) || (!!record.before != !!record.after) ||
                (record.after && (record.before->get_sort() != record.after->get_sort() ||
                                  proof_terms.get(i) != record.after)))
                return false;
            switch (record.tag) {
            case proof_record::kind::definition:
                if (record.before != record.after || record.previous != proof_record::no_premise)
                    return false;
                break;
            case proof_record::kind::replacement:
                if (!contains(record.target) || record.target_version >= i ||
                    proof_journal[record.target_version].node != record.target ||
                    (record.after && proof_terms.get(record.target_version) != record.after))
                    return false;
                break;
            case proof_record::kind::congruence:
                if (record.previous >= i || proof_journal[record.previous].child_count != record.child_count)
                    return false;
                break;
            }
            if (record.tag != proof_record::kind::definition &&
                (record.previous >= i || proof_journal[record.previous].node != record.node ||
                 (record.before && proof_terms.get(record.previous) != record.before)))
                return false;
            if (record.child_begin + record.child_count > proof_children.size())
                return false;
            for (unsigned j = 0; j < record.child_count; ++j)
                if (proof_children[record.child_begin + j] >= i)
                    return false;
        }
        unsigned previous_scope = 0;
        for (auto const& scope : scopes) {
            if (scope.limit < previous_scope || scope.limit > journal.size())
                return false;
            previous_scope = scope.limit;
        }
        std::array<vector<size_t>, kind_count> uses, query_counts;
        size_t total = 0;
        for (unsigned k = 0; k < kind_count; ++k) {
            uses[k].resize(size(static_cast<node_kind>(k)));
            query_counts[k].resize(size(static_cast<node_kind>(k)));
        }
        for (auto id : roots) {
            if (id == node_id{}) continue;
            id = find(id);
            ++query_counts[static_cast<unsigned>(id.kind())][row(id.index)];
        }
        for (unsigned i = 0; i < reachable.size(); ++i) {
            auto id = reachable[i];
            if (!contains(id) || !state(id.index).query_count || state(id.index).query_index != i)
                return false;
        }
        for (unsigned k = 0; k < kind_count; ++k) {
            for (unsigned r = 0; r < size(static_cast<node_kind>(k)); ++r) {
                unsigned index = encode(static_cast<node_kind>(k), r);
                auto const& n = state(index);
                node_id self = identity(index);
                if (n.query_count ? (n.root != self || n.query_index >= reachable.size() ||
                                    reachable[n.query_index] != self) : n.query_index != ~0u)
                    return false;
                if (n.proof_index >= proof_journal.size() || proof_journal[n.proof_index].node != self)
                    return false;
                if (!contains(n.root))
                    return false;
                node_id root = self;
                size_t steps = 0;
                while (state(root.index).root != root) {
                    root = state(root.index).root;
                    if (!contains(root) || ++steps > num_nodes())
                        return false;
                }
                if (n.root != self && n.first_use.valid())
                    return false;
                if (n.root == self && !n.dirty && n.hash != hash_of(self))
                    return false;
                for (unsigned i = 0; i < arity(index); ++i) {
                    argument const& a = slot({index, i});
                    if (!contains(a.original) || sort_of(a.original.index) != expected_sort(index, i) ||
                        !contains(a.target) || a.linked != (n.root == self))
                        return false;
                    if (a.linked) {
                        if (find(a.target) != a.target || sort_of(a.target.index) != expected_sort(index, i))
                            return false;
                        ++uses[static_cast<unsigned>(a.target.kind())][row(a.target.index)];
                        ++total;
                        if (n.query_count)
                            ++query_counts[static_cast<unsigned>(a.target.kind())][row(a.target.index)];
                    }
                }
            }
        }
        for (unsigned k = 0; k < kind_count; ++k) {
            for (unsigned r = 0; r < size(static_cast<node_kind>(k)); ++r) {
                unsigned index = encode(static_cast<node_kind>(k), r);
                auto const& n = state(index);
                node_id self = identity(index);
                if (n.query_count != query_counts[k][r]) return false;
                use_id previous;
                size_t count = 0;
                for (use_id u = n.first_use; u.valid(); u = slot(u).next) {
                    argument const& a = slot(u);
                    if (!a.linked || a.target != self || a.prev != previous || ++count > total)
                        return false;
                    previous = u;
                }
                if (count != uses[k][r])
                    return false;
                if (n.root == self)
                    for (unsigned i = 0; i < arity(index); ++i)
                        if (reaches(slot({index, i}).target, self))
                            return false;
            }
        }
        return true;
    }
};

rewrite_arena::rewrite_arena(ast_manager& m): m_imp(alloc(imp, m)) {}
rewrite_arena::~rewrite_arena() = default;

ast_manager& rewrite_arena::manager() const { return m_imp->pins.get_manager(); }
size_t rewrite_arena::exchange_node_limit(size_t limit) { return std::exchange(m_imp->node_limit, limit); }
void rewrite_arena::attach(rewrite_arena_bridge* bridge) { m_imp->bridges.push_back(bridge); }
void rewrite_arena::detach(rewrite_arena_bridge* bridge) {
    for (unsigned i = 0; i < m_imp->bridges.size(); ++i) {
        if (m_imp->bridges[i] != bridge)
            continue;
        m_imp->bridges[i] = m_imp->bridges.back();
        m_imp->bridges.pop_back();
        return;
    }
    UNREACHABLE();
}

void rewrite_arena::push() { m_imp->scopes.push_back({m_imp->journal.size(), m_imp->fresh()}); }

void rewrite_arena::pop(unsigned count) {
    if (count > num_scopes())
        throw std::invalid_argument("rewrite arena scope underflow");
    if (count == 0)
        return;
    unsigned level = num_scopes() - count;
    m_imp->restore(m_imp->scopes[level].limit);
    m_imp->scopes.shrink(level);
}

unsigned rewrite_arena::num_scopes() const { return m_imp->scopes.size(); }

rewrite_arena::checkpoint rewrite_arena::mark() const { return m_imp->mark(); }

void rewrite_arena::rollback(checkpoint const& c) {
    m_imp->validate(c);
    m_imp->restore(c.m_position);
}
rewrite_arena::node_id rewrite_arena::mk_app(func_decl* decl, unsigned count, node_id const* args) {
    if (!decl || (count && !args) ||
        (decl->is_associative() ? count == 0 : count != decl->get_arity()))
        throw std::invalid_argument("invalid rewrite arena application");
    node_kind k = static_cast<node_kind>(static_cast<unsigned>(node_kind::nullary) + std::min(count, 4u));
    return m_imp->allocate(k, decl, nullptr, nullptr, 0, count, args);
}

rewrite_arena::node_id rewrite_arena::mk_var(unsigned index, sort* s) {
    if (!s)
        throw std::invalid_argument("invalid rewrite arena variable sort");
    return m_imp->allocate(node_kind::var, nullptr, s, nullptr, index, 0, nullptr);
}

rewrite_arena::node_id rewrite_arena::mk_quantifier(quantifier* q, node_id body) {
    if (!q)
        throw std::invalid_argument("invalid rewrite arena quantifier");
    auto mark = this->mark();
    try {
        rewrite_arena_bridge bridge(*this);
        sbuffer<node_id, 3> args;
        args.push_back(body);
        for (unsigned i = 0; i < q->get_num_patterns(); ++i) args.push_back(bridge.import_expr(q->get_pattern(i)));
        for (unsigned i = 0; i < q->get_num_no_patterns(); ++i) args.push_back(bridge.import_expr(q->get_no_pattern(i)));
        return mk_quantifier(q, args.size(), args.data());
    }
    catch (...) { rollback(mark); throw; }
}

rewrite_arena::node_id rewrite_arena::mk_quantifier(quantifier* q, unsigned count, node_id const* args) {
    if (!q || !args || count != 1 + q->get_num_patterns() + q->get_num_no_patterns())
        throw std::invalid_argument("invalid rewrite arena quantifier arguments");
    return m_imp->allocate(node_kind::quantifier, nullptr, nullptr, q, 0, count, args);
}

rewrite_arena::node_id rewrite_arena::rebuild_quantifier(node_id source, unsigned count, node_id const* args,
        unsigned patterns, unsigned declarations, unsigned const* indices) {
    source = find(source);
    auto* q = get_quantifier_template(source);
    if (!count || !args || patterns >= count || declarations == 0 ||
        (declarations != ~0u && (!indices || declarations > num_decls(source))))
        throw std::invalid_argument("invalid arena binder metadata");
    if (declarations != ~0u)
        for (unsigned i = 0; i < declarations; ++i)
            if (indices[i] >= num_decls(source) || (i && indices[i] <= indices[i - 1]) ||
                (is_lambda(q) && (declarations != num_decls(source) || indices[i] != i)))
                throw std::invalid_argument("invalid arena binder declaration");
    return m_imp->allocate(node_kind::quantifier, nullptr, nullptr, q,
                           0, count, args, source, patterns, declarations, indices);
}

unsigned rewrite_arena::num_decls(node_id id) const {
    get_quantifier_template(id);
    id = find(id);
    auto const& row = m_imp->quantifiers[imp::row(id.index)];
    return row.declarations.empty() ? row.q->get_num_decls() : row.declarations.size();
}

unsigned rewrite_arena::decl_index(node_id id, unsigned i) const {
    if (i >= num_decls(id)) throw std::invalid_argument("invalid arena binder declaration");
    id = find(id);
    auto const& row = m_imp->quantifiers[imp::row(id.index)];
    return row.declarations.empty() ? i : row.declarations[i];
}

unsigned rewrite_arena::num_patterns(node_id id) const {
    get_quantifier_template(id);
    return m_imp->quantifiers[imp::row(find(id).index)].patterns;
}

bool rewrite_arena::same_binder(node_id x, node_id y) const {
    auto* a = get_quantifier_template(x);
    auto* b = get_quantifier_template(y);
    if (a->get_kind() != b->get_kind() || a->get_weight() != b->get_weight() || a->get_qid() != b->get_qid() ||
        a->get_skid() != b->get_skid() || num_decls(x) != num_decls(y) ||
        num_patterns(x) != num_patterns(y) || num_args(x) != num_args(y)) return false;
    for (unsigned i = 0; i < num_decls(x); ++i)
        if (a->get_decl_sort(decl_index(x, i)) != b->get_decl_sort(decl_index(y, i)) ||
            a->get_decl_name(decl_index(x, i)) != b->get_decl_name(decl_index(y, i))) return false;
    return true;
}

expr_ref rewrite_arena::export_term(node_id id) const {
    return expr_ref(m_imp->version_term(proof_version(find(id)), true), manager());
}

rewrite_arena::node_id rewrite_arena::find_app(func_decl* decl, unsigned count, node_id const* args) const {
    if (!decl || (count && !args) ||
        (decl->is_associative() ? count == 0 : count != decl->get_arity()))
        throw std::invalid_argument("invalid rewrite arena application");
    auto k = static_cast<node_kind>(static_cast<unsigned>(node_kind::nullary) + std::min(count, 4u));
    return m_imp->lookup(m_imp->make_signature(k, decl, nullptr, nullptr, 0, count, args));
}

rewrite_arena::node_id rewrite_arena::find_var(unsigned index, sort* s) const {
    if (!s) throw std::invalid_argument("invalid rewrite arena variable sort");
    return m_imp->lookup(m_imp->make_signature(node_kind::var, nullptr, s, nullptr, index, 0, nullptr));
}

rewrite_arena::node_id rewrite_arena::find_quantifier(quantifier* q, node_id body) const {
    if (!q) throw std::invalid_argument("invalid rewrite arena quantifier");
    return m_imp->lookup(m_imp->make_signature(node_kind::quantifier, nullptr, nullptr, q, 0, 1, &body));
}

rewrite_arena::node_id rewrite_arena::mk_shared_app(func_decl* decl, unsigned count, node_id const* args) {
    auto id = find_app(decl, count, args);
    if (id != node_id{}) m_imp->count(&statistics::shared_hits);
    return id == node_id{} ? mk_app(decl, count, args) : id;
}

rewrite_arena::node_id rewrite_arena::mk_shared_var(unsigned index, sort* s) {
    auto id = find_var(index, s);
    if (id != node_id{}) m_imp->count(&statistics::shared_hits);
    return id == node_id{} ? mk_var(index, s) : id;
}

rewrite_arena::node_id rewrite_arena::mk_shared_quantifier(quantifier* q, node_id body) {
    auto id = find_quantifier(q, body);
    if (id != node_id{}) m_imp->count(&statistics::shared_hits);
    return id == node_id{} ? mk_quantifier(q, body) : id;
}

bool rewrite_arena::contains(node_id id) const { return m_imp->contains(id); }
rewrite_arena::node_id rewrite_arena::find(node_id id) const { return m_imp->find(id); }
bool rewrite_arena::is_replaced(node_id id) const { return find(id) != id; }

ast_kind rewrite_arena::get_kind(node_id id) const {
    switch (find(id).kind()) {
    case node_kind::var: return AST_VAR;
    case node_kind::quantifier: return AST_QUANTIFIER;
    default: return AST_APP;
    }
}

sort* rewrite_arena::get_sort(node_id id) const { return m_imp->sort_of(find(id).index); }
func_decl* rewrite_arena::get_decl(node_id id) const { return m_imp->declaration(find(id).index); }

unsigned rewrite_arena::get_var_index(node_id id) const {
    id = find(id);
    if (id.kind() != node_kind::var)
        throw std::invalid_argument("rewrite arena node is not a variable");
    return m_imp->variables[imp::row(id.index)].index;
}

quantifier* rewrite_arena::get_quantifier_template(node_id id) const {
    id = find(id);
    if (id.kind() != node_kind::quantifier)
        throw std::invalid_argument("rewrite arena node is not a quantifier");
    return m_imp->quantifiers[imp::row(id.index)].q;
}

unsigned rewrite_arena::num_args(node_id id) const { return m_imp->arity(find(id).index); }

rewrite_arena::node_id rewrite_arena::arg(node_id id, unsigned i) const {
    id = find(id);
    if (i >= m_imp->arity(id.index))
        throw std::out_of_range("rewrite arena argument index");
    return find(m_imp->slot({id.index, i}).target);
}

vector<rewrite_arena::node_id> rewrite_arena::parents(node_id id) const {
    vector<node_id> result;
    for (auto u = m_imp->state(find(id).index).first_use; u.valid(); u = m_imp->slot(u).next)
        result.push_back(m_imp->owner(u));
    return result;
}

rewrite_arena::use_iterator& rewrite_arena::use_iterator::operator++() {
    auto next = m_arena->m_imp->slot({m_use.parent.index, m_use.index}).next;
    m_use = {{next.node_index}, next.argument_index};
    return *this;
}

rewrite_arena::use_range rewrite_arena::uses(node_id id) const {
    auto head = m_imp->state(find(id).index).first_use;
    return {use_iterator(this, {{head.node_index}, head.argument_index}), use_iterator(this, {{}, 0})};
}

unsigned rewrite_arena::add_root(node_id id) {
    find(id);
    unsigned index = m_imp->roots.size();
    m_imp->mutate([&] {
        m_imp->save(imp::root_undo{index, index, {}});
        m_imp->roots.push_back(id);
        m_imp->adjust_query(find(id), 1, true);
        m_imp->admit({imp::admission_event::kind::root, id, {}, index});
    });
    return index;
}

void rewrite_arena::remove_root(unsigned index) {
    if (index >= num_root_slots()) throw std::invalid_argument("invalid rewrite arena root slot");
    auto old = m_imp->roots[index];
    if (old == node_id{}) return;
    m_imp->mutate([&] {
        m_imp->save(imp::root_undo{num_root_slots(), index, old});
        m_imp->roots[index] = {};
        m_imp->adjust_query(find(old), 1, false);
        m_imp->admit({imp::admission_event::kind::remove, old, {}, index});
    });
}

unsigned rewrite_arena::num_root_slots() const { return m_imp->roots.size(); }
rewrite_arena::node_id rewrite_arena::root_origin(unsigned index) const {
    if (index >= num_root_slots()) throw std::invalid_argument("invalid rewrite arena root slot");
    return m_imp->roots[index];
}
rewrite_arena::node_id rewrite_arena::root(unsigned index) const {
    auto id = root_origin(index);
    return id == node_id{} ? id : find(id);
}
unsigned rewrite_arena::query_uses(node_id id) const {
    id = find(id);
    return m_imp->state(id.index).query_count;
}
vector<rewrite_arena::node_id> const& rewrite_arena::query_nodes() const {
    return m_imp->reachable;
}

void rewrite_arena::query_changes(checkpoint const& since, vector<node_id>& changes) const {
    m_imp->validate(since);
    changes.reset();
    for (unsigned i = since.m_position; i < m_imp->journal.size(); ++i) {
        if (!manager().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto const& entry = m_imp->journal[i];
        if (entry.tag == imp::update_record::tag_t::query)
            changes.push_back({entry.query_value.node_index});
    }
}

void rewrite_arena::eliminate(node_id from, node_id to) {
    if (manager().proofs_enabled() || m_imp->admission_enabled)
        throw std::invalid_argument("arena elimination does not produce equality proofs");
    replace_core(from, to, symbol("arena.elim-unconstrained"), proof_record::no_premise);
}

void rewrite_arena::replace(node_id from, node_id to, symbol const& rule) {
    replace_core(from, to, rule, proof_record::no_premise);
}

void rewrite_arena::replace_asserted(node_id from, node_id to, unsigned assertion) {
    if (assertion == proof_record::no_premise)
        throw std::invalid_argument("invalid arena assertion justification");
    replace_core(from, to, symbol::null, assertion);
}

void rewrite_arena::replace_core(node_id from, node_id to, symbol const& rule, unsigned assertion) {
    from = find(from);
    to = find(to);
    if (from == to)
        return;
    if (get_sort(from) != get_sort(to) || m_imp->reaches(to, from))
        throw std::invalid_argument("rewrite arena replacement has a sort mismatch or cycle");
    m_imp->mutate([&] {
        m_imp->ensure_version(from);
        m_imp->ensure_version(to);
        m_imp->invalidate_ancestors(from);
        m_imp->count(&statistics::replacements);
        m_imp->record(proof_record::kind::replacement, from, to, rule, assertion);
        unsigned uses = m_imp->state(from.index).query_count;
        if (uses) {
            m_imp->adjust_query(to, uses, true);
            m_imp->adjust_query(from, uses, false);
        }
        while (m_imp->state(from.index).first_use.valid())
            m_imp->retarget(m_imp->state(from.index).first_use, to);
        for (unsigned i = 0; i < m_imp->arity(from.index); ++i)
            m_imp->unlink({from.index, i});
        m_imp->save_node(from.index);
        m_imp->state(from.index).root = to;
    });
}

size_t rewrite_arena::num_nodes() const { return m_imp->num_nodes(); }
size_t rewrite_arena::num_undo_records() const { return m_imp->journal.size(); }
unsigned rewrite_arena::num_proof_records() const { return m_imp->proof_journal.size(); }
size_t rewrite_arena::num_undo_bytes() const { return m_imp->journal.size() * sizeof(imp::update_record); }
size_t rewrite_arena::num_history_bytes() const {
    return m_imp->proof_journal.size() * sizeof(proof_record) +
        m_imp->proof_children.size() * sizeof(unsigned) + m_imp->proof_terms.size() * sizeof(expr*);
}
void rewrite_arena::set_statistics(statistics* stats) { m_imp->stats = stats; }
void rewrite_arena::count(uint64_t statistics::* field) const { m_imp->count(field); }
rewrite_arena::proof_record rewrite_arena::get_proof_record(unsigned index) const {
    if (index >= num_proof_records())
        throw std::out_of_range("rewrite arena proof record index");
    auto result = m_imp->proof_journal[index];
    result.after = m_imp->version_term(index);
    result.before = result.tag == proof_record::kind::definition ? result.after :
        m_imp->version_term(result.previous);
    return result;
}
rewrite_arena::proof_record rewrite_arena::proof_metadata(unsigned index) const {
    if (index >= num_proof_records())
        throw std::out_of_range("rewrite arena proof record index");
    return m_imp->proof_journal[index];
}

func_decl* rewrite_arena::proof_decl(unsigned index) const {
    auto r = proof_metadata(index);
    while (r.tag == proof_record::kind::replacement) r = proof_metadata(r.target_version);
    return r.node.kind() == node_kind::var || r.node.kind() == node_kind::quantifier ?
        nullptr : m_imp->declaration(r.node.index);
}

void rewrite_arena::remember_import(node_id id, expr* original) {
    auto version = proof_origin(id);
    auto const record = m_imp->proof_journal[version];
    bool changed = false;
    for (unsigned i = 0; i < record.child_count; ++i) {
        auto child = m_imp->slot({id.index, i}).original;
        unsigned origin = proof_origin(child);
        changed |= origin != m_imp->proof_children[record.child_begin + i];
        m_imp->proof_children[record.child_begin + i] = origin;
    }
    m_imp->proof_terms.set(version, original);
    if (changed)
        m_imp->record(proof_record::kind::congruence, id, {});
}
proof_ref rewrite_arena::extract_proof(node_id id) const {
    return rewrite_arena_proof_extractor(*this).extract(id);
}
svector<symbol> rewrite_arena::explain(node_id id) const {
    return rewrite_arena_proof_extractor(*this).justifications(id);
}
unsigned rewrite_arena::proof_version(node_id id) const {
    if (!contains(id))
        throw std::invalid_argument("invalid rewrite arena proof node");
    m_imp->mutate([&] { m_imp->ensure_version(id); });
    return m_imp->state(id.index).proof_index;
}
uint64_t rewrite_arena::structural_hash(node_id id) const {
    if (!manager().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    id = find(id);
    m_imp->mutate([&] { m_imp->ensure_version(id); });
    return m_imp->state(id.index).hash;
}
unsigned rewrite_arena::proof_origin(node_id id) const {
    if (!contains(id)) throw std::invalid_argument("invalid rewrite arena proof node");
    unsigned version = m_imp->state(id.index).proof_index;
    while (m_imp->proof_journal[version].previous != proof_record::no_premise)
        version = m_imp->proof_journal[version].previous;
    return version;
}
unsigned rewrite_arena::proof_child(unsigned record, unsigned index) const {
    if (record >= num_proof_records())
        throw std::out_of_range("rewrite arena proof record index");
    auto const& r = m_imp->proof_journal[record];
    if (index >= r.child_count)
        throw std::out_of_range("rewrite arena proof child index");
    return m_imp->proof_children[r.child_begin + index];
}
bool rewrite_arena::check_invariant() const { return m_imp->check_invariant(); }
bool rewrite_arena::check_query_state() const { return m_imp->check_query_state(); }

void rewrite_arena::enable_admission_log() {
    if (num_nodes() || num_root_slots()) throw std::invalid_argument("enable admission logging before construction");
    m_imp->admission_enabled = true;
}

void rewrite_arena::write_admission_log(std::ostream& out) const {
    if (!m_imp->admission_enabled) throw std::invalid_argument("arena admission logging is disabled");
    bv_util bv(manager());
    auto quote = [&](std::string const& text) {
        out << '"';
        for (unsigned char c : text) {
            if (c == '"' || c == '\\') out << '\\' << c;
            else if (c < 32) {
                char const* hex = "0123456789abcdef";
                out << "\\u00" << hex[c >> 4] << hex[c & 15];
            }
            else out << c;
        }
        out << '"';
    };
    auto birth = [&](node_id n) { return m_imp->admission_births.at(n.index); };
    out << "{\"format\":\"z3-arena-admission-v1\",\"events\":[";
    bool first = true;
    for (auto const& event : m_imp->admission) {
        if (!first) out << ',';
        first = false;
        auto n = event.node;
        switch (event.tag) {
        case imp::admission_event::kind::definition: {
            if (n.kind() == node_kind::var || n.kind() == node_kind::quantifier)
                throw std::invalid_argument("admission exporter requires ground Bool/BV applications");
            auto* decl = m_imp->declaration(n.index);
            auto* s = m_imp->sort_of(n.index);
            out << "{\"kind\":\"define\",\"id\":" << birth(n) << ",\"sort\":";
            if (manager().is_bool(s)) out << "\"Bool\"";
            else if (bv.is_bv_sort(s)) out << bv.get_bv_size(s);
            else throw std::invalid_argument("unsupported admission sort");
            out << ",\"op\":";
            if (decl->get_family_id() == null_family_id && !m_imp->arity(n.index)) {
                out << "\"symbol\",\"name\":";
                quote(decl->get_name().str());
            }
            else if (is_decl_of(decl, bv.get_family_id(), OP_BV_NUM)) {
                out << "\"value\",\"value\":" << bv.norm(decl->get_parameter(0).get_rational(), bv.get_bv_size(s));
            }
            else {
                if (decl->get_num_parameters()) throw std::invalid_argument("unsupported admission operator parameters");
                quote(decl->get_name().str());
            }
            out << ",\"args\":[";
            for (unsigned i = 0; i < m_imp->arity(n.index); ++i) {
                if (i) out << ',';
                out << birth(m_imp->slot({n.index, i}).original);
            }
            out << "]}";
            break;
        }
        case imp::admission_event::kind::replacement:
            if (event.assertion != proof_record::no_premise)
                throw std::invalid_argument("asserted replacements require reconstruction evidence");
            out << "{\"kind\":\"replace\",\"from\":" << birth(n) << ",\"to\":" << birth(event.target) << '}';
            break;
        case imp::admission_event::kind::root:
            out << "{\"kind\":\"root\",\"slot\":" << event.slot << ",\"node\":" << birth(n) << '}';
            break;
        case imp::admission_event::kind::remove:
            out << "{\"kind\":\"remove\",\"slot\":" << event.slot << '}';
            break;
        }
    }
    out << "],\"outputs\":[";
    first = true;
    for (unsigned i = 0; i < num_root_slots(); ++i) {
        auto n = root(i);
        if (n == node_id{}) continue;
        if (!first) out << ',';
        first = false;
        out << birth(n);
    }
    out << "]}\n";
}

}
