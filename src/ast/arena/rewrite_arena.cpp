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
#include "ast/rewriter/rewriter_types.h"
#include "util/uint_set.h"
#include "util/map.h"
#include "util/scoped_ptr_vector.h"
#include <algorithm>
#include <array>
#include <limits>
#include <stdexcept>
#include <type_traits>
#include <unordered_map>
#include <vector>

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
        uint64_t revision = 0;
        rewrite_context context;
        unsigned proof_index = proof_record::no_premise;
        bool complete = false;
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
        argument body;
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

    struct node_undo { unsigned index; node_state old; };
    struct argument_undo { use_id id; argument old; };
    struct allocation_undo { node_kind kind; unsigned size; unsigned pins; };
    struct proof_undo { unsigned size; unsigned pins; unsigned children; };
    struct root_undo { unsigned size; unsigned index; node_id old; };
    struct update_record {
        enum class tag_t { node, argument, allocation, proof, root };
        uint64_t serial;
        tag_t tag;
        union {
            node_undo node_value;
            argument_undo argument_value;
            allocation_undo allocation_value;
            proof_undo proof_value;
            root_undo root_value;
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
    mutable bool query_valid = false;
    mutable vector<node_id> reachable;
    mutable u_map<unsigned> query_counts;

    void count(uint64_t statistics::* field) const { if (stats) ++(stats->*field); }

    void refresh_query() const {
        if (query_valid) return;
        u_map<unsigned> counts;
        vector<node_id> nodes, todo;
        auto add = [&](node_id id) {
            id = find(id);
            auto& count = counts.insert_if_not_there(id.index, 0);
            if (count++ == 0) todo.push_back(id);
        };
        for (auto id : roots) if (id != node_id{}) add(id);
        while (!todo.empty()) {
            if (!pins.get_manager().limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto id = todo.back();
            todo.pop_back();
            nodes.push_back(id);
            for (unsigned i = 0; i < arity(id.index); ++i) add(slot({id.index, i}).target);
        }
        reachable.swap(nodes);
        query_counts.swap(counts);
        query_valid = true;
    }

    struct signature {
        node_kind kind;
        func_decl* decl;
        sort* s;
        quantifier* q;
        unsigned var_index;
        std::vector<uint32_t> children;

        bool operator==(signature const& other) const {
            return kind == other.kind && decl == other.decl && s == other.s &&
                var_index == other.var_index && children == other.children &&
                (!q || rewrite_arena::same_binder(q, other.q));
        }
    };

    struct signature_hash {
        size_t operator()(signature const& key) const {
            size_t h = static_cast<unsigned>(key.kind);
            auto combine = [&](size_t v) { h ^= v + 0x9e3779b9u + (h << 6) + (h >> 2); };
            combine(std::hash<func_decl*>()(key.decl));
            combine(std::hash<sort*>()(key.s));
            combine(key.var_index);
            // Binder metadata is compared exactly, including on hash collisions.
            if (key.q) combine(key.q->get_kind());
            for (auto child : key.children) combine(child);
            return h;
        }
    };

    mutable std::unordered_map<signature, node_id, signature_hash> signatures;
    mutable bool signatures_valid = false;

    explicit imp(ast_manager& m): pins(m), proof_terms(m) {}

    void invalidate_signatures() {
        signatures_valid = false;
        signatures.clear();
    }

    signature make_signature(node_kind k, func_decl* decl, sort* s, quantifier* q,
                             unsigned index, unsigned count, node_id const* args) const {
        signature result{k, decl, s, q, index, {}};
        result.children.reserve(count);
        for (unsigned i = 0; i < count; ++i) {
            auto child = args[i];
            if (!contains(child))
                throw std::invalid_argument("invalid rewrite arena node");
            sort* expected = q ? q->get_expr()->get_sort() : decl->get_domain(decl->is_associative() ? 0 : i);
            if (sort_of(child.index) != expected)
                throw std::invalid_argument("rewrite arena argument sort mismatch");
            result.children.push_back(child.index);
        }
        return result;
    }

    signature make_signature(node_id id) const {
        vector<node_id> args;
        for (unsigned i = 0; i < arity(id.index); ++i)
            args.push_back(slot({id.index, i}).original);
        auto k = id.kind();
        return make_signature(k, k >= node_kind::nullary ? declaration(id.index) : nullptr,
                              k == node_kind::var ? sort_of(id.index) : nullptr,
                              k == node_kind::quantifier ? quantifiers[row(id.index)].q : nullptr,
                              k == node_kind::var ? variables[row(id.index)].index : 0,
                              args.size(), args.data());
    }

    node_id lookup(signature const& key) const {
        if (!signatures_valid) {
            signatures.clear();
            for (unsigned k = 0; k < kind_count; ++k)
                for (unsigned r = 0; r < size(static_cast<node_kind>(k)); ++r) {
                    node_id id{encode(static_cast<node_kind>(k), r)};
                    signatures.emplace(make_signature(id), id);
                }
            signatures_valid = true;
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
        case node_kind::quantifier: return 1;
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
        case node_kind::quantifier: return quantifiers[r].body;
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
        query_valid = false;
        journal.push_back(update_record(fresh(), value));
    }
    void save_node(unsigned i) { save(node_undo{i, state(i)}); }
    void save_slot(use_id u) { save(argument_undo{u, slot(u)}); }

    void restore(unsigned position) {
        bool changed = journal.size() > position;
        if (changed) query_valid = false;
        if (changed) invalidate_signatures();
        while (journal.size() > position) {
            auto const& record = journal.back();
            switch (record.tag) {
            case update_record::tag_t::node:
                state(record.node_value.index) = record.node_value.old;
                break;
            case update_record::tag_t::argument:
                slot(record.argument_value.id) = record.argument_value.old;
                break;
            case update_record::tag_t::allocation: {
                auto const& u = record.allocation_value;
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

    void invalidate(node_id id) {
        unsigned_vector todo;
        todo.push_back(id.index);
        visited_set seen;
        while (!todo.empty()) {
            unsigned i = todo.back();
            todo.pop_back();
            auto& visited = seen[static_cast<unsigned>(kind(i))];
            if (visited.contains(row(i)))
                continue;
            visited.insert(row(i));
            count(&statistics::ancestor_visits);
            uint64_t version = fresh();
            save_node(i);
            state(i).complete = false;
            state(i).revision = version;
            for (use_id u = state(i).first_use; u.valid(); u = slot(u).next)
                todo.push_back(u.node_index);
        }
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
            return quantifiers[row(index)].q->get_expr()->get_sort();
        func_decl* decl = declaration(index);
        return decl->get_domain(decl->is_associative() ? 0 : i);
    }

    expr* version_term(unsigned version) {
        if (proof_terms.get(version)) return proof_terms.get(version);
        struct frame { unsigned version; unsigned child = 0; };
        vector<frame> todo;
        todo.push_back({version});
        ast_manager& m = pins.get_manager();
        while (!todo.empty()) {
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
                ptr_vector<expr> args;
                for (unsigned i = 0; i < record.child_count; ++i)
                    args.push_back(proof_terms.get(proof_children[record.child_begin + i]));
                node_id id = record.node;
                expr_ref result(m);
                switch (id.kind()) {
                case node_kind::var:
                    result = m.mk_var(variables[row(id.index)].index, sort_of(id.index));
                    break;
                case node_kind::quantifier:
                    result = m.update_quantifier(quantifiers[row(id.index)].q, args[0]);
                    break;
                default:
                    result = m.mk_app(declaration(id.index), args.size(), args.data());
                    break;
                }
                proof_terms.set(index, result);
                count(&statistics::materializations);
            }
            todo.pop_back();
        }
        return proof_terms.get(version);
    }

    expr* term(node_id id) { return version_term(state(find(id).index).proof_index); }

    expr_ref materialize(node_id id) {
        count(&statistics::materializations);
        ast_manager& m = pins.get_manager();
        ptr_vector<expr> args;
        for (unsigned i = 0; i < arity(id.index); ++i)
            args.push_back(term(slot({id.index, i}).target));
        switch (id.kind()) {
        case node_kind::var:
            return expr_ref(m.mk_var(variables[row(id.index)].index, sort_of(id.index)), m);
        case node_kind::quantifier:
            return expr_ref(m.update_quantifier(quantifiers[row(id.index)].q, args[0]), m);
        default:
            return expr_ref(m.mk_app(declaration(id.index), args.size(), args.data()), m);
        }
    }

    unsigned record(proof_record::kind tag, node_id node, node_id target,
                    expr* before, expr* after, symbol const& rule = symbol::null) {
        save(proof_undo{proof_journal.size(), proof_terms.size(), proof_children.size()});
        proof_terms.push_back(after);
        unsigned index = proof_journal.size();
        unsigned previous = state(node.index).proof_index;
        unsigned target_version = proof_record::no_premise;
        unsigned begin = proof_children.size();
        if (tag == proof_record::kind::replacement)
            target_version = state(target.index).proof_index;
        else
            for (unsigned i = 0; i < arity(node.index); ++i)
                proof_children.push_back(state(find(slot({node.index, i}).target).index).proof_index);
        proof_journal.push_back({tag, node, target, before, after, rule, previous,
                                 target_version, begin, proof_children.size() - begin});
        save_node(node.index);
        state(node.index).proof_index = index;
        return index;
    }

    vector<node_id> affected(node_id id) const {
        vector<node_id> result;
        vector<node_id> todo{id};
        visited_set seen;
        while (!todo.empty()) {
            auto current = todo.back();
            todo.pop_back();
            auto& visited = seen[static_cast<unsigned>(current.kind())];
            if (visited.contains(row(current.index)))
                continue;
            visited.insert(row(current.index));
            result.push_back(current);
            for (auto u = state(current.index).first_use; u.valid(); u = slot(u).next)
                todo.push_back(owner(u));
        }
        return result;
    }

    void record_ancestors(vector<node_id> const& affected) {
        visited_set pending, done;
        vector<node_id> todo;
        for (unsigned i = 1; i < affected.size(); ++i) {
            auto id = affected[i];
            pending[static_cast<unsigned>(id.kind())].insert(row(id.index));
            todo.push_back(id);
        }
        while (!todo.empty()) {
            auto id = todo.back();
            auto& visited = done[static_cast<unsigned>(id.kind())];
            if (visited.contains(row(id.index))) {
                todo.pop_back();
                continue;
            }
            bool ready = true;
            for (unsigned i = 0; i < arity(id.index); ++i) {
                auto child = find(slot({id.index, i}).target);
                unsigned k = static_cast<unsigned>(child.kind());
                if (pending[k].contains(row(child.index)) && !done[k].contains(row(child.index))) {
                    todo.push_back(child);
                    ready = false;
                }
            }
            if (!ready)
                continue;
            expr* before = nullptr;
            expr_ref after(pins.get_manager());
            if (pins.get_manager().proofs_enabled()) {
                before = term(id);
                after = materialize(id);
            }
            if (!after || before != after)
                record(proof_record::kind::congruence, id, {}, before, after);
            visited.insert(row(id.index));
            todo.pop_back();
        }
    }

    node_id allocate(node_kind k, func_decl* decl, sort* s, quantifier* q,
                         unsigned var_index, unsigned count, node_id const* args) {
        if (size(k) > row_mask)
            throw std::overflow_error("rewrite arena node-kind limit exceeded");
        vector<node_id> children(count);
        for (unsigned i = 0; i < count; ++i) {
            node_id id = find(args[i]);
            sort* expected = q ? q->get_expr()->get_sort() : decl->get_domain(decl->is_associative() ? 0 : i);
            if (sort_of(id.index) != expected)
                throw std::invalid_argument("rewrite arena argument sort mismatch");
            children[i] = id;
        }
        node_id id;
        mutate([&] {
            unsigned r = size(k);
            save(allocation_undo{k, r, pins.size()});
            pins.push_back(decl ? static_cast<::ast*>(decl) : q ? static_cast<::ast*>(q) : s);
            id = {encode(k, r)};
            node_state& n = append(k);
            n.root = id;
            n.revision = fresh();
            if (k == node_kind::var) {
                variables[r].s = s;
                variables[r].index = var_index;
            }
            else if (k == node_kind::quantifier) {
                quantifiers[r].q = q;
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
            expr_ref definition(pins.get_manager());
            if (pins.get_manager().proofs_enabled()) definition = materialize(id);
            record(proof_record::kind::definition, id, {}, definition, definition);
            this->count(&statistics::allocations);
            if (signatures_valid)
                signatures.emplace(make_signature(id), id);
        });
        return id;
    }

    bool check_invariant() const {
        for (auto id : roots) if (id != node_id{} && !contains(id)) return false;
        if (signatures_valid) {
            for (auto const& [key, id] : signatures)
                if (!contains(id) || !(make_signature(id) == key))
                    return false;
            for (unsigned k = 0; k < kind_count; ++k)
                for (unsigned r = 0; r < size(static_cast<node_kind>(k)); ++r) {
                    node_id id{encode(static_cast<node_kind>(k), r)};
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
        std::array<vector<size_t>, kind_count> uses;
        size_t total = 0;
        for (unsigned k = 0; k < kind_count; ++k)
            uses[k].resize(size(static_cast<node_kind>(k)));
        for (unsigned k = 0; k < kind_count; ++k) {
            for (unsigned r = 0; r < size(static_cast<node_kind>(k)); ++r) {
                unsigned index = encode(static_cast<node_kind>(k), r);
                auto const& n = state(index);
                node_id self = identity(index);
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
                    }
                }
            }
        }
        for (unsigned k = 0; k < kind_count; ++k) {
            for (unsigned r = 0; r < size(static_cast<node_kind>(k)); ++r) {
                unsigned index = encode(static_cast<node_kind>(k), r);
                auto const& n = state(index);
                node_id self = identity(index);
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
    return m_imp->allocate(node_kind::quantifier, nullptr, nullptr, q, 0, 1, &body);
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
    m_imp->refresh_query();
    return m_imp->query_counts.get(id.index, 0);
}
vector<rewrite_arena::node_id> const& rewrite_arena::query_nodes() const {
    m_imp->refresh_query();
    return m_imp->reachable;
}

void rewrite_arena::replace(node_id from, node_id to, symbol const& rule) {
    from = find(from);
    to = find(to);
    if (from == to)
        return;
    if (get_sort(from) != get_sort(to) || m_imp->reaches(to, from))
        throw std::invalid_argument("rewrite arena replacement has a sort mismatch or cycle");
    auto affected = m_imp->affected(from);
    m_imp->mutate([&] {
        m_imp->count(&statistics::replacements);
        expr* before = nullptr;
        expr* after = nullptr;
        if (manager().proofs_enabled()) {
            before = m_imp->term(from);
            after = m_imp->term(to);
        }
        m_imp->record(proof_record::kind::replacement, from, to,
                      before, after, rule);
        m_imp->invalidate(from);
        while (m_imp->state(from.index).first_use.valid())
            m_imp->retarget(m_imp->state(from.index).first_use, to);
        for (unsigned i = 0; i < m_imp->arity(from.index); ++i)
            m_imp->unlink({from.index, i});
        m_imp->save_node(from.index);
        m_imp->state(from.index).root = to;
        m_imp->record_ancestors(affected);
    });
}

void rewrite_arena::mark_complete(node_id id, rewrite_context const& context) {
    id = find(id);
    if (is_complete(id, context))
        return;
    m_imp->mutate([&] {
        m_imp->save_node(id.index);
        auto& n = m_imp->state(id.index);
        n.complete = true;
        n.context = context;
    });
}

bool rewrite_arena::is_complete(node_id id, rewrite_context const& context) const {
    auto const& n = m_imp->state(find(id).index);
    return n.complete && n.context == context;
}

uint64_t rewrite_arena::revision(node_id id) const { return m_imp->state(find(id).index).revision; }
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
proof_ref rewrite_arena::extract_proof(node_id id) const {
    return rewrite_arena_proof_extractor(*this).extract(id);
}
svector<symbol> rewrite_arena::explain(node_id id) const {
    return rewrite_arena_proof_extractor(*this).justifications(id);
}
unsigned rewrite_arena::proof_version(node_id id) const {
    if (!contains(id))
        throw std::invalid_argument("invalid rewrite arena proof node");
    return m_imp->state(id.index).proof_index;
}
unsigned rewrite_arena::proof_origin(node_id id) const {
    unsigned version = proof_version(id);
    while (m_imp->proof_journal[version].previous != proof_record::no_premise)
        version = m_imp->proof_journal[version].previous;
    return version;
}
unsigned rewrite_arena::proof_child(unsigned record, unsigned index) const {
    auto const& r = m_imp->proof_journal[record];
    if (index >= r.child_count)
        throw std::out_of_range("rewrite arena proof child index");
    return m_imp->proof_children[r.child_begin + index];
}
bool rewrite_arena::check_invariant() const { return m_imp->check_invariant(); }

}
