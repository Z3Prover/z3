/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena_table.h

Abstract:

    Kind-tagged paged DAG storage. Each row is entered in the use list of each child;
    set_child redirects one edge. The table knows nothing about rewriting or
    replacement and keeps no undo log: callers journal edge changes themselves.

--*/
#pragma once

#include "ast/ast.h"
#include "util/buffer.h"
#include "util/scoped_ptr_vector.h"
#include "util/vector.h"
#include <algorithm>
#include <array>
#include <cstdint>
#include <new>
#include <stdexcept>
#include <type_traits>
#include <unordered_map>

namespace arena {

enum class node_kind : unsigned { var, quantifier, nullary, unary, binary, ternary, variadic, invalid };

// Handles are table-local; discard handles to removed rows before indices are reused.
struct node_id {
    static constexpr unsigned null_index = UINT32_MAX;
    static constexpr unsigned kind_shift = 29;
    uint32_t index = null_index;
    node_kind kind() const { return static_cast<node_kind>(index >> kind_shift); }
    bool operator==(node_id const&) const = default;
    bool valid() const { return index != null_index; }
};
static_assert(sizeof(node_id) == sizeof(uint32_t));

// An append-only log of trivially destructible entries in fixed-size pages. Growth adds a
// page instead of reallocating, so entries are never copied and a large log does not
// fault in a fresh copy of itself on every growth step. Shrinking keeps one spare page,
// so a log oscillating around a page boundary does not reallocate either.
template<typename T, unsigned Shift = 12>
class paged_log {
    static_assert(std::is_trivially_destructible_v<T>);
    static constexpr unsigned page_size = 1u << Shift;
    ptr_vector<T> m_pages;
    unsigned m_size = 0;
    void release(unsigned keep) {
        while (m_pages.size() > keep) {
            memory::deallocate(m_pages.back());
            m_pages.pop_back();
        }
    }
public:
    paged_log() = default;
    paged_log(paged_log const&) = delete;
    paged_log& operator=(paged_log const&) = delete;
    ~paged_log() { release(0); }
    unsigned size() const { return m_size; }
    bool empty() const { return m_size == 0; }
    T& operator[](unsigned i) { return m_pages[i >> Shift][i & (page_size - 1)]; }
    T const& operator[](unsigned i) const { return m_pages[i >> Shift][i & (page_size - 1)]; }
    T& back() { return (*this)[m_size - 1]; }
    T const& back() const { return (*this)[m_size - 1]; }
    void push_back(T const& value) {
        if ((m_size >> Shift) == m_pages.size())
            m_pages.push_back(static_cast<T*>(memory::allocate(sizeof(T) * page_size)));
        new (&(*this)[m_size]) T(value);
        ++m_size;
    }
    void pop_back() { SASSERT(m_size > 0); --m_size; }
    void shrink(unsigned size) {
        SASSERT(size <= m_size);
        m_size = size;
        release((size >> Shift) + 2);
    }
};

template<typename Ext>
class arena_table {
public:
    static constexpr unsigned kind_count = static_cast<unsigned>(node_kind::invalid);

    struct use_id {
        unsigned node_index = node_id::null_index;
        unsigned argument_index = 0;
        bool operator==(use_id const&) const = default;
        bool valid() const { return node_index != node_id::null_index; }
    };

    struct argument {
        node_id child;
        use_id prev, next;
        // Construction-time child; set_child redirects `child` but never this.
        node_id original;
    };

private:
    static constexpr unsigned page_shift = 8;
    static constexpr unsigned page_size = 1u << page_shift;
    static constexpr unsigned row_mask = (1u << node_id::kind_shift) - 1;

    struct row_header : Ext {
        use_id first_use;
        unsigned depth = 0;
        bool is_ground = false;
        bool has_binders = false;
    };

    template<unsigned N> struct application_row : row_header {
        func_decl* decl = nullptr;
        std::array<argument, N> args;
    };

    struct nullary_row : row_header {
        func_decl* decl = nullptr;
    };

    struct variable_row : row_header {
        sort* s = nullptr;
        unsigned index = 0;
    };

    struct quantifier_row : row_header {
        quantifier* q = nullptr;
        vector<argument> args;
        unsigned_vector declarations;
        unsigned patterns = 0;
        bool derived = false;
    };

    struct variadic_row : row_header {
        func_decl* decl = nullptr;
        vector<argument> args;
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

    paged_table<variable_row> m_variables;
    paged_table<quantifier_row> m_quantifiers;
    paged_table<nullary_row> m_nullary;
    paged_table<application_row<1>> m_unary;
    paged_table<application_row<2>> m_binary;
    paged_table<application_row<3>> m_ternary;
    paged_table<variadic_row> m_variadic;

    row_header& header(unsigned index) {
        unsigned r = row(index);
        switch (kind(index)) {
        case node_kind::var: return m_variables[r];
        case node_kind::quantifier: return m_quantifiers[r];
        case node_kind::nullary: return m_nullary[r];
        case node_kind::unary: return m_unary[r];
        case node_kind::binary: return m_binary[r];
        case node_kind::ternary: return m_ternary[r];
        case node_kind::variadic: return m_variadic[r];
        default: throw std::invalid_argument("invalid arena node kind");
        }
    }

    row_header const& header(unsigned index) const { return const_cast<arena_table*>(this)->header(index); }

    struct no_visit { void operator()() const {} };

    // Hash-consing index over each row's construction signature: its declaration or
    // binder and its construction-time children (argument::original), so set_child
    // does not change keys. Rows are entered lazily on lookup. The index is an
    // open-addressing table of row IDs with cached hashes; keys are read from rows.
    struct signature_probe {
        node_kind kind;
        func_decl* decl;
        sort* s;
        quantifier* q;
        unsigned var_index, count;
        node_id const* args;
        arena_table const* owner = nullptr;
        node_id node;
        unsigned size() const { return count; }
        uint32_t child(unsigned i) const {
            return owner ? owner->slot({node.index, i}).original.index : args[i].index;
        }
    };

    static uint32_t signature_hash(signature_probe const& key) {
        uint64_t h = static_cast<unsigned>(key.kind);
        auto combine = [&](uint64_t v) { h ^= v + UINT64_C(0x9e3779b97f4a7c15) + (h << 6) + (h >> 2); };
        combine(reinterpret_cast<uintptr_t>(key.decl));
        combine(reinterpret_cast<uintptr_t>(key.s));
        combine(key.var_index);
        // Binder metadata is compared exactly, including on hash collisions.
        if (key.q) combine(key.q->get_kind());
        for (unsigned i = 0; i < key.size(); ++i) combine(key.child(i));
        // Finalize (fmix64): the table indexes by low bits, and pointers have none.
        h ^= h >> 33;
        h *= UINT64_C(0xff51afd7ed558ccd);
        h ^= h >> 33;
        h *= UINT64_C(0xc4ceb9fe1a85ec53);
        h ^= h >> 33;
        return static_cast<uint32_t>(h);
    }

    static bool signature_equal(signature_probe const& x, signature_probe const& y) {
        if (x.kind != y.kind || x.decl != y.decl || x.s != y.s ||
            x.var_index != y.var_index || x.size() != y.size() ||
            (x.q != y.q && (!x.q || !y.q || !same_binder(x.q, y.q)))) return false;
        for (unsigned i = 0; i < x.size(); ++i)
            if (x.child(i) != y.child(i)) return false;
        return true;
    }

    // Row IDs never reach these values: the kind tag of a valid row is below invalid.
    static constexpr uint32_t empty_entry = UINT32_MAX, deleted_entry = UINT32_MAX - 1;
    struct index_entry { uint32_t hash; uint32_t id; };
    mutable svector<index_entry> m_signatures;
    mutable unsigned m_signatures_used = 0, m_signatures_live = 0;
    mutable uint64_t m_signature_probes = 0, m_signature_finds = 0;
    mutable std::array<unsigned, kind_count> m_signature_limits{};
    // Per kind, in row order: rows that took over an index entry from an older row.
    struct superseded { unsigned row; unsigned previous; };
    std::array<svector<superseded>, kind_count> m_superseded;

    signature_probe make_signature(node_kind k, func_decl* decl, sort* s, quantifier* q,
                                   unsigned index, unsigned count, node_id const* args) const {
        for (unsigned i = 0; i < count; ++i) {
            auto child = args[i];
            check(child);
            sort* expected = q ? q->get_expr()->get_sort() : decl->get_domain(decl->is_associative() ? 0 : i);
            if (sort_of(child.index) != expected)
                throw std::invalid_argument("rewrite arena argument sort mismatch");
        }
        return {k, decl, s, q, index, count, args};
    }

    signature_probe make_signature(node_id id) const {
        auto k = id.kind();
        // Template-only lookup must not alias a binder with arena-local metadata changes.
        bool derived = k == node_kind::quantifier && quantifier_at(id.index).derived;
        return {k, k >= node_kind::nullary ? declaration(id.index) : nullptr,
                k == node_kind::var ? sort_of(id.index) : nullptr,
                k == node_kind::quantifier ? quantifier_at(id.index).q : nullptr,
                k == node_kind::var ? variable_at(id.index).index : derived ? row(id.index) + 1 : 0,
                k == node_kind::quantifier && !derived ? 1 : arity(id.index), nullptr, this, id};
    }

    // Position of the entry holding key, or UINT_MAX.
    unsigned find_signature(signature_probe const& key, uint32_t h) const {
        ++m_signature_finds;
        if (m_signatures.empty()) return UINT_MAX;
        unsigned mask = m_signatures.size() - 1;
        for (unsigned i = h & mask;; i = (i + 1) & mask) {
            ++m_signature_probes;
            auto const& e = m_signatures[i];
            if (e.id == empty_entry) return UINT_MAX;
            if (e.id != deleted_entry && e.hash == h && signature_equal(key, make_signature(node_id{e.id})))
                return i;
        }
    }

    void rehash_signatures() const {
        unsigned capacity = 64;
        while (capacity < 4 * (m_signatures_live + 1)) capacity *= 2;
        svector<index_entry> old;
        old.swap(m_signatures);
        m_signatures.resize(capacity, index_entry{0, empty_entry});
        unsigned mask = capacity - 1;
        for (auto const& e : old) {
            if (e.id >= deleted_entry) continue;
            unsigned i = e.hash & mask;
            while (m_signatures[i].id != empty_entry) i = (i + 1) & mask;
            m_signatures[i] = e;
        }
        m_signatures_used = m_signatures_live;
    }

    // Enters id under key, which must not already be present.
    void insert_signature(node_id id, uint32_t h) const {
        if (2 * (m_signatures_used + 1) > m_signatures.size()) rehash_signatures();
        unsigned mask = m_signatures.size() - 1;
        unsigned i = h & mask;
        while (m_signatures[i].id < deleted_entry) i = (i + 1) & mask;
        if (m_signatures[i].id == empty_entry) ++m_signatures_used;
        m_signatures[i] = {h, id.index};
        ++m_signatures_live;
    }

    // Enters a row under its signature unless another row already holds it.
    void index_row(node_id id) const {
        auto probe = make_signature(id);
        auto h = signature_hash(probe);
        if (find_signature(probe, h) == UINT_MAX) insert_signature(id, h);
    }
    bool is_indexed(node_id id) const {
        return row(id.index) < m_signature_limits[static_cast<unsigned>(id.kind())];
    }

    template<typename Visit>
    node_id lookup(signature_probe const& key, Visit& visit, uint32_t* hash = nullptr) const {
        for (unsigned k = 0; k < kind_count; ++k) {
            auto kind = static_cast<node_kind>(k);
            while (m_signature_limits[k] < size(kind)) {
                index_row(node_id{encode(kind, m_signature_limits[k])});
                ++m_signature_limits[k];
                visit();
            }
        }
        auto h = signature_hash(key);
        if (hash) *hash = h;
        unsigned pos = find_signature(key, h);
        return pos == UINT_MAX ? node_id{} : node_id{m_signatures[pos].id};
    }

public:
    static node_kind app_kind(unsigned count) {
        return static_cast<node_kind>(static_cast<unsigned>(node_kind::nullary) + std::min(count, 4u));
    }

    static void check_app(func_decl* decl, unsigned count, node_id const* args) {
        if (!decl || (count && !args) ||
            (decl->is_associative() ? count == 0 : count != decl->get_arity()))
            throw std::invalid_argument("invalid rewrite arena application");
    }

private:

    void check(node_id id) const {
        if (!contains(id)) throw std::invalid_argument("invalid rewrite arena node");
    }

    void check_target(node_id id, sort* expected) const {
        check(id);
        if (sort_of(id.index) != expected)
            throw std::invalid_argument("rewrite arena argument sort mismatch");
    }

    node_id add_quantifier(quantifier* q, unsigned count, node_id const* children,
                           node_id source, unsigned patterns, unsigned num_decls,
                           unsigned const* declarations) {
        check_target(children[0], q->get_expr()->get_sort());
        for (unsigned i = 1; i < count; ++i) check(children[i]);
        auto id = append(node_kind::quantifier, count, children);
        auto& r = quantifier_at(id.index);
        r.q = q;
        r.patterns = patterns;
        r.derived = source != node_id{};
        if (r.derived) {
            auto const& s = quantifier_at(source.index);
            if (num_decls == ~0u) r.declarations = s.declarations;
            else for (unsigned i = 0; i < num_decls; ++i)
                r.declarations.push_back(s.declarations.empty() ? declarations[i] : s.declarations[declarations[i]]);
        }
        return id;
    }

public:
    static node_kind kind(unsigned index) { return static_cast<node_kind>(index >> node_id::kind_shift); }
    static unsigned row(unsigned index) { return index & row_mask; }
    static unsigned encode(node_kind k, unsigned r) { return (static_cast<unsigned>(k) << node_id::kind_shift) | r; }
    static node_id owner(use_id u) { return {u.node_index}; }

    unsigned size(node_kind k) const {
        switch (k) {
        case node_kind::var: return m_variables.size();
        case node_kind::quantifier: return m_quantifiers.size();
        case node_kind::nullary: return m_nullary.size();
        case node_kind::unary: return m_unary.size();
        case node_kind::binary: return m_binary.size();
        case node_kind::ternary: return m_ternary.size();
        case node_kind::variadic: return m_variadic.size();
        default: return 0;
        }
    }

    size_t num_nodes() const {
        size_t count = 0;
        for (unsigned k = 0; k < kind_count; ++k)
            count += size(static_cast<node_kind>(k));
        return count;
    }

    bool contains(node_id id) const { return row(id.index) < size(id.kind()); }
    // Signature-index lookups and the table slots they inspected, for clustering checks.
    uint64_t signature_finds() const { return m_signature_finds; }
    uint64_t signature_probes() const { return m_signature_probes; }

    static bool same_binder(quantifier* x, quantifier* y) {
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

    // Checked construction; the new row is entered in each child's use list.
    node_id mk_app(func_decl* decl, unsigned count, node_id const* children) {
        check_app(decl, count, children);
        for (unsigned i = 0; i < count; ++i)
            check_target(children[i], decl->get_domain(decl->is_associative() ? 0 : i));
        auto id = append(app_kind(count), count, children);
        declaration(id.index) = decl;
        return id;
    }

    node_id mk_var(unsigned index, sort* s) {
        if (!s)
            throw std::invalid_argument("invalid rewrite arena variable sort");
        auto id = append(node_kind::var, 0, nullptr);
        variable_at(id.index).s = s;
        variable_at(id.index).index = index;
        return id;
    }

    // Arguments are the body, patterns, then no-patterns.
    node_id mk_quantifier(quantifier* q, unsigned count, node_id const* children) {
        if (!q || !children || count != 1 + q->get_num_patterns() + q->get_num_no_patterns())
            throw std::invalid_argument("invalid rewrite arena quantifier arguments");
        return add_quantifier(q, count, children, {}, q->get_num_patterns(), ~0u, nullptr);
    }

    // Copies the source binder's metadata; optional declaration indices select retained
    // declarations in source order.
    node_id rebuild_quantifier(node_id source, unsigned count, node_id const* children, unsigned patterns,
                               unsigned declarations = ~0u, unsigned const* indices = nullptr) {
        auto* q = get_quantifier_template(source);
        unsigned source_decls = num_decls(source);
        if (!count || !children || patterns >= count || declarations == 0 ||
            (declarations != ~0u && (!indices || declarations > source_decls)))
            throw std::invalid_argument("invalid arena binder metadata");
        if (declarations != ~0u)
            for (unsigned i = 0; i < declarations; ++i)
                if (indices[i] >= source_decls || (i && indices[i] <= indices[i - 1]) ||
                    (is_lambda(q) && (declarations != source_decls || indices[i] != i)))
                    throw std::invalid_argument("invalid arena binder declaration");
        return add_quantifier(q, count, children, source, patterns, declarations, indices);
    }

    // Exact construction signatures over the supplied child IDs. Visit runs once per row
    // newly added to the lazy index.
    // On a miss, hash receives the signature hash for index_new_row.
    template<typename Visit = no_visit>
    node_id find_app(func_decl* decl, unsigned count, node_id const* args, Visit visit = {},
                     uint32_t* hash = nullptr) const {
        check_app(decl, count, args);
        return lookup(make_signature(app_kind(count), decl, nullptr, nullptr, 0, count, args), visit, hash);
    }

    // Enters a row built right after a lookup of its signature missed, with the hash that
    // lookup computed, instead of hashing and probing for it again on the next lookup.
    // Lookups index every earlier row first, so this applies only while id is the next
    // row to index; otherwise the row is indexed lazily as usual.
    template<typename Visit = no_visit>
    void index_new_row(node_id id, uint32_t hash, Visit visit = {}) const {
        unsigned k = static_cast<unsigned>(id.kind());
        if (m_signature_limits[k] != row(id.index) || row(id.index) + 1 != size(id.kind())) return;
        SASSERT(hash == signature_hash(make_signature(id)));
        insert_signature(id, hash);
        ++m_signature_limits[k];
        visit();
    }

    // Makes id the row returned for its construction signature, superseding an earlier
    // row with the same signature. Rollback of id restores the earlier row.
    template<typename Visit = no_visit>
    void prefer_signature(node_id id, Visit visit = {}) {
        check(id);
        auto probe = make_signature(id);
        lookup(probe, visit);
        auto h = signature_hash(probe);
        unsigned pos = find_signature(probe, h);
        if (pos == UINT_MAX) insert_signature(id, h);
        else if (m_signatures[pos].id != id.index) {
            m_superseded[static_cast<unsigned>(id.kind())].push_back({row(id.index), m_signatures[pos].id});
            m_signatures[pos].id = id.index;
        }
    }

    template<typename Visit = no_visit>
    node_id find_var(unsigned index, sort* s, Visit visit = {}) const {
        if (!s) throw std::invalid_argument("invalid rewrite arena variable sort");
        return lookup(make_signature(node_kind::var, nullptr, s, nullptr, index, 0, nullptr), visit);
    }

    template<typename Visit = no_visit>
    node_id find_quantifier(quantifier* q, node_id body, Visit visit = {}) const {
        if (!q) throw std::invalid_argument("invalid rewrite arena quantifier");
        return lookup(make_signature(node_kind::quantifier, nullptr, nullptr, q, 0, 1, &body), visit);
    }

    // Accessors read the row as stored.
    ast_kind get_kind(node_id id) const {
        check(id);
        switch (id.kind()) {
        case node_kind::var: return AST_VAR;
        case node_kind::quantifier: return AST_QUANTIFIER;
        default: return AST_APP;
        }
    }
    sort* get_sort(node_id id) const { check(id); return sort_of(id.index); }
    func_decl* get_decl(node_id id) const { check(id); return declaration(id.index); }
    unsigned get_var_index(node_id id) const {
        check(id);
        if (id.kind() != node_kind::var)
            throw std::invalid_argument("rewrite arena node is not a variable");
        return variable_at(id.index).index;
    }
    quantifier* get_quantifier_template(node_id id) const {
        check(id);
        if (id.kind() != node_kind::quantifier)
            throw std::invalid_argument("rewrite arena node is not a quantifier");
        return quantifier_at(id.index).q;
    }
    unsigned num_args(node_id id) const { check(id); return arity(id.index); }
    node_id arg(node_id id, unsigned i) const {
        if (i >= num_args(id))
            throw std::out_of_range("rewrite arena argument index");
        return slot({id.index, i}).child;
    }
    unsigned num_decls(node_id id) const {
        get_quantifier_template(id);
        auto const& r = quantifier_at(id.index);
        return r.declarations.empty() ? r.q->get_num_decls() : r.declarations.size();
    }
    unsigned decl_index(node_id id, unsigned i) const {
        if (i >= num_decls(id)) throw std::invalid_argument("invalid arena binder declaration");
        auto const& r = quantifier_at(id.index);
        return r.declarations.empty() ? i : r.declarations[i];
    }
    unsigned num_patterns(node_id id) const {
        get_quantifier_template(id);
        return quantifier_at(id.index).patterns;
    }
    bool same_binder(node_id x, node_id y) const {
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
    sort* expected_sort(unsigned index, unsigned i) const {
        if (kind(index) == node_kind::quantifier)
            return i == 0 ? quantifier_at(index).q->get_expr()->get_sort() :
                sort_of(slot({index, i}).child.index);
        func_decl* decl = declaration(index);
        return decl->get_domain(decl->is_associative() ? 0 : i);
    }
    // One entry per argument occurrence, including repeated uses by a parent.
    vector<node_id> parents(node_id id) const {
        check(id);
        vector<node_id> result;
        for (auto u = first_use(id.index); u.valid(); u = slot(u).next)
            result.push_back(owner(u));
        return result;
    }

    // Redirects one edge to a child of the same sort and moves it to that child's use
    // list. The row keeps its construction signature and construction-time flags.
    // Undoing a redirection is another set_child; rows must be restored to their
    // construction children before shrink removes them.
    void set_child(use_id u, node_id child) {
        node_id id = owner(u);
        check(child);
        if (sort_of(child.index) != expected_sort(id.index, u.argument_index))
            throw std::invalid_argument("rewrite arena argument sort mismatch");
        SASSERT(child != id);
        auto& limit = m_signature_limits[static_cast<unsigned>(id.kind())];
        while (limit <= row(id.index)) index_row(node_id{encode(id.kind(), limit++)});
        unlink(u);
        slot(u).child = child;
        link(u);
    }

    // Children have their expected sorts, edges agree with the use lists, and the
    // signature index names only indexed rows of the key's kind and arity.
    bool check_structure() const {
        unsigned live = 0;
        for (auto const& e : m_signatures) {
            if (e.id >= deleted_entry) continue;
            node_id id{e.id};
            ++live;
            if (!contains(id) || !is_indexed(id) || e.hash != signature_hash(make_signature(id)))
                return false;
        }
        if (live != m_signatures_live) return false;
        std::array<vector<size_t>, kind_count> uses;
        size_t total = 0;
        for (unsigned k = 0; k < kind_count; ++k) {
            auto kind = static_cast<node_kind>(k);
            if (m_signature_limits[k] > size(kind)) return false;
            uses[k].resize(size(kind));
        }
        for (unsigned k = 0; k < kind_count; ++k)
            for (unsigned r = 0; r < size(static_cast<node_kind>(k)); ++r) {
                unsigned index = encode(static_cast<node_kind>(k), r);
                for (unsigned i = 0; i < arity(index); ++i) {
                    argument const& a = slot({index, i});
                    if (!contains(a.child) || sort_of(a.child.index) != expected_sort(index, i))
                        return false;
                    ++uses[static_cast<unsigned>(a.child.kind())][row(a.child.index)];
                    ++total;
                }
            }
        for (unsigned k = 0; k < kind_count; ++k)
            for (unsigned r = 0; r < size(static_cast<node_kind>(k)); ++r) {
                unsigned index = encode(static_cast<node_kind>(k), r);
                use_id previous;
                size_t count = 0;
                for (use_id u = first_use(index); u.valid(); u = slot(u).next) {
                    argument const& a = slot(u);
                    if (a.child != node_id{index} || a.prev != previous || ++count > total)
                        return false;
                    previous = u;
                }
                if (count != uses[k][r]) return false;
            }
        return true;
    }

    Ext& extension(unsigned index) { return header(index); }
    Ext const& extension(unsigned index) const { return header(index); }
    bool is_ground(unsigned index) const { return header(index).is_ground; }
    bool has_binders(unsigned index) const { return header(index).has_binders; }
    unsigned depth(unsigned index) const { return header(index).depth; }
    use_id& first_use(unsigned index) { return header(index).first_use; }
    use_id first_use(unsigned index) const { return header(index).first_use; }
    variable_row& variable_at(unsigned index) { return m_variables[row(index)]; }
    variable_row const& variable_at(unsigned index) const { return m_variables[row(index)]; }
    quantifier_row& quantifier_at(unsigned index) { return m_quantifiers[row(index)]; }
    quantifier_row const& quantifier_at(unsigned index) const { return m_quantifiers[row(index)]; }

    // Raw construction without sort checks; enters the row in its children's use lists.
    node_id append(node_kind k, unsigned count, node_id const* children) {
        unsigned r = size(k);
        if (r > row_mask)
            throw std::overflow_error("rewrite arena node-kind limit exceeded");
        switch (k) {
        case node_kind::var: m_variables.append(); break;
        case node_kind::quantifier: m_quantifiers.append().args = vector<argument>(count); break;
        case node_kind::nullary: m_nullary.append(); break;
        case node_kind::unary: m_unary.append(); break;
        case node_kind::binary: m_binary.append(); break;
        case node_kind::ternary: m_ternary.append(); break;
        case node_kind::variadic: m_variadic.append().args = vector<argument>(count); break;
        default: throw std::invalid_argument("invalid arena node kind");
        }
        node_id id{encode(k, r)};
        auto& h = header(id.index);
        h.is_ground = k >= node_kind::nullary;
        h.has_binders = k == node_kind::quantifier;
        for (unsigned i = 0; i < count; ++i) {
            auto child = children[i];
            SASSERT(contains(child) && child != id);
            auto const& c = header(child.index);
            h.depth = std::max(h.depth, c.depth + 1);
            h.is_ground &= c.is_ground;
            h.has_binders |= c.has_binders;
            slot({id.index, i}).child = child;
            slot({id.index, i}).original = child;
            link({id.index, i});
        }
        return id;
    }

    // Removes the newest rows. Rows that remain must not use the removed rows.
    void shrink(node_kind k, unsigned new_size) {
        for (unsigned r = size(k); r > new_size; ) {
            unsigned index = encode(k, --r);
            SASSERT(!first_use(index).valid());
            for (unsigned i = arity(index); i-- > 0; )
                unlink({index, i});
        }
        auto& limit = m_signature_limits[static_cast<unsigned>(k)];
        auto& superseded = m_superseded[static_cast<unsigned>(k)];
        for (unsigned r = std::min(limit, size(k)); r > new_size; ) {
            node_id id{encode(k, --r)};
            auto probe = make_signature(id);
            unsigned pos = find_signature(probe, signature_hash(probe));
            if (pos != UINT_MAX && m_signatures[pos].id == id.index) {
                m_signatures[pos].id = deleted_entry;
                --m_signatures_live;
            }
            // Hand the entry back to the row prefer_signature displaced; it is older, so
            // it is still indexed, and this loop reaches it later if it is removed too.
            for (; !superseded.empty() && superseded.back().row >= r; superseded.pop_back())
                if (superseded.back().row == r) index_row(node_id{superseded.back().previous});
        }
        while (!superseded.empty() && superseded.back().row >= new_size) superseded.pop_back();
        limit = std::min(limit, new_size);
        switch (k) {
        case node_kind::var: m_variables.shrink(new_size); break;
        case node_kind::quantifier: m_quantifiers.shrink(new_size); break;
        case node_kind::nullary: m_nullary.shrink(new_size); break;
        case node_kind::unary: m_unary.shrink(new_size); break;
        case node_kind::binary: m_binary.shrink(new_size); break;
        case node_kind::ternary: m_ternary.shrink(new_size); break;
        case node_kind::variadic: m_variadic.shrink(new_size); break;
        default: UNREACHABLE();
        }
    }

    func_decl*& declaration(unsigned index) {
        unsigned r = row(index);
        switch (kind(index)) {
        case node_kind::nullary: return m_nullary[r].decl;
        case node_kind::unary: return m_unary[r].decl;
        case node_kind::binary: return m_binary[r].decl;
        case node_kind::ternary: return m_ternary[r].decl;
        case node_kind::variadic: return m_variadic[r].decl;
        default: throw std::invalid_argument("arena node is not an application");
        }
    }

    func_decl* declaration(unsigned index) const { return const_cast<arena_table*>(this)->declaration(index); }

    // The row's declaration, or null for variables and quantifiers. Unchecked index.
    func_decl* app_decl(unsigned index) const {
        unsigned r = row(index);
        switch (kind(index)) {
        case node_kind::nullary: return m_nullary[r].decl;
        case node_kind::unary: return m_unary[r].decl;
        case node_kind::binary: return m_binary[r].decl;
        case node_kind::ternary: return m_ternary[r].decl;
        case node_kind::variadic: return m_variadic[r].decl;
        default: return nullptr;
        }
    }

    // A row's declaration (null for variables and quantifiers), depth and argument slots,
    // read with one dispatch on its kind. Unchecked index.
    struct row_shape { func_decl* decl; unsigned depth, num_args; argument const* args; };
    row_shape shape(unsigned index) const {
        unsigned r = row(index);
        switch (kind(index)) {
        case node_kind::var: return {nullptr, m_variables[r].depth, 0, nullptr};
        case node_kind::quantifier: {
            auto const& q = m_quantifiers[r];
            return {nullptr, q.depth, q.args.size(), q.args.data()};
        }
        case node_kind::nullary: return {m_nullary[r].decl, m_nullary[r].depth, 0, nullptr};
        case node_kind::unary: return {m_unary[r].decl, m_unary[r].depth, 1, m_unary[r].args.data()};
        case node_kind::binary: return {m_binary[r].decl, m_binary[r].depth, 2, m_binary[r].args.data()};
        case node_kind::ternary: return {m_ternary[r].decl, m_ternary[r].depth, 3, m_ternary[r].args.data()};
        case node_kind::variadic: {
            auto const& v = m_variadic[r];
            return {v.decl, v.depth, v.args.size(), v.args.data()};
        }
        default: throw std::invalid_argument("invalid arena node kind");
        }
    }

    sort* sort_of(unsigned index) const {
        switch (kind(index)) {
        case node_kind::var: return variable_at(index).s;
        case node_kind::quantifier: return quantifier_at(index).q->get_sort();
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
        case node_kind::quantifier: return quantifier_at(index).args.size();
        case node_kind::variadic: return m_variadic[row(index)].args.size();
        default: throw std::invalid_argument("invalid arena node kind");
        }
    }

    argument& slot(use_id u) {
        unsigned r = row(u.node_index);
        switch (kind(u.node_index)) {
        case node_kind::unary: return m_unary[r].args[u.argument_index];
        case node_kind::binary: return m_binary[r].args[u.argument_index];
        case node_kind::ternary: return m_ternary[r].args[u.argument_index];
        case node_kind::quantifier: return m_quantifiers[r].args[u.argument_index];
        case node_kind::variadic: return m_variadic[r].args[u.argument_index];
        default: throw std::invalid_argument("arena node has no arguments");
        }
    }

    argument const& slot(use_id u) const { return const_cast<arena_table*>(this)->slot(u); }

private:
    void link(use_id u) {
        auto& a = slot(u);
        unsigned target = a.child.index;
        use_id head = first_use(target);
        a.prev = {};
        a.next = head;
        if (head.valid()) slot(head).prev = u;
        first_use(target) = u;
    }

    void unlink(use_id u) {
        auto& a = slot(u);
        if (a.prev.valid()) slot(a.prev).next = a.next;
        else first_use(a.child.index) = a.next;
        if (a.next.valid()) slot(a.next).prev = a.prev;
        a.prev = {};
        a.next = {};
    }
};

}
