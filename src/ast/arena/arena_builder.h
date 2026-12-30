/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena/rewrite_arena.h"
#include "ast/arith_decl_plugin.h"
#include "ast/bv_decl_plugin.h"
#include "ast/rewriter/rewriter_types.h"
#include "util/buffer.h"
#include "util/lbool.h"
#include "util/map.h"
#include "util/obj_hashtable.h"
#include "util/params.h"
#include "params/arena_params.hpp"
#include "ast/arena/arena_node_set.h"
#include <initializer_list>
#include <unordered_map>

namespace arena {

using node_id = rewrite_arena::node_id;

// Arena-backed views survive allocation, not replacement or rollback.
// Contiguous sources, including initializer lists, must outlive the view.
class argument_view {
    rewrite_arena const* m_arena = nullptr;
    node_id m_parent;
    node_id const* m_data = nullptr;
    unsigned m_size = 0;
    unsigned m_offset = 0;
public:
    argument_view() = default;
    argument_view(unsigned size, node_id const* data): m_data(data), m_size(size) {}
    argument_view(std::initializer_list<node_id> args): argument_view(static_cast<unsigned>(args.size()), args.begin()) {}
    argument_view(vector<node_id> const& args): argument_view(args.size(), args.data()) {}
    template<bool D, unsigned N>
    argument_view(buffer<node_id, D, N> const& args): argument_view(args.size(), args.data()) {}
    argument_view(rewrite_arena const& arena, node_id parent):
        m_arena(&arena), m_parent(arena.find(parent)), m_size(arena.num_args(m_parent)) {}
    unsigned size() const { return m_size; }
    bool empty() const { return m_size == 0; }
    bool contiguous() const { return m_arena == nullptr; }
    node_id const* data() const { SASSERT(contiguous()); return m_data; }
    node_id operator[](unsigned i) const {
        SASSERT(i < m_size);
        return m_arena ? m_arena->arg(m_parent, m_offset + i) : m_data[i];
    }
    node_id back() const { return (*this)[m_size - 1]; }
    argument_view subview(unsigned offset, unsigned count) const {
        SASSERT(offset <= m_size && count <= m_size - offset);
        auto result = *this;
        if (m_arena) result.m_offset += offset;
        else if (offset) result.m_data += offset;
        result.m_size = count;
        return result;
    }
    class iterator {
        argument_view const* m_view;
        unsigned m_index;
    public:
        iterator(argument_view const* view, unsigned index): m_view(view), m_index(index) {}
        node_id operator*() const { return (*m_view)[m_index]; }
        iterator& operator++() { ++m_index; return *this; }
        bool operator!=(iterator const& other) const { return m_index != other.m_index; }
    };
    iterator begin() const { return iterator(this, 0); }
    iterator end() const { return iterator(this, m_size); }
};

class rewrite_builder {
    bool m_dag_aware = true;
    node_set const* m_shared = nullptr;
    family_id m_datatype_family, m_seq_family, m_finite_set_family, m_array_family;
    // Parameter-free declarations by family, kind and domain sorts, see mk_decl.
    // Domains longer than max_sorts are cached only when all their sorts are equal.
    // Keys compare sort pointers, so the key sorts are pinned with the declarations.
    struct decl_cache {
        static constexpr unsigned capacity = 1024, max_sorts = 4;
        struct entry {
            func_decl* decl = nullptr;
            family_id family = null_family_id;
            decl_kind kind = 0;
            unsigned arity = 0;
            sort* sorts[max_sorts] = {};
        };
        entry entries[capacity];
        func_decl_ref_vector pins;
        sort_ref_vector sort_pins;
        obj_hashtable<func_decl> pinned;
        obj_hashtable<sort> pinned_sorts;
        // Small Int/Real numeral declarations (value + small_numeral, is_int), see number().
        static constexpr int small_numeral = 16;
        func_decl* numerals[2 * small_numeral + 1][2] = {};
        // Bit-vector numeral declarations keyed by (width << 32 | value) for values below 2^32.
        u64_map<func_decl*> bv_numerals;
        explicit decl_cache(ast_manager& m): pins(m), sort_pins(m) {}
    };
    scoped_ptr<decl_cache> m_decls;
    func_decl* mk_decl(family_id family, decl_kind kind, unsigned arity, sort* const* domain);
public:
    rewrite_arena& a;
    ast_manager& m;
    arith_util arith;
    bv_util bv;

    explicit rewrite_builder(rewrite_arena& arena, params_ref const& params = params_ref()):
        a(arena), m(arena.manager()), arith(m), bv(m) {
        m_datatype_family = m.mk_family_id("datatype");
        m_seq_family = m.mk_family_id("seq");
        m_finite_set_family = m.mk_family_id("finite_set");
        m_array_family = m.mk_family_id("array");
        updt_params(params);
    }
    void updt_params(params_ref const& params) {
        arena_params p(params);
        m_dag_aware = p.dag_aware();
    }
    bool can_flatten(node_id n) const {
        return !m_dag_aware || (a.query_uses(n) <= 1 && (!m_shared || !m_shared->contains(a.find(n))));
    }
    node_set const* exchange_shared(node_set const* shared) {
        auto* old = m_shared; m_shared = shared; return old;
    }
    node_id mk_app(func_decl* decl, argument_view args);
    // Hash-consed construction. A signature match may already be rewritten, and arena
    // accessors read it as its result. Without proofs that reuses the normalized term;
    // proof steps name the constructed term, so with proofs only unrewritten rows are reused.
    node_id mk_shared_app(func_decl* decl, unsigned count, node_id const* args) {
        return m.proofs_enabled() ? a.mk_current_app(decl, count, args) : a.mk_shared_app(decl, count, args);
    }
    node_id mk_var(unsigned index, sort* s) {
        return m.proofs_enabled() ? a.mk_current_var(index, s) : a.mk_shared_var(index, s);
    }
    argument_view args_view(node_id n) const { return argument_view(a, n); }
    vector<node_id> copy_args(node_id n) const;
    bool is(node_id n, family_id family, decl_kind kind) const {
        auto* d = a.app_decl(n);
        return d && d->get_family_id() == family && d->get_decl_kind() == kind;
    }
    bool is_basic(node_id n, decl_kind kind) const { return is(n, m.get_basic_family_id(), kind); }
    bool is_arith(node_id n, decl_kind kind) const { return is(n, arith.get_family_id(), kind); }
    bool is_bv(node_id n, decl_kind kind) const { return is(n, bv.get_family_id(), kind); }
    bool is_true(node_id n) const { return is_basic(n, OP_TRUE); }
    bool is_false(node_id n) const { return is_basic(n, OP_FALSE); }
    bool is_bool(node_id n) const { return a.get_sort(n) == m.mk_bool_sort(); }
    bool numeral(node_id n, rational& value) const;
    bool bv_numeral(node_id n, rational& value) const;
    bool equal(node_id x, node_id y) const { return equal(x, y, UINT_MAX); }
    // Conservative: false once more than max_pairs distinct node pairs would be compared.
    bool equal(node_id x, node_id y, unsigned max_pairs) const { return try_equal(x, y, max_pairs) == l_true; }
    // l_undef once more than max_pairs distinct node pairs would be compared.
    lbool try_equal(node_id x, node_id y, unsigned max_pairs) const;
    // False includes symbolic pairs whose disequality is not established.
    bool distinct(node_id x, node_id y) const;
    int compare(node_id x, node_id y) const;
    // Orders like std::sort with compare, reading each element's row only once.
    void sort_nodes(unsigned size, node_id* nodes) const;
    template<typename V> void sort_nodes(V& nodes) const { sort_nodes(nodes.size(), nodes.data()); }
    node_id mk(family_id family, decl_kind kind, argument_view args,
               unsigned num_params = 0, parameter const* params = nullptr, sort* range = nullptr);
    node_id mk_basic(decl_kind kind, argument_view args) { return mk(m.get_basic_family_id(), kind, args); }
    // Parameter-free mk that returns original's representative when it already is that
    // application, skipping the declaration lookup and hash-consing of an unchanged term.
    node_id mk_like(node_id original, family_id family, decl_kind kind, argument_view args);
    node_id mk_arith(decl_kind kind, argument_view args) { return mk(arith.get_family_id(), kind, args); }
    node_id mk_bv(decl_kind kind, argument_view args, unsigned num_params = 0, parameter const* params = nullptr) {
        return mk(bv.get_family_id(), kind, args, num_params, params);
    }
    node_id boolean(bool value) { return mk_basic(value ? OP_TRUE : OP_FALSE, {}); }
    node_id number(rational const& value, sort* s);
    node_id bv_number(rational const& value, unsigned width);
    node_id negate(node_id n);
};

// Representatives are compared by hash-consed identity, like the legacy rewriter's
// pointer comparisons; small sets also compare leaves structurally. Small sets live in
// an inline buffer and wide sets in an identity map allocated on demand, so that a
// junction does not allocate. Valid across allocations, but not replacement or rollback.
class identity_index {
    static constexpr unsigned structural_limit = 8;
    static constexpr unsigned structural_pairs = 2;
    rewrite_builder& b;
    sbuffer<node_id, structural_limit> m_small;
    scoped_ptr<u_map<bool>> m_ids_ptr;
    u_map<bool>& ids() { if (!m_ids_ptr) m_ids_ptr = alloc(u_map<bool>); return *m_ids_ptr; }
    bool wide() const { return m_small.size() >= structural_limit; }
public:
    explicit identity_index(rewrite_builder& b): b(b) {}
    bool contains(node_id n) const;
    bool insert(node_id n);
};

// Valid across allocations, but not replacement or rollback.
// Hashes cover only the top max_depth levels and the first max_fanout children of
// each node, so equal terms share a bucket while hashing stays independent of cone
// size and operand count; `equal` confirms matches.
class structural_index {
    static constexpr unsigned max_depth = 4;
    static constexpr unsigned max_fanout = 4;
    rewrite_builder& b;
    u64_map<uint64_t> m_hashes;
    u64_map<uint64_t> m_full;
    std::unordered_map<uint64_t, vector<node_id>> m_buckets;
    uint64_t hash(node_id n, unsigned depth);
public:
    explicit structural_index(rewrite_builder& b): b(b) {}
    uint64_t hash(node_id n);
    // Memoized hash of n's whole cone; structurally equal terms hash alike.
    uint64_t full_hash(node_id n);
    // Bucket mates can agree on the bounded hash yet differ deep in their cones. A
    // memoized hash of the whole cone rejects most of them once per node instead of
    // one `equal` walk per candidate pair; equal terms always pass.
    bool may_equal(node_id x, node_id y);
    bool contains(node_id n);
    bool insert(node_id n);
};

}
