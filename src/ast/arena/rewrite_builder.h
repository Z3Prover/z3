/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena/rewrite_arena.h"
#include "ast/arith_decl_plugin.h"
#include "ast/bv_decl_plugin.h"
#include "ast/rewriter/rewriter_types.h"
#include "util/buffer.h"
#include "util/params.h"
#include "params/arena_params.hpp"
#include "ast/arena/node_set.h"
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
    bool m_hash_consing = false;
    bool m_dag_aware = true;
    node_set const* m_shared = nullptr;
    node_id mk_core(bool shared, family_id family, decl_kind kind, argument_view args,
                    unsigned num_params, parameter const* params, sort* range);
public:
    rewrite_arena& a;
    ast_manager& m;
    arith_util arith;
    bv_util bv;

    explicit rewrite_builder(rewrite_arena& arena, params_ref const& params = params_ref()):
        a(arena), m(arena.manager()), arith(m), bv(m) { updt_params(params); }
    void updt_params(params_ref const& params) {
        arena_params p(params);
        m_hash_consing = p.hash_consing();
        m_dag_aware = p.dag_aware();
    }
    bool can_flatten(node_id n) const {
        return !m_dag_aware || (a.query_uses(n) <= 1 && (!m_shared || !m_shared->contains(a.find(n))));
    }
    node_set const* exchange_shared(node_set const* shared) {
        auto* old = m_shared; m_shared = shared; return old;
    }
    node_id mk_app(func_decl* decl, argument_view args);
    node_id mk_var(unsigned index, sort* s) {
        return m_hash_consing ? a.mk_shared_var(index, s) : a.mk_var(index, s);
    }
    argument_view args_view(node_id n) const { return argument_view(a, n); }
    vector<node_id> copy_args(node_id n) const;
    bool is(node_id n, family_id family, decl_kind kind) const;
    bool is_basic(node_id n, decl_kind kind) const { return is(n, m.get_basic_family_id(), kind); }
    bool is_arith(node_id n, decl_kind kind) const { return is(n, arith.get_family_id(), kind); }
    bool is_bv(node_id n, decl_kind kind) const { return is(n, bv.get_family_id(), kind); }
    bool is_true(node_id n) const { return is_basic(n, OP_TRUE); }
    bool is_false(node_id n) const { return is_basic(n, OP_FALSE); }
    bool is_bool(node_id n) const { return a.get_sort(n) == m.mk_bool_sort(); }
    bool numeral(node_id n, rational& value) const;
    bool bv_numeral(node_id n, rational& value) const;
    bool equal(node_id x, node_id y) const;
    // False includes symbolic pairs whose disequality is not established.
    bool distinct(node_id x, node_id y) const;
    int compare(node_id x, node_id y) const;
    node_id mk(family_id family, decl_kind kind, argument_view args,
               unsigned num_params = 0, parameter const* params = nullptr, sort* range = nullptr);
    node_id mk_shared(family_id family, decl_kind kind, argument_view args,
                      unsigned num_params = 0, parameter const* params = nullptr, sort* range = nullptr);
    node_id mk_basic(decl_kind kind, argument_view args) { return mk(m.get_basic_family_id(), kind, args); }
    node_id mk_arith(decl_kind kind, argument_view args) { return mk(arith.get_family_id(), kind, args); }
    node_id mk_bv(decl_kind kind, argument_view args, unsigned num_params = 0, parameter const* params = nullptr) {
        return mk(bv.get_family_id(), kind, args, num_params, params);
    }
    node_id boolean(bool value) { return mk_basic(value ? OP_TRUE : OP_FALSE, {}); }
    node_id number(rational const& value, sort* s);
    node_id bv_number(rational const& value, unsigned width);
    node_id negate(node_id n);
};

// Valid across allocations, but not replacement or rollback.
class structural_index {
    rewrite_builder& b;
    std::unordered_map<unsigned, uint64_t> m_hashes;
    std::unordered_map<uint64_t, vector<node_id>> m_buckets;
public:
    explicit structural_index(rewrite_builder& b): b(b) {}
    uint64_t hash(node_id n);
    bool contains(node_id n);
    bool insert(node_id n);
};

}
