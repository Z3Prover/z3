/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#pragma once

#include "ast/arena/rewrite_arena.h"
#include "ast/arith_decl_plugin.h"
#include "ast/bv_decl_plugin.h"
#include "ast/rewriter/rewriter_types.h"

namespace arena {

using node_id = rewrite_arena::node_id;

class rewrite_builder {
    node_id mk_core(bool shared, family_id family, decl_kind kind, vector<node_id> const& args,
                    unsigned num_params, parameter const* params, sort* range);
public:
    rewrite_arena& a;
    ast_manager& m;
    arith_util arith;
    bv_util bv;

    explicit rewrite_builder(rewrite_arena& arena): a(arena), m(arena.manager()), arith(m), bv(m) {}
    vector<node_id> args(node_id n) const;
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
    int compare(node_id x, node_id y) const;
    node_id mk(family_id family, decl_kind kind, vector<node_id> const& args,
               unsigned num_params = 0, parameter const* params = nullptr, sort* range = nullptr);
    node_id mk_shared(family_id family, decl_kind kind, vector<node_id> const& args,
                      unsigned num_params = 0, parameter const* params = nullptr, sort* range = nullptr);
    node_id mk_basic(decl_kind kind, vector<node_id> const& args) { return mk(m.get_basic_family_id(), kind, args); }
    node_id mk_arith(decl_kind kind, vector<node_id> const& args) { return mk(arith.get_family_id(), kind, args); }
    node_id mk_bv(decl_kind kind, vector<node_id> const& args, unsigned num_params = 0, parameter const* params = nullptr) {
        return mk(bv.get_family_id(), kind, args, num_params, params);
    }
    node_id boolean(bool value) { return mk_basic(value ? OP_TRUE : OP_FALSE, {}); }
    node_id number(rational const& value, sort* s);
    node_id bv_number(rational const& value, unsigned width);
    node_id negate(node_id n);
};

}
