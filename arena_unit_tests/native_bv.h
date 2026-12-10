/*++
Copyright (c) 2026 Microsoft Corporation

Native-only, well-sorted BV-family fixture constructors.
--*/
#pragma once

#include "ast/ast.h"
#include "ast/bv_decl_plugin.h"

// source and expected are pinned by the caller's expr_refs.  Use the actual
// BV declaration plugin: declaring Boolean functions named carry/xor3 would
// instead construct uninterpreted functions and would not exercise these rules.
inline bool arena_bv_fixture(unsigned row, ast_manager& m,
                             expr_ref& source, expr_ref& expected) {
    if (row != 486 && row != 487)
        return false;

    bv_util bv(m);
    expr_ref p(m.mk_const("p", m.mk_bool_sort()), m);
    expr_ref q(m.mk_const("q", m.mk_bool_sort()), m);
    expr_ref c(m.mk_const("c", m.mk_bool_sort()), m);

    if (row == 486) {
        // carry(p,q,c) = (p AND q) OR (p AND c) OR (q AND c).
        source = m.mk_app(bv.get_family_id(), OP_CARRY, p, q, c);
        expr_ref pq(m.mk_and(p, q), m);
        expr_ref pc(m.mk_and(p, c), m);
        expr_ref qc(m.mk_and(q, c), m);
        expected = m.mk_or(pq, pc, qc);
    }
    else {
        // xor3(p,q,c) = (p XOR q) XOR c; preserve the binary left fold.
        source = m.mk_app(bv.get_family_id(), OP_XOR3, p, q, c);
        expr_ref pq(m.mk_xor(p, q), m);
        expected = m.mk_xor(pq, c);
    }
    return true;
}

// Rows 288/296 (unary/n-ary SUB) and 340 (n-ary NAND/NOR) cannot
// be added here as well-sorted ASTs using the real BV plugin declarations:
// all three declarations are fixed binary and non-associative.  Both plugin
// mk_func_decl and ast_manager::mk_app reject those arities, and the arena
// independently enforces the declared arity.  A hand-made family-tagged
// declaration or unchecked malformed application would bypass that contract.
