/*++
Copyright (c) 2026 Microsoft Corporation

Native theory witnesses for operations absent from the SMT-LIB vocabulary.
The caller runs reg_decl_plugins before dispatching and retains the returned
terms in expr_refs while rewriting/extracting their actual proofs.
--*/
#pragma once

#include "ast/bv_decl_plugin.h"
#include "ast/dl_decl_plugin.h"
#include "ast/fpa_decl_plugin.h"

inline bool arena_theory_fixture(unsigned row, ast_manager& m,
                                 expr_ref& source, expr_ref& expected) {
    if (row == 1036) {
        // Native OP_FPA_BV2RM(#b001) = roundNearestTiesToAway.
        // The input is exactly three bits, as required by the decl plugin.
        fpa_util fp(m);
        bv_util bv(m);
        expr_ref bits(bv.mk_numeral(rational(1), 3), m);
        source = fp.mk_bv2rm(bits);
        expected = fp.mk_round_nearest_ties_to_away();
        return true;
    }
    if (row == 1043) {
        // bvwrap(fp(b[6:6], b[5:3], b[2:0])) = b, for b : BV7.
        // The constructor has FP(3,4) sort; all extracts share one source and
        // their total width 1+3+3 equals both ebits+sbits and b's width.
        // This is the bit-preserving internal wrapper, NOT fp.to_ieee_bv:
        // the latter has unspecified behavior on NaNs and cannot replace it.
        fpa_util fp(m);
        bv_util bv(m);
        sort_ref bits_sort(bv.mk_sort(7), m);
        expr_ref bits(m.mk_const(symbol("theory_bits"), bits_sort), m);
        expr_ref sign(bv.mk_extract(6, 6, bits), m);
        expr_ref exponent(bv.mk_extract(5, 3, bits), m);
        expr_ref significand(bv.mk_extract(2, 0, bits), m);
        expr_ref packed(fp.mk_fp(sign, exponent, significand), m);
        source = m.mk_app(fp.get_family_id(), OP_FPA_BVWRAP, packed.get());
        expected = bits;
        return true;
    }
    if (row < 1124 || row > 1126)
        return false;

    // reg_decl_plugins normally installs this already.  Register defensively
    // for other native fixture callers, before creating any DL sorts or terms.
    auto fid = m.mk_family_id("datalog_relation");
    if (!m.get_plugin(fid))
        m.register_plugin(symbol("datalog_relation"), alloc(datalog::dl_decl_plugin));
    datalog::dl_decl_util dl(m);
    sort_ref domain(dl.mk_sort(symbol("TheoryDomain"), 4), m);
    if (row == 1124) {
        // Literal finite-domain ordering: 1 < 2 in a four-element domain.
        expr_ref one(dl.mk_numeral(1, domain), m);
        expr_ref two(dl.mk_numeral(2, domain), m);
        source = dl.mk_lt(one, two);
        expected = m.mk_true();
        return true;
    }
    expr_ref x(m.mk_const(symbol("theory_fd_x"), domain), m);
    if (row == 1125) {
        // Symbolic finite-domain irreflexivity: x < x = false.
        source = dl.mk_lt(x, x);
        expected = m.mk_false();
        return true;
    }
    // Arena-only schema: 0 < x = not(0 = x).  Legacy's implementation
    // inspects the other operand for zero and does not implement this guard.
    expr_ref zero(dl.mk_numeral(0, domain), m);
    expr_ref equality(m.mk_eq(zero, x), m);
    source = dl.mk_lt(zero, x);
    expected = m.mk_not(equality);
    return true;
}
