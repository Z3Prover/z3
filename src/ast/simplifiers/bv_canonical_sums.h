/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    bv_canonical_sums.h

Abstract:

    Simplifier that writes linear bit-vector sums in one canonical form and
    balances linear equalities, so that the same linear form, up to sign and
    constant offset, is bit-blasted into the same adder.

    A sum is a term with a bvadd or bvsub, built from those, bvneg, bvnot,
    (bvmul k t) and low extracts of sums (also through a zero extension).
    (bvmul k t) is the leaf t with coefficient k, or the negation of t if t
    is a sum and k = -1; other multiples of sums are leaves, not distributed.
    A lone bvnot, bvneg or (bvmul k t) on a leaf is not a sum and stays as it
    is, so purely bitwise terms and equalities are not turned into adders.
    Its leaves are the other terms; a leaf x, its zero
    extension and its low extract have the same base x. A sum of width w is
    the linear form c + sum_i k_i * zext_w(b_i[e_i-1:0]) modulo 2^w, with the
    coefficients k_i split into a positive multiset P and a negative one N
    (k > 2^(w-1); k is then written as 2^w - k). It is written as

        P                                 if N is empty and c = 0
        (bvadd P c)                       if N is empty
        (bvadd (bvadd P (bvnot N)) c+1)   otherwise; without P if P is empty,
                                          without c+1 if it is 0

    where P and N are n-ary bvadd terms of the leaves ordered by the id of
    their base, then by e_i, so a later max-bv-sharing decides their
    association, and the constant comes last; a leaf with coefficient k other
    than 1 is (bvmul k leaf). k and 2^w - k give the same leaf term, so equal
    forms up to sign share the chains of P and N.

    Cost: the form of a sum copies the forms of the sums it contains, so a
    running sum s_i = s_{i-1} + a_i whose every s_i is used outside a sum is
    quadratic in time, memory and output size (each s_i is written flat). The output has no bvsub and no bvneg:
    the bit-blaster hands those to a rewriter that distributes the negation.

    An equality with a sum side, a = b, is balanced: with P and N the
    positive and negative leaves of a - b and c its constant, oriented so that
    P has at least as many leaves as N (ties broken by the first leaf),

        P = -c                  if N is empty
        (bvadd P c) = N         otherwise, c omitted if 0

    Each assertion is replaced by an equivalent one: no variable is eliminated
    and no model conversion is needed. 1-bit terms are not sums. A sum that
    reduces to a leaf or a constant is written as that leaf or constant.

    Size guard (parameter size_guard, on by default). The canonical form can
    also cost gates: a sum used at several places is written flat at each of
    them, and a negated leaf shared by several differences is negated in each
    of them. The rewrite is kept only if it shrinks the shared circuit, as in
    Bitwuzla's normalize pass (AigScore), and it is decided once for the whole
    goal: all assertions are rewritten, or none.

    The circuit compared is that of the assertions with a root (a sum or a
    balanced equality the rewrite visits), before and after the rewrite, cut
    down to the part the rewrite changes: the linear part of the roots (the
    nodes with a form, down to the leaves of the forms), their replacements,
    and the context above the roots up to the assertion as long as its
    operators are cheap to blast (Boolean connectives, comparisons, bitwise
    operators, extracts and concatenations, shifts by constants). The context
    matters: it tells which bits of a sum are used and which are compared with
    constants, and blasted alone the sums count gates the bit-blaster never
    builds. Every other term is a leaf: a fresh constant, the same one for the
    term and its rewrite. A context operator that is not cheap (a multiplier,
    a division, an uninterpreted function) is cut: it is a leaf too, and its
    arguments are outputs, all bits used.

    Each side is run through max-bv-sharing, as the preamble does after this
    step, and blasted by the bit-blaster of the QF_BV tactic, whose terms are
    hash-consed; the cost of a side is its number of distinct gates: Boolean
    terms with arguments, other than negations, reachable from the outputs.
    Counting distinct bit-level gates sees what the bit-blaster shares, also
    across widths, which a count of word-level adders does not. The rewrite
    is kept if after < before.

    The guard works on a copy of the assertions with a root in a private
    ast_manager (no trace stream) and rewrites them there, with the leaves
    ordered by the ids of the originals. The manager of the assertions is not
    changed: no term is created in it and its resource counter does not
    move, so the ids later steps order by are those of a run without the
    step if the rewrite is rejected, and of a run without the guard if it is
    accepted (the rewrite is then done again in the manager of the
    assertions). The copy gets the resource budget the assertions' manager
    has left; if it runs out, the goal is left unchanged (counted in
    bv-canonical-guard-limit), unless the assertions' manager itself is
    cancelled.

    The guard costs about one blast of the circuit per side. Its bits are
    bounded by size_guard_max_bits: each word-level node of either side counts
    its width (1 for a Boolean), a multiplication by a constant the square of
    its width. Above the bound the goal is left unchanged, without blasting.
    The bits of the before side are counted first in the assertions' manager,
    without creating terms, so a goal over the bound is not copied either.
    Each decision is counted in the statistics bv-canonical-guard-accept,
    -reject and -over-cap, with the gates and bits, and shown at verbosity 2.

--*/
#pragma once

#include "ast/simplifiers/dependent_expr_state.h"
#include "util/params.h"

namespace bv {

    class canonical_sums : public dependent_expr_simplifier {
        struct imp;
        enum class decision { unchanged, accept, reject, over_cap, unexpected };

        bool                 m_guard = true;
        unsigned             m_guard_max_bits = default_guard_max_bits;
        unsigned             m_num_sums = 0;
        unsigned             m_num_eqs = 0;
        unsigned             m_num_accept = 0;
        unsigned             m_num_reject = 0;
        unsigned             m_num_over_cap = 0;
        unsigned             m_num_limit = 0;       // the guard ran out of the resource limit
        unsigned             m_num_unexpected = 0;  // the rewrite had a term the guard does not know
        unsigned             m_gates_before = 0;
        unsigned             m_gates_after = 0;
        unsigned             m_guard_bits = 0;

        decision measure(expr_ref_vector const& fmls);
        void rewrite_all();

    public:
        static constexpr unsigned default_guard_max_bits = 1000000;

        canonical_sums(ast_manager& m, params_ref const& p, dependent_expr_state& fmls) :
            dependent_expr_simplifier(m, fmls) {
            updt_params(p);
        }

        char const* name() const override { return "bv-canonical-sums"; }

        void reduce() override;

        void updt_params(params_ref const& p) override;

        void collect_param_descrs(param_descrs& r) override;

        void collect_statistics(statistics& st) const override;

        void reset_statistics() override;
    };
}
