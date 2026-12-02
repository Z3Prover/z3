/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_range_collapse.h

Abstract:

    Recognize regexes that are boolean combinations of character-class
    primitives (re.empty, re.full_char, re.range with concrete chars,
    one-character str.to_re literals, and re.union/inter/diff over
    translatable arguments), and materialize a seq::range_predicate
    back into a canonical regex AST.

    Together with seq_rewriter integration, this lets any boolean
    combination of character-class regexes collapse to a canonical
    multi-range form, so that equivalent character classes share AST
    identity, and downstream consumers (derivative, OneStep, caching)
    can short-circuit them as pure range predicates.

Authors:

    Margus Veanes (veanes) 2026

--*/
#pragma once

#include "ast/rewriter/seq_range_predicate.h"
#include "ast/rewriter/seq_rewriter.h"
#include "ast/seq_decl_plugin.h"

namespace seq {

    /**
     * Convert a Boolean guard over the single character variable v0 = (:var 0) -- a
     * derivative cofactor path condition -- into the range_predicate of the characters
     * satisfying it.  Recognizes {true, false, =, char.<=, and, or, not} over v0 and
     * concrete characters; returns false (out untouched) on anything else.
     */
    bool guard_to_range_predicate(seq_util& u, expr* v0, expr* guard, range_predicate& out);

    /**
     * If r is a boolean combination of character-class regex primitives
     * over the unsigned character domain [0, max_char], compute the
     * equivalent range_predicate and return true. Otherwise return false
     * with out untouched.
     *
     * Recognized fragment (all character-class-preserving operations):
     *   re.empty                              -> empty
     *   re.full_char_set                      -> top
     *   re.range "c_lo" "c_hi"  (concrete)    -> [c_lo, c_hi]
     *   str.to_re "c"           (one char)    -> {c}
     *   re.union r1 r2                        -> p1 | p2
     *   re.intersection r1 r2                 -> p1 & p2
     *   re.diff r1 r2                         -> p1 - p2
     *   re.of_pred (lambda over a guard)      -> characters satisfying it
     *
     * More generally, an re.intersection whose conjuncts, collected along
     * nested intersections, are classes A1..Am with m >= 1 and complements
     * (re.complement Bj) of classes B1..Bn is the class
     *   (A1 & ... & Am) - (B1 | ... | Bn).
     *
     * Notably re.complement is NOT recognized on its own: it is a
     * SEQUENCE-level complement (over all of Σ*), not a character-class
     * complement, so collapsing it would change semantics whenever the
     * result is used in any non-character-class context.  Only its
     * intersection with a class is a class, as above.  Sequence-level
     * rewrites for re.complement (double-comp, deMorgan, etc.) are handled
     * directly in seq_rewriter::mk_re_complement.
     *
     * Only classes of bounded size are converted: a term that is too deep
     * or has too many nodes is rejected, so that the conversions that
     * seq_rewriter attempts on every union and intersection stay cheap
     * (see max_class_depth in the implementation).  A union tree is
     * converted in O(n log n) for n ranges.
     */
    bool regex_to_range_predicate(seq_util& u, expr* r, range_predicate& out);

    /**
     * regex_to_range_predicate on (re.intersection a b), without building
     * the term.  seq_rewriter uses it to collapse every intersection that
     * regex_to_range_predicate recognizes, so that rewritten terms agree
     * with the canonical classes computed from the same terms elsewhere.
     */
    bool regex_inter_to_range_predicate(seq_util& u, expr* a, expr* b, range_predicate& out);

    /**
     * Canonical materialization of p as a regex AST over the given
     * sequence sort. Two range_predicates with equal canonical
     * representations produce structurally identical regex ASTs:
     *
     *   empty                  -> re.empty
     *   top                    -> re.full_char_set
     *   singleton {c}          -> str.to_re "c"
     *   single range [lo, hi]  -> re.range "lo" "hi"
     *   multiple ranges        -> right-associated re.union of the
     *                              materialized ranges, ordered by
     *                              expression id (the order that
     *                              seq_rewriter::merge_regex_sets expects).
     */
    expr_ref range_predicate_to_regex(seq_util& u, range_predicate const& p, sort* seq_sort);

    /**
     * Given the range_predicate p of (re.union a b), return true if
     * (re.union a b) is the regex that range_predicate_to_regex
     * materializes for p.  The check builds no terms.  seq_rewriter uses
     * it to keep a class that is already canonical: rewriting a class
     * with n ranges visits its n nested unions, and materializing the
     * class again at each of them builds O(n^2) terms.
     */
    bool is_materialized_union(seq_util& u, expr* a, expr* b, range_predicate const& p);

    /**
    * Unfolds and then folds the given regex expression.
    * Unfolding, produces the symbolic derivative which is an expression with a free variable var 0
    * of the character sort.
     * Folding produces a regex expression that is equivalent to the original one.
     * It is obtained by taking the cofactors of the unfold, and producing a range predicate
     * from the conditions with var 0.
     * Formally:
     * cofactors F_i[var 0], r_i            <- unfold(r)
     * of_pred(\lambda ch . F_i[ch]) . r_i  <- fold(F_i[var 0], r_i)
     * union_i of_pred(\ ch. F_i[ch]) . r_i <- fold(unfold(r))
    */
    expr_ref unfold_fold(seq_rewriter &rw, expr *r);

}
