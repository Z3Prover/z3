/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    bv_canonical_sums_tactic.h

Abstract:

    Tactic wrapper around the bv::canonical_sums simplifier. It writes linear
    bit-vector sums in a canonical form and balances linear equalities. See
    ast/simplifiers/bv_canonical_sums.h for details.

Tactic Documentation

## Tactic bv-canonical-sums

### Short Description

Write linear bit-vector sums in a canonical form and balance linear equalities,
so that equal linear forms up to sign and constant share one adder after bit-blasting.

### Long Description

A sum is a term with a `bvadd` or `bvsub`, built from those, `bvneg`, `bvnot` and
multiplication by a constant `k` (read as coefficient `k` on a leaf; a multiple of a
sum other than -1 is a leaf). It is written as `(bvadd (bvadd P (bvnot N)) c+1)`,
or `(bvadd P c)` if it has no negative leaves: `P` and `N` are n-ary sums of the
leaves with positive and negative coefficients, `(bvmul k leaf)` for a coefficient
`k` other than 1, ordered by their base term (a term, its zero extension and its
low extract have the same base), and the constant comes last. An equality with a
sum side is written as `(= (bvadd P c) N)` with `P` the larger side, or `(= P -c)`.
Sums have no `bvsub` and no `bvneg`. A lone `bvnot`, `bvneg` or `bvmul` on a leaf
is not a sum and stays as it is. Each assertion is replaced by an equivalent one;
no variable is eliminated. Run `max-bv-sharing` afterwards to associate the n-ary
sums.

The rewrite is kept only if it shrinks the bit-blasted circuit (parameter
`size_guard`, on by default): the assertions with a sum or a balanced equality,
cut down to the sums, their leaves (as fresh constants) and the cheap context
above them, are associated by `max-bv-sharing` and bit-blasted before and after
the rewrite, and the rewrite is kept for the whole goal if it has fewer distinct
gates. If the guard would blast more than `size_guard_max_bits` bits, the goal is
left unchanged.

### Example

```z3
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(declare-const z (_ BitVec 8))
(assert (= (bvsub (bvadd x y) z) #x05))
(assert (bvult (bvsub #x10 (bvadd x y)) z))
(apply (using-params bv-canonical-sums :size_guard false))
```

--*/
#pragma once

#include "util/params.h"
#include "tactic/tactic.h"
#include "tactic/dependent_expr_state_tactic.h"
#include "ast/simplifiers/bv_canonical_sums.h"
#include "ast/simplifiers/dependent_expr_state.h"

class ast_manager;
class tactic;

inline tactic* mk_bv_canonical_sums_tactic(ast_manager& m, params_ref const& p = params_ref()) {
    return alloc(dependent_expr_state_tactic, m, p,
                 [](auto& m, auto& p, auto& s) -> dependent_expr_simplifier* { return alloc(bv::canonical_sums, m, p, s); });
}

Z3_ADD_TACTIC(bv_canonical_sums, "bv-canonical-sums", "write linear bit-vector sums in a canonical form and balance linear equalities.", mk_bv_canonical_sums_tactic(m, p));
Z3_ADD_SIMPLIFIER(bv_canonical_sums, "bv-canonical-sums", "write linear bit-vector sums in a canonical form and balance linear equalities.", alloc(bv::canonical_sums, m, p, s));
