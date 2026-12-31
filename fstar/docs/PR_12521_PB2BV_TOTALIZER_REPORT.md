# NFV audit: pb2bv totalizer bounds in PR #12521

[Overview](../README.md) | [Source audits](SOURCE_AUDITS.md) | [Pseudo-Boolean rewriter](PB_REWRITER_REPORT.md)

## Verdict and audited revision

Issue #12483 is a real wrong-answer bug. With `sat.pb.solver=totalizer`,
`(<= (+ (ite a 1 0) (ite b 2 0)) 3)` together with `a` and `b` is
reported `unsat`. PR #12521, audited at
`ecf98996c6d8183c0c4d7ff6c4c5bfac0e3dabb6` (base
`844d60fe1c0415716e2083eabe446bfc13cdf97b`), fixes it. Within the scope
below, the fixed totalizer dispatch is correct.

[`theories/pb/Z3.PseudoBoolean.Pb2bvTotalizer.fst`](../theories/pb/Z3.PseudoBoolean.Pb2bvTotalizer.fst)
models `mk_le_tot`, `mk_ge_tot`, `flip`, `bounded_addition` and
`tot_adder` before and after the fix. "Correct" means partial
correctness: whenever the encoder produces a formula, the formula is
equivalent to the constraint. When it declines (`return false`), pb2bv
uses another encoding, which is outside this audit. It proves:

- the fixed encoder correct, and that it never declines a bound at or
  beyond the coefficient sum;
- the old encoder wrong exactly in the case the PR adds;
- the old encoder correct in every other case. Depending on
  `get_unsigned()`, it may instead decline a bound above the
  coefficient sum.

The C++ correspondence was inspected by hand, not verified as a refinement.

## Bug

`mk_le_tot(args, k)` encodes `sum_i c_i [x_i] <= k`. `flip` computes
`bound = sum_i c_i - k`. When `bound < k`, the constraint is replaced by
its dual `sum_i c_i [not x_i] >= bound`. The pre-fix code compared
`bound.get_unsigned() < k` and did not treat `bound <= 0` separately:

- `bound = 0`: the sum of the coefficients equals `k`, so the
  constraint is valid. `mk_ge_tot(not args, 0)` then reached
  `bounded_addition(not args, 0)`. Every leaf level is capped at
  `min(c, 0) = 0`, and `tot_adder` skips all pairs whose levels reach
  `k`, so the result is the disjunction of the arguments, here
  `not a or not b`. It is false when all literals are true, which
  produces the `unsat` of issue #12483.
- `bound < 0`: `get_unsigned()` is called outside its domain. It
  asserts in debug builds and truncates in release builds. The F*
  model shows that this never produced a wrong formula, but whether a
  formula is produced depends on the out-of-range value. If
  `get_unsigned(bound) < k`, `mk_ge_tot` is called with the negative
  bound, and its `!_k.is_unsigned()` guard declines. For example, with
  `get_unsigned(-1) = 0`, the old encoder declines `1*[x] <= 2`
  (`lemma_pre_le_negative_bound_declines`). Otherwise it builds the
  correct direct encoding. Either way, `get_unsigned()` was called
  outside its domain.

## Mechanically checked obligations

The model evaluates the generated formula under one assignment. Branch
decisions depend only on coefficients and `k`, not on literal values,
so this denotes the formula. `Some b` is the value of the produced
formula. `None` is the encoder's `return false`, after which pb2bv
uses another encoding. The correctness lemmas are stated as
`match ... with Some b -> (b <==> constraint) | None -> True`: they
rule out wrong formulas, not declining. The lemmas marked *never
declines* establish `Some` where it matters for this fix.

| Obligation | F* result |
|---|---|
| `tot_adder` invariant: levels are at most `k` and distinct; a true output certifies a true leaf and a capped sum of at least its level; the output at the capped sum is true when some leaf is true | `inv`, `lemma_tot_adder_inv`, `lemma_reduce_inv` |
| `bounded_addition k` encodes `sum >= k` for `k >= 1`, and "some literal is true" for `k = 0` | `lemma_bounded_addition` |
| Negating all literals keeps the coefficient sum and maps the sum `s` to `csum - s` | `lemma_neg_all` |
| **Post-state:** fixed `mk_le_tot` is correct for every bound | `lemma_post_le` |
| **Post-state:** fixed `mk_ge_tot` is correct for every positive bound | `lemma_post_ge` |
| **Post-state, never declines:** fixed `mk_le_tot` returns `true` when the coefficient sum is at most `k`, and fixed `mk_ge_tot` returns `false` when it is below `k` | `lemma_post_le_at_sum`, `lemma_post_ge_above_sum` |
| **Pre-state:** old `mk_ge_tot` is correct for every positive bound and every `get_unsigned` behaviour | `lemma_pre_ge` |
| **Pre-state:** old `mk_le_tot` is correct whenever the coefficient sum differs from `k`, for every `get_unsigned` behaviour | `lemma_pre_le_not_tight` |
| **Pre-state:** with `get_unsigned(-1) = 0`, old `mk_le_tot` declines `1*[x] <= 2` (the negative bound reaches `mk_ge_tot`'s `is_unsigned` guard), while the fixed one returns `true` | `lemma_pre_le_negative_bound_declines` |
| **Pre-state:** old `mk_le_tot` with coefficient sum `k > 0` encodes "some literal is false" instead of `true` | `lemma_pre_le_tight` |
| **Pre-state:** it is wrong for every assignment that makes all literals true | `lemma_pre_le_wrong` |
| Issue #12483: the old encoder gives `false` for `a + 2b <= 3` with `a`, `b` true; the fixed one gives `true`, and the PR's `>= 4` and `>= 3` cases give `false` and `true` | `lemma_issue_pre`, `lemma_issue_post` |
| Residual: `mk_ge_tot` with `k = 0` still encodes "some literal is true" | `lemma_post_ge_zero` |

The pre-state functions are parametric in `get_unsigned_t`, which is any
function that is exact on `[0, 2^32)`. Every pre-state result therefore
holds for any truncating or asserting behaviour outside that range. As
in the C++, both versions keep `if (!_k.is_unsigned() || sz == 0)
return false;`, so a recursive call with a negative bound declines.

The mutual recursion between the `le` and `ge` encoders terminates
because each recursive call receives a smaller unsigned bound. The
dual's own `flip` yields the original `k`, which is never smaller than
the dual bound, so the recursion depth is at most two.

## Findings

1. **Bug confirmed, and the fix is complete for it.** The only wrong
   case of the old `mk_le_tot` is a coefficient sum equal to `k`, and
   the fix maps it to `true`. The added `bound < 0` case of `mk_le_tot`
   is also handled correctly, and the fixed encoder no longer depends
   on `get_unsigned()` there or declines it.
2. **The `mk_ge_tot` change only removes undefined behaviour.** The
   old `mk_ge_tot` never produced a wrong formula for negative bounds,
   under any `get_unsigned` behaviour (`lemma_pre_ge`). The new
   `bound < 0` branch returns `false` directly and avoids
   `get_unsigned()` on a negative rational.
3. **Residual case, unreachable.** `mk_ge_tot(args, 0)` still returns
   the disjunction of the arguments instead of `true`
   (`lemma_post_ge_zero`). It is unreachable for two reasons:
   - `mk_le_ge` returns before the totalizer when `k` is zero or
     negative (`pb2bv_rewriter.cpp:172-182`);
   - the fixed `mk_le_tot` only calls `mk_ge_tot` with a positive bound.

   A guard `if (_k.is_zero()) { result = m.mk_true(); return true; }`
   in `mk_ge_tot` would make the function correct on its own.

## C++ correspondence

All line numbers refer to `src/ast/rewriter/pb2bv_rewriter.cpp` at the
audited head unless stated otherwise.

- `le_tot_post` / `ge_tot_post`: `mk_le_tot` lines 271-292 and
  `mk_ge_tot` lines 294-315. `is_unsigned` and `sz == 0` are the early
  `return false`; `!bound.is_pos()`, `bound.is_neg()` and `bound < _k`
  are mapped literally; `k > 20` is the size cut-off.
- `le_tot_pre` / `ge_tot_pre`: the same functions at the base
  revision, lines 271-305, with `bound.get_unsigned() < k`.
- `neg_all`, `csum`: `flip`, lines 317-323.
- `bounded_addition`: lines 325-363.
  - Leaves use `min(c, k)` (`c >= k ? k : c`).
  - `reduce` / `round` follow the pairwise loop, including the carried
    odd element.
  - The result is the output at level `k` when present, otherwise
    `false`. This equals the C++ test `coeffs[0].back() == k`, because
    `inv` proves that all levels are at most `k` and distinct.
- `tot_adder`: lines 365-409.
  - `levels` includes skipped pairs, exactly like the `sums` set; such
    levels can have an empty, i.e. false, disjunction.
  - Pairs with `i, j >= 1` are skipped when either level is at least
    `k`.
  - `oc` is sorted in C++ but deduplicated only in the model. Order is
    irrelevant to the outputs.

## Scope and trust

The audit covers the totalizer path only. It does not cover the sorting
network, binary merge, or divide-and-conquer encodings used when the
totalizer declines, nor `gcd_reduce` or the callers of `mk_le_ge`.

Coefficients are assumed nonnegative and below `2^32`. Nonnegativity is
asserted at line 224; `bounded_addition` calls
`m_coeffs[i].get_unsigned()` without a check.

The model uses unbounded natural numbers for `unsigned` levels. All
sums are at most `2k <= 42`, so they cannot overflow.

The audit trusts F* and Z3 4.13.3.

## Verification

```powershell
$fstar = 'C:\fstar\fstar\bin\fstar.exe'
$z3 = 'C:\fstar\fstar\lib\fstar\z3-4.13.3\bin\z3.exe'
cd fstar\theories\pb
& $fstar --smt $z3 --z3version 4.13.3 --warn_error '@1..999' `
  --cache_checked_modules --cache_dir $cache --include $cache `
  Z3.PseudoBoolean.Pb2bvTotalizer.fst
```

F* 2026.10.25 (commit `362e792b3aa882f1766b95c7450e3fe63081163d`) with
Z3 4.13.3 reports "All verification conditions discharged
successfully" in about 7 seconds from an empty cache. The module has no
`admit`, `assume`, or new axioms. Four mutation checks were run and all
are rejected with error 19:

- claiming that the old `mk_le_tot` is always correct;
- weakening `lemma_post_ge` to `kk >= 0`;
- claiming that the old `mk_le_tot` produces the wrong formula `false`
  for `1*[x] <= 2` with `get_unsigned(-1) = 0` (it declines instead);
- claiming that the old `mk_le_tot` never declines when the coefficient
  sum differs from `k`.
