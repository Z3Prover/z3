# PR #12512: Sign of Rounded Coefficients in `pb::solver::round_to_one`

[Source audits](SOURCE_AUDITS.md)

Issue #12345: with `sat.pb.resolve=rounding`, the script

```smt2
(assert ((_ pbge 1 1 1) b0 b3))
(assert ((_ pble 2 2 3 2 1) (not b2) b1 b3 b0))
(assert (or b3 b0))
```

is reported `unsat`, although `b0 = b1 = false, b2 = b3 = true` is a
model. PR #12512, audited at `69f3936d7d905eac643fa41ccf7cdd1cf8467f1e`
(base `844d60fe1c0415716e2083eabe446bfc13cdf97b`), fixes it.

[`theories/pb/Z3.PseudoBoolean.ResolveRounding.fst`](../theories/pb/Z3.PseudoBoolean.ResolveRounding.fst)
models `round_to_one(bool_var)` and `divide` before and after the fix.
It proves:

- the fixed rounding sound, meaning the derived constraint follows from
  the input under every assignment;
- the old rounding identical to the fixed one except when a non-false
  literal with a negative coefficient is partially weakened;
- that in this case the old rounding is unsound, using the issue's own
  constraint and model.

The C++ correspondence was inspected by hand, not verified as a
refinement.

## Bug

During conflict resolution the active constraint is stored in
`m_coeffs` and `m_bound` as `sum_v |m_coeffs[v]| * lit_v >= m_bound`.
`lit_v` is `v` for a positive coefficient and `not v` for a negative
one.

`round_to_one(w)` makes the coefficient of `w` divisible:

1. Let `c = |m_coeffs[w]|`.
2. For every variable whose literal is not false on the trail and whose
   magnitude has a remainder `q = |coeff| % c` other than 0, lower the
   magnitude and `m_bound` by `q`. This is weakening: the left-hand side
   drops by at most `q`.
3. Call `divide(c)`, which divides every magnitude and the bound by `c`,
   rounding up.

`get_wliteral` returns the magnitude together with the signed literal.
The old code stored `coeff - q`, which is the magnitude without its
sign. For a negative coefficient the literal flips from `not v` to `v`,
so the derived constraint no longer follows from the input.

For example, issue #12345's `pble` constraint normalizes to
`2*b2 + 3*(not b1) + 2*(not b3) + 1*(not b0) >= 6`. Rounding by 2
turns `-3` (for `not b1`) into `+2` (for `b1`). With `b1 = false` this
removes 2 from the left-hand side for the issue's model.

The fix stores `l.sign() ? -rounded : rounded`.

## Mechanically checked obligations

An `entry` models one `m_coeffs[v]` as three fields:

- `c`: the signed coefficient;
- `x`: the value of `v` under an arbitrary assignment, which gives the
  semantics;
- `f`: whether its literal is false on the current trail, which drives
  the `is_false(l)` branch.

The lemmas quantify over all entries, so they hold for every assignment
and every trail.

| Obligation | F* result |
|---|---|
| The weakening loop subtracts at most the non-false magnitude from the bound | `lemma_qsum_le_nonfalse` |
| If the constraint is falsified on the trail (non-false magnitude `< m_bound`), the bound stays positive, which is the code's `SASSERT(m_bound > 0)` | `lemma_bound_positive` |
| **Post-state:** the fixed weakening lowers the left-hand side by at most the amount it subtracts from the bound | `lemma_weaken_post` |
| `divide(c)` is sound for every positive divisor: `lhs >= k` implies the rounded-up quotients satisfy `lhs' >= ceil(k / c)` | `lemma_divide` |
| **Post-state:** the fixed `round_to_one` derives an implied constraint for every assignment, provided the bound does not underflow | `lemma_round_post_sound` |
| **Pre-state:** the old weakening equals the fixed one when every weakened entry is positive or weakened to 0 | `lemma_pre_agrees` |
| Issue #12345: on a trail where the issue's constraint is falsified (non-false magnitude 3 `< 6`), the old rounding excludes the issue's model (2 `<` 3), and the fixed one keeps it (3 `>=` 3) | `lemma_issue_falsified`, `lemma_issue` |

The issue witness uses the trail `b0 = b3 = true, b1 = b2 = false`,
which falsifies the constraint as conflict resolution requires. It is
not a recorded solver trace. The PR's unit test
`check_pb_resolve_rounding` covers the actual run.

## Findings

1. **Bug confirmed, and the fix is complete for it.** The only
   difference between the old and the fixed weakening is the sign of a
   partially weakened negative coefficient (`lemma_pre_agrees`). With
   the sign kept, the whole step is sound (`lemma_round_post_sound`).
2. **No other sign loss.** The other writes to `m_coeffs` in
   `pb_solver.cpp` keep the sign:
   - `inc_coeff`, lines 504-540, which caps at `m_bound` with the sign;
   - the cap at lines 791-794;
   - `divide`, lines 903-922, which is modelled here;
   - `cut`, lines 1232-1262: the cap with the sign and the division by
     the gcd.

   `round_to_one(ineq&, bool_var)`, lines 854-882, weakens whole
   literals of an `ineq`, which stores literal and coefficient
   separately, so it cannot flip a literal.
3. **The bound only stays positive when the constraint is falsified.**
   `m_bound -= q` is unsigned. When the constraint is falsified on the
   trail, `lemma_bound_positive` shows the bound stays at least 1. If a
   caller ever rounds a constraint that is not falsified, the
   subtraction can wrap. That is only caught by the debug `SASSERT`, and
   in release builds it would yield an unsound bound. The audit does not
   prove that every call site in `resolve_conflict_rs` satisfies this
   invariant.
4. **Duplicates in `m_active_vars` are harmless.** A variable listed
   twice is rounded once: after the first visit its magnitude is a
   multiple of `c`, so `q = 0`. `divide` then skips repeated variables
   via `test_and_set_active`.

## C++ correspondence

All line numbers refer to `src/sat/smt/pb_solver.cpp` at the audited
head.

- `rem_of`: `unsigned q = coeff % c; if (q != 0 && !is_false(l))`,
  lines 889-890.
- `weaken_post_entry`: lines 891-892, `rounded = coeff - q;
  m_coeffs[v] = l.sign() ? -rounded : rounded;`.
- `weaken_pre_entry`: the base revision's `m_coeffs[v] = coeff - q;`.
- `qsum`: the accumulated `m_bound -= q`, line 893.
- `divide_entry` / `ceil_div`: `divide`, lines 903-922, including
  `(ci + c - 1) / c` and `-((-ci + c - 1) / c)` and the bound
  `(m_bound + c - 1) / c`.
- `lit` / `abs`: `get_wliteral`, lines 554-562, with `literal(v, c1 < 0)`.

## Scope and exclusions

- Not modelled:
  - fixed-width overflow of coefficients and of the bound;
  - the `m_overflow` bail-out;
  - `get_int_coeff` / `get_abs_coeff` narrowing;
  - unsigned conversion in `divide`;
  - the surrounding `resolve_conflict_rs` loop, `cut`, and
    `create_asserting_lemma`.
- The model treats `m_active_vars` as a list of entries and does not
  model their order.
- Soundness here is preservation of models. Whether the learned lemma is
  asserting is outside this audit.

The audit trusts F* and Z3 4.13.3.

## Verification

```powershell
$fstar = 'C:\fstar\fstar\bin\fstar.exe'
$z3 = 'C:\fstar\fstar\lib\fstar\z3-4.13.3\bin\z3.exe'
cd fstar\theories\pb
& $fstar --smt $z3 --z3version 4.13.3 --warn_error '@1..999' `
  --cache_checked_modules --cache_dir $cache --include $cache `
  Z3.PseudoBoolean.ResolveRounding.fst
```

F* 2026.10.25 with Z3 4.13.3 reports "All verification conditions
discharged successfully" in about 1 second from an empty cache. The
module has no `admit`, `assume`, or new axioms. Five mutation checks
were run and all are rejected with error 19:

- claiming that the old `round_to_one` is sound;
- weakening the falsified precondition of `lemma_bound_positive` to
  `nonfalse <= m_bound`;
- claiming that the old weakening always equals the fixed one;
- strengthening `lemma_divide` to `ceil((k + 1) / c)`;
- claiming that the fixed rounding excludes the issue's model.
