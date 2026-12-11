module Z3.PseudoBoolean.Semantics

(*
   F star formalization of the core truth-preserving normalization
   identities in src/ast/rewriter/pb_rewriter.cpp /
   src/ast/rewriter/pb_rewriter_def.h -- Z3's pseudo-Boolean (PB)
   constraint rewriter.

   A PB constraint `c_1*l_1 + c_2*l_2 + ... + c_n*l_n >= k` (after
   `mk_app_core` normalizes `<=`/at-most-k into `>=`/at-least-k by
   negating coefficients and `k`) is modeled here as a list of
   (coefficient, 0/1-literal-value) pairs plus a threshold `k`, all over
   `int` (mirroring the `.cpp`'s `rational` coefficients, specialized to
   the integer case `normalize` itself reduces to). We prove that several
   of `unique`/`normalize`/`mk_app_core`'s rewriting steps preserve the
   truth value of the constraint for every Boolean assignment to the
   literals:

     - `unique`'s negative-coefficient flip (`c*l + rest >= k` becomes
       `-c*(not l) + rest >= k - c`);
     - `normalize`'s trivial-true detection (`k <= 0`) and trivial-false /
       infeasibility detection (`sum of coefficients < k`);
     - `normalize`'s "tight inequality" step (`sum of coefficients = k`
       implies the constraint holds iff *every* literal is true) -- which
       also directly justifies `mk_app_core`'s final `slack == k` /
       `all_unit && k == sz` branches (`mk_and`);
     - `mk_app_core`'s `all_unit && k == 1` branch (`mk_or`): with unit
       coefficients, `sum >= 1` iff at least one literal is true;
     - `normalize`'s "ensure the largest coefficient is not larger than
       k" capping step, for a single selected coefficient against an
       arbitrary (nonnegative-coefficient) remainder;
     - `normalize`'s `g.is_zero()` branch (all coefficients equal `k`):
       `sum k*l_i >= k` iff at least one literal is true, generalizing
       the unit-coefficient case to an arbitrary positive common
       coefficient;
     - `normalize`'s coefficient-range heuristic (`k/n <= ... <
       k/(n-1)`): if every coefficient lies in `[lo,hi]` and `n*hi < k
       <= (n+1)*lo`, the constraint holds iff at least `n+1` literals
       are true, justifying the collapse of every coefficient to `1`;
     - `normalize`'s gcd-based cutting-plane reduction: for `g > 1`,
       `k > 0`, with every coefficient either equal to `k` or an exact
       multiple of `g`, replacing each `c == k` coefficient by
       `ceil_div k g` and each other coefficient `c` by `c / g`
       (and `k` by `ceil_div k g`) preserves the constraint's truth
       value.

   Deferred to a future follow-up pass (see PB_REWRITER_REPORT.md):
   `mk_app_core`'s general (non-unit) slack-based conjunction/
   disjunction/recursive-`mk_ge` construction, and the
   `translate_pb2lia`/`mk_validate_rewrite` self-validation
   infrastructure (not itself a rewrite rule).
*)

(* ----------------------------------------------------------------- *)
(* Representation                                                     *)
(* ----------------------------------------------------------------- *)

/// A single PB term: an integer coefficient paired with a literal's
/// current 0/1 (Boolean) value.
type pb_arg = int & bool

/// The value contributed by one term: `c` if the literal is true, `0`
/// otherwise -- i.e. `c * (if x then 1 else 0)`.
let term_val (c:int) (x:bool) : int = if x then c else 0

/// The value of a PB sum `c_1*l_1 + ... + c_n*l_n` under a fixed
/// assignment (the booleans paired with each coefficient).
let rec pb_sum (args:list pb_arg) : int =
  match args with
  | [] -> 0
  | (c, x) :: tl -> term_val c x + pb_sum tl

/// The sum of all coefficients, i.e. the value of the PB sum when every
/// literal is assigned true (its maximum achievable value, assuming all
/// coefficients are nonnegative).
let rec coeff_sum (args:list pb_arg) : int =
  match args with
  | [] -> 0
  | (c, _) :: tl -> c + coeff_sum tl

let rec all_nonneg (args:list pb_arg) : prop =
  match args with
  | [] -> True
  | (c, _) :: tl -> c >= 0 /\ all_nonneg tl

let rec all_pos (args:list pb_arg) : prop =
  match args with
  | [] -> True
  | (c, _) :: tl -> c > 0 /\ all_pos tl

let rec all_true (args:list pb_arg) : prop =
  match args with
  | [] -> True
  | (_, x) :: tl -> x == true /\ all_true tl

let rec any_true (args:list pb_arg) : prop =
  match args with
  | [] -> False
  | (_, x) :: tl -> x == true \/ any_true tl

let rec all_unit (args:list pb_arg) : prop =
  match args with
  | [] -> True
  | (c, _) :: tl -> c == 1 /\ all_unit tl

/// Positive coefficients are in particular nonnegative.
val lemma_all_pos_nonneg (args:list pb_arg{all_pos args})
  : Lemma (ensures all_nonneg args)

val lemma_negate_flip (c:int) (x:bool) (rest k:int)
  : Lemma ((term_val c x + rest >= k) <==> (term_val (-c) (not x) + rest >= k - c))

val lemma_pb_sum_nonneg (args:list pb_arg{all_nonneg args})
  : Lemma (ensures pb_sum args >= 0)

val lemma_pb_sum_le_total (args:list pb_arg{all_nonneg args})
  : Lemma (ensures pb_sum args <= coeff_sum args)

val lemma_trivial_true (args:list pb_arg{all_nonneg args}) (k:int{k <= 0})
  : Lemma (pb_sum args >= k)

val lemma_trivial_false (args:list pb_arg{all_nonneg args}) (k:int{coeff_sum args < k})
  : Lemma (~ (pb_sum args >= k))

val lemma_tight_iff_all_true (args:list pb_arg{all_pos args})
  : Lemma (ensures (pb_sum args >= coeff_sum args) <==> all_true args)

val lemma_all_unit_nonneg (args:list pb_arg{all_unit args})
  : Lemma (ensures all_nonneg args)

val lemma_unit_at_least_one (args:list pb_arg{all_unit args})
  : Lemma (ensures (pb_sum args >= 1) <==> any_true args)

let min_int (a b:int) : int = if a < b then a else b

/// Capping a single term's coefficient `c` down to `k` (when `c >= k >
/// 0`) preserves the truth value of `>= k` against an arbitrary
/// nonnegative-coefficient remainder: if the literal is true, both the
/// original (`c >= k`) and capped (`k`) contributions alone already meet
/// the threshold against the nonnegative remainder; if the literal is
/// false, both contribute `0` and the comparison reduces to the same
/// `rest >= k`.
val lemma_cap_single (c:int) (k:int{k > 0}) (x:bool) (rest:int{rest >= 0})
  : Lemma (requires c >= k)
          (ensures (term_val c x + rest >= k) <==> (term_val (min_int c k) x + rest >= k))

val lemma_cap_head (c:int) (k:int{k > 0}) (x:bool) (tl:list pb_arg{all_nonneg tl})
  : Lemma (requires c >= k)
          (ensures (pb_sum ((c, x) :: tl) >= k) <==> (pb_sum ((min_int c k, x) :: tl) >= k))

let rec all_coeff_eq (k:int) (args:list pb_arg) : prop =
  match args with
  | [] -> True
  | (c, _) :: tl -> c == k /\ all_coeff_eq k tl

val lemma_all_coeff_eq_nonneg (k:int{k >= 0}) (args:list pb_arg{all_coeff_eq k args})
  : Lemma (ensures all_nonneg args)

val lemma_all_coeff_eq_at_least_one (k:int{k > 0}) (args:list pb_arg{all_coeff_eq k args})
  : Lemma (ensures (pb_sum args >= k) <==> any_true args)

let rec count_true (args:list pb_arg) : int =
  match args with
  | [] -> 0
  | (_, x) :: tl -> (if x then 1 else 0) + count_true tl

let rec all_in_range (lo hi:int) (args:list pb_arg) : prop =
  match args with
  | [] -> True
  | (c, _) :: tl -> lo <= c /\ c <= hi /\ all_in_range lo hi tl

/// Every true literal contributes at most `hi` and every (true or
/// false) literal contributes at most `hi` times its 0/1 indicator, so
/// the whole sum is bounded by `hi * count_true` (the predicate's lower
/// bound `lo` is irrelevant to this direction; it is carried only so
/// the hypothesis matches `all_in_range`'s one combined predicate).
val lemma_pb_sum_le_max_count (lo hi:int) (args:list pb_arg{all_in_range lo hi args})
  : Lemma (ensures pb_sum args <= hi * count_true args)

val lemma_pb_sum_ge_min_count (lo hi:int) (args:list pb_arg{all_in_range lo hi args})
  : Lemma (ensures pb_sum args >= lo * count_true args)

val lemma_range_collapse (lo hi:int{lo > 0 /\ hi >= lo}) (n:int{n >= 0}) (k:int)
    (args:list pb_arg{all_in_range lo hi args})
  : Lemma (requires n * hi < k /\ k <= (n + 1) * lo)
          (ensures (pb_sum args >= k) <==> (count_true args >= n + 1))

let ceil_div (k:int{k > 0}) (g:int{g > 0}) : int = (k + g - 1) / g

/// `g * ceil_div(k,g) >= k`, and this is the least such multiple of
/// `g`: `g * (ceil_div(k,g) - 1) < k`. The defining property that makes
/// `ceil_div` the right replacement threshold.
val lemma_ceil_div_spec (k:int{k > 0}) (g:int{g > 0})
  : Lemma (ensures g * ceil_div k g >= k /\ g * (ceil_div k g - 1) < k)

val lemma_ceil_div_iff (k:int{k > 0}) (g:int{g > 0}) (m:int)
  : Lemma (ensures (g * m >= k) <==> (m >= ceil_div k g))

let cut_coeff (g:int{g > 0}) (k:int{k > 0}) (c:int) : int =
  if c = k then ceil_div k g else c / g

let rec cut_args (g:int{g > 0}) (k:int{k > 0}) (args:list pb_arg) : list pb_arg =
  match args with
  | [] -> []
  | (c, x) :: tl -> (cut_coeff g k c, x) :: cut_args g k tl

/// The side condition `normalize` maintains on every coefficient before
/// applying the cutting-plane step: either it equals `k` exactly
/// (handled by the `ceil_div` branch above), or it is a positive exact
/// multiple of `g` (`c % g == 0`, so `cut_coeff`'s division is exact,
/// with no rounding/truncation loss).
let rec cuttable (g:int{g > 0}) (k:int) (args:list pb_arg) : prop =
  match args with
  | [] -> True
  | (c, _) :: tl -> c > 0 /\ (c == k \/ c % g == 0) /\ cuttable g k tl

/// Decomposing `pb_sum` by whether each term's coefficient equals `k`:
/// the terms with `c = k` contribute `k` times their true-count, and
/// the remaining terms contribute their own (unscaled) sum -- a
/// routine additive regrouping, needed to isolate the single global
/// application of `lemma_ceil_div_iff` from the per-term bookkeeping.
let rec k_true_count (k:int) (args:list pb_arg) : int =
  match args with
  | [] -> 0
  | (c, x) :: tl -> (if c = k && x then 1 else 0) + k_true_count k tl

let rec rest_sum (k:int) (args:list pb_arg) : int =
  match args with
  | [] -> 0
  | (c, x) :: tl -> (if c = k then 0 else term_val c x) + rest_sum k tl

val lemma_pb_sum_decompose (k:int) (args:list pb_arg)
  : Lemma (ensures pb_sum args == k * k_true_count k args + rest_sum k args)

val lemma_mod_add_zero (g:int{g > 0}) (a b:int)
  : Lemma (requires a % g == 0 /\ b % g == 0) (ensures (a + b) % g == 0)

val lemma_rest_sum_multiple_of_g (g k:int{g > 0}) (args:list pb_arg{cuttable g k args})
  : Lemma (ensures rest_sum k args % g == 0 /\ rest_sum k args >= 0)

val lemma_cut_pb_sum_decompose (g:int{g > 0}) (k:int{k > 0}) (args:list pb_arg{cuttable g k args})
  : Lemma (ensures pb_sum (cut_args g k args)
                   == ceil_div k g * k_true_count k args + rest_sum k args / g)


val lemma_k_true_count_nonneg (k:int) (args:list pb_arg)
  : Lemma (ensures k_true_count k args >= 0)

val lemma_cutting_plane (g k:int{g > 1 /\ k > 0}) (args:list pb_arg{cuttable g k args})
  : Lemma (ensures (pb_sum args >= k) <==> (pb_sum (cut_args g k args) >= ceil_div k g))
