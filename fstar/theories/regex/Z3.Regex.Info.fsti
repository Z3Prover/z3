(*
   theories/regex/Z3.Regex.Info.fst

   A formalization of `seq_util::rex::get_info`/`mk_info_rec`
   (src/ast/seq_decl_plugin.cpp, lines ~1690-2048) on top of
   theories/regex/Z3.Regex.Semantics.fst's language semantics and theories/regex/Z3.Regex.ExprTheory.fst's
   `to_lang` denotation. `compute_info` mirrors the C++ structural
   recursion over `App` nodes operator-by-operator, and
   `lemma_compute_info_sound` proves that its result is a sound
   summary of the actual denoted language, in the same sense the real
   `rex::info` is documented to be (over-approximation only: "a rule
   can cost precision, never soundness", util/len_abs.h).

   Scope and fidelity notes:

   - The `period`/`residues` semilinear length-set refinement
     (util/len_abs.h, formalized in `theories/seq/Z3.Seq.LengthAbstraction.fst`) is now
     tracked as well, via `info`'s `la : len_abs` field: `compute_info`
     computes it alongside `nullable`/`min_length`/`max_length` for
     every combinator, and `info_sound` additionally requires
     `la_sound i.la l`. Where `theories/seq/Z3.Seq.LengthAbstraction.fst`'s own combinators
     are already fully general (`unite`/`meet`/`opt`/`concat`), the
     `la` field is exactly as precise as the real `len_abs::unite`/
     `meet`/`opt`/`concat`; for `star`/`plus`/`loop`, the period
     threaded through is chosen by `la_period_for_star` (sound for
     *any* operand, but only as precise as the real `len_abs::gcd()`
     for the "singleton operand length" shape, e.g. `(a^4)*` -- see
     `theories/seq/Z3.Seq.LengthAbstraction.fst`'s own header for the full scope discussion);
     `complement`/`inter`/`diff`/`xor` propagate `la` only via the
     generic subset-monotonicity lemma `lemma_la_sound_monotone`
     (sound, but no tighter than the corresponding operand's `la`).
     `classical` is carried along for structural fidelity with the
     C++ `info` struct but no property is proved about it.

   - **`info::diff`'s `nullable` computation
     (seq_decl_plugin.cpp, `info::diff`) appears to be UNSOUND**, and
     `compute_info` below deliberately does NOT reproduce it as-is;
     see the long comment at `info_diff` for the full analysis and a
     concrete counterexample. A corresponding one-line fix has been
     applied to seq_decl_plugin.cpp (see the `diff` combinator in this
     file for the corrected formula, which is what is actually proved
     sound here).

   - `info.interpreted` (`rex::is_ground`) is modeled and proved
     sound by `lemma_compute_info_interpreted_sound`: whenever it is
     `true`, the expression denotes the same language under every
     `seq_lit` (theories/regex/Z3.Regex.ExprTheory.fst) agreeing on which leaves are
     literal, i.e. the computed language really is model-independent.
     This directly captures the bug fixed by PR #11091/issue #11090:
     a symbolic `re.range` endpoint was unconditionally reported as
     `interpreted = true`. Reverting `compute_info`'s `Re_range` case
     to that unconditional `true` (instead of
     `is_ground_leaf sl lo && is_ground_leaf sl hi`) makes
     `lemma_compute_info_interpreted_sound` FAIL to verify (checked
     directly), confirming the formalization catches this bug class.
*)
module Z3.Regex.Info

open Z3.Seq.Semantics
open Z3.Regex.Semantics
open Z3.Ast.Syntax
open Z3.Regex.ExprTheory
open Z3.Bool.Semantics
open Z3.Regex.Bounds
open Z3.Seq.LengthAbstraction
module Classical = FStar.Classical
module ML = FStar.Math.Lemmas

(* ----------------------------------------------------------------- *)
(* Nullability (mirrors Z3's `lbool`)                                  *)
(* ----------------------------------------------------------------- *)

type lb =
  | LTrue
  | LFalse
  | LUndef

(* ----------------------------------------------------------------- *)
(* The info record (`seq_util::rex::info`, with `period`/`residues`    *)
(* out of scope, see the module header)                                *)
(* ----------------------------------------------------------------- *)

noeq type info = {
  nullable    : lb;
  min_length  : nat;
  max_length  : ebound;
  classical   : bool;
  (* Mirrors `seq_util::rex::info::interpreted` (exposed via
     `rex::is_ground`): true means the expression this `info`
     summarizes denotes a language that is completely determined --
     invariant across every interpretation/model of its (symbolic)
     leaves, because it in fact has none. See
     `lemma_compute_info_interpreted_sound` below for the formal
     contract, and the module header for PR #11091/issue #11090,
     where a symbolic `re.range` was incorrectly reported as
     `interpreted = true`. *)
  interpreted : bool;
  (* Mirrors `seq_util::rex::info`'s `len_abs m_len` field
     (`util/len_abs.h`, formalized in `theories/seq/Z3.Seq.LengthAbstraction.fst`): a
     periodic refinement of `[min_length, max_length]`. See the
     module header for which combinators propagate it precisely vs.
     only via the generic monotonicity fallback. *)
  la          : len_abs;
}

(* "Soundness" of an `info` relative to a language `l`: exactly the
   contract `seq_util::rex::info` is documented to uphold (nullable
   correctly reports membership of the empty word when known,
   [min_length, max_length] contains the length of every member, and
   `la` -- the `len_abs` periodic refinement -- soundly contains the
   length of every member as well). *)
let info_sound (#a:eqtype) (i:info) (l:lang a) : prop =
  (i.nullable == LTrue ==> mem empty l) /\
  (i.nullable == LFalse ==> ~(mem empty l)) /\
  (forall (w:seq a). mem w l ==> i.min_length <= len w /\ eb_le (len w) i.max_length) /\
  la_sound i.la l

(* ----------------------------------------------------------------- *)
(* Per-operator combinators (`seq_util::rex::info::*`)                 *)
(* ----------------------------------------------------------------- *)

let info_star (i1:info) : info =
  { nullable = LTrue; min_length = 0; max_length = Infinite; classical = i1.classical; interpreted = i1.interpreted;
    la = la_star i1.la (la_period_for_star i1.la) }

let info_opt (i1:info) : info =
  { nullable = LTrue; min_length = 0; max_length = i1.max_length; classical = i1.classical; interpreted = i1.interpreted;
    la = la_opt i1.la }

let info_plus (i1:info) : info =
  { nullable = i1.nullable; min_length = i1.min_length; max_length = Infinite; classical = i1.classical; interpreted = i1.interpreted;
    la = la_plus i1.la (la_period_for_star i1.la) }

let info_complement (i1:info) : info =
  let n = (match i1.nullable with LTrue -> LFalse | LFalse -> LTrue | LUndef -> LUndef) in
  let m = (match n with LFalse -> 1 | _ -> 0) in
  { nullable = n; min_length = m; max_length = Infinite; classical = false; interpreted = i1.interpreted;
    la = la_trivial m Infinite }

let info_concat (i1 i2:info) : info =
  let n =
    if i1.nullable = LFalse || i2.nullable = LFalse then LFalse
    else if i1.nullable = LTrue && i2.nullable = LTrue then LTrue
    else LUndef
  in
  { nullable = n; min_length = i1.min_length + i2.min_length;
    max_length = eb_add i1.max_length i2.max_length; classical = i1.classical && i2.classical;
    interpreted = i1.interpreted && i2.interpreted; la = la_concat i1.la i2.la }

let info_union (i1 i2:info) : info =
  let n =
    if i1.nullable = LTrue || i2.nullable = LTrue then LTrue
    else if i1.nullable = LFalse && i2.nullable = LFalse then LFalse
    else LUndef
  in
  { nullable = n; min_length = (if i1.min_length <= i2.min_length then i1.min_length else i2.min_length);
    max_length = eb_max i1.max_length i2.max_length; classical = i1.classical && i2.classical;
    interpreted = i1.interpreted && i2.interpreted; la = la_unite i1.la i2.la }

(* `inter`'s `la` field uses the generic monotonicity fallback
   (`lemma_la_sound_monotone`, theories/seq/Z3.Seq.LengthAbstraction.fst): since
   `re_inter l1 l2 subseteq l1` and `subseteq l2`, *either* operand's
   `la` is already a sound (if not jointly tightened) summary of the
   result; `la_meet` is used to combine both into the tightest sound
   combination the two individually give (see `lemma_sound_inter`
   below for the monotonicity argument this relies on). *)
let info_inter (i1 i2:info) : info =
  let n =
    if i1.nullable = LTrue && i2.nullable = LTrue then LTrue
    else if i1.nullable = LFalse || i2.nullable = LFalse then LFalse
    else LUndef
  in
  { nullable = n; min_length = (if i1.min_length >= i2.min_length then i1.min_length else i2.min_length);
    max_length = eb_min i1.max_length i2.max_length; classical = false;
    interpreted = i1.interpreted && i2.interpreted; la = la_meet i1.la i2.la }


(*
  `info::diff` in seq_decl_plugin.cpp computes `nullable` as:

      (nullable == l_true && rhs.nullable == l_false) ? l_true
    : (nullable == l_false || rhs.nullable == l_false) ? l_false
    : l_undef

  This is UNSOUND at (nullable = l_undef, rhs.nullable = l_false):
  the formula declares the difference non-nullable, yet this does
  not follow. Counterexample: let `s` be a non-literal (symbolic)
  string of min_length 0 and unknown value, so `nullable(seq.to_re
  s) = l_undef` (seq_decl_plugin.cpp's `OP_SEQ_TO_RE` case: `is_value`
  is false, so nullable is `l_undef` whenever `min_length == 0`), and
  let `L2 = re.range('a','a')`, so `nullable(L2) = l_false`
  (OP_RE_RANGE is never nullable). If the model happens to assign `s`
  the empty string, then `L1 \ L2 = {epsilon} \ {"a"} = {epsilon}`,
  i.e. the difference *is* nullable here -- contradicting the
  `l_false` the formula reports. The bug is the redundant
  `rhs.nullable == l_false` disjunct: only `nullable == l_false`
  (lhs alone) soundly forces non-nullability of the difference,
  since if `epsilon` actually is in L1 and (by `rhs.nullable ==
  l_false`) genuinely not in L2, it survives into `L1 \ L2`.

  `compute_info`/`info_diff` below implement the corrected formula
  (dropping that disjunct), which is what is proved sound by
  `lemma_compute_info_sound`. The same one-line fix has been applied
  directly to `seq_util::rex::info::diff` in seq_decl_plugin.cpp.
*)
let info_diff (i1 i2:info) : info =
  let n =
    if i1.nullable = LTrue && i2.nullable = LFalse then LTrue
    else if i1.nullable = LFalse then LFalse
    else LUndef
  in
  (* `re_diff l1 l2 subseteq l1`, so `i1.la` (sound for `l1`) remains
     sound here by monotonicity (`lemma_la_sound_monotone`) -- no new
     `len_abs` combinator is needed, mirroring that `min_length`/
     `max_length` here are likewise just `0`/`i1.max_length`, not a
     fresh combination of `i1`/`i2`. *)
  { nullable = n; min_length = 0; max_length = i1.max_length; classical = false;
    interpreted = i1.interpreted && i2.interpreted; la = i1.la }

let info_xor (i1 i2:info) : info =
  let n =
    match i1.nullable, i2.nullable with
    | LTrue, LTrue | LFalse, LFalse -> LFalse
    | LTrue, LFalse | LFalse, LTrue -> LTrue
    | _, _ -> LUndef
  in
  (* `re_xor l1 l2 subseteq re_union l1 l2`, so `la_unite i1.la i2.la`
     (sound for `re_union l1 l2`) remains sound here by
     monotonicity. *)
  { nullable = n; min_length = 0; max_length = Infinite; classical = false;
    interpreted = i1.interpreted && i2.interpreted; la = la_unite i1.la i2.la }

let info_loop (i1:info) (lo:nat) (hi:ebound) : info =
  let n = if i1.nullable = LTrue || lo = 0 then LTrue else i1.nullable in
  let g = la_period_for_star i1.la in
  { nullable = n; min_length = lo * i1.min_length;
    max_length = (match hi with Bound h -> eb_scale h i1.max_length | Infinite -> Infinite);
    classical = i1.classical; interpreted = i1.interpreted;
    la = la_loop i1.la g lo hi }


(*
  `info::orelse` (seq_decl_plugin.cpp, ~line 2023): used for the
  `(ite c t f)` case in `mk_info_rec`, where `t`/`f` are regex-sorted
  and `c`'s truth value is NOT known statically (`get_info` is a
  purely syntactic analysis, sound for *every* model). Unlike
  `info_union`/`info_concat` etc. -- which combine the info of two
  sub-languages that are BOTH actually present in the result -- here
  exactly ONE of `i1`/`i2` describes the actual (model-dependent)
  language, and `compute_info` cannot tell which, so:
    - `nullable` only commits if *both* branches agree (an "OR" of
      possibilities would be unsound: if `i1.nullable = LFalse` and
      `i2.nullable = LTrue`, the real answer is "maybe", not "true"
      merely because one branch happens to be nullable);
    - `min_length`/`max_length` must soundly bound *either* branch,
      so they are the union of the two intervals (smaller min, larger
      max) -- the same formula `info_union` uses for that part;
    - `interpreted` is conservatively `false` always, matching the
      real code's hardcoded choice (with a `// TBD` comment noting
      the precise rule depends on whether `c` and both `t`/`f`
      branches are themselves interpreted -- not attempted here,
      mirroring the real code's own incompleteness).
    - `la` uses `la_unite i1.la i2.la`, sound for *both* `l1` and
      `l2` individually (not a combined language), since
      `la_unite`'s result is sound for `re_union l1 l2 superseteq l1,
      l2` and `la_sound` is downward-closed under subset
      (`lemma_la_sound_monotone`) -- exactly the same "sound for
      either branch" contract `lemma_sound_orelse` establishes for
      `min_length`/`max_length` above.
*)
let info_orelse (i1 i2:info) : info =
  let n =
    if i1.nullable = LTrue && i2.nullable = LTrue then LTrue
    else if i1.nullable = LFalse && i2.nullable = LFalse then LFalse
    else LUndef
  in
  { nullable = n; min_length = (if i1.min_length <= i2.min_length then i1.min_length else i2.min_length);
    max_length = eb_max i1.max_length i2.max_length; classical = i1.classical && i2.classical;
    interpreted = false; la = la_unite i1.la i2.la }

(* ----------------------------------------------------------------- *)
(* compute_info: structural recursion over `App` nodes, mirroring      *)
(* `mk_info_rec`'s dispatch on `decl_kind` exactly, and `to_lang`'s     *)
(* own recursive shape (theories/regex/Z3.Regex.ExprTheory.fst) so that the two can be  *)
(* related by a single structural induction below.                     *)
(* ----------------------------------------------------------------- *)

let rec compute_info (#a:eqtype) (sl:seq_lit a) (e:expr) : Tot (option info) (decreases e) =
  match e with
  | Var _ _ | Quantifier _ _ _ _ -> None
  | App f args ->
    if is_re_op f Re_empty_set then (match args with | [] -> Some ({ nullable = LFalse; min_length = 0; max_length = Bound 0; classical = false; interpreted = true; la = la_empty }) | _ -> None)
    else if is_re_op f Re_full_seq_set then (match args with | [] -> Some ({ nullable = LTrue; min_length = 0; max_length = Infinite; classical = true; interpreted = true; la = la_trivial 0 Infinite }) | _ -> None)
    else if is_re_op f Re_full_char_set then (match args with | [] -> Some ({ nullable = LFalse; min_length = 1; max_length = Bound 1; classical = false; interpreted = true; la = la_exact 1 }) | _ -> None)
    else if is_re_op f Re_of_pred then None
    else if is_re_op f Re_range then
      (match args with
       | [lo; hi] ->
         let wl = eval_leaf sl lo in
         let wh = eval_leaf sl hi in
         let cl = (match wl, wh with | [l], [h] -> sl.char_le l h | _, _ -> false) in
         (* `interpreted` is sound only when BOTH endpoints are actually
            ground/literal: this is the one-line fix for PR #11091 /
            issue #11090, where the real C++ code hardcoded `true`
            here regardless of whether `lo`/`hi` were symbolic. *)
         Some ({ nullable = LFalse; min_length = 1; max_length = Bound 1; classical = cl;
                 interpreted = is_ground_leaf sl lo && is_ground_leaf sl hi; la = la_exact 1 })
       | _ -> None)
    else if is_re_op f Re_seq_to_re then
      (match args with
       | [s] ->
         let w = eval_leaf sl s in
         let n = len w in
         Some ({ nullable = (if n = 0 then LTrue else LFalse); min_length = n; max_length = Bound n; classical = true;
                 interpreted = is_ground_leaf sl s; la = la_exact n })
       | _ -> None)
    else if is_re_op f Re_plus then
      (match args with
       | [r] -> (match compute_info sl r with Some i -> Some (info_plus i) | None -> None)
       | _ -> None)
    else if is_re_op f Re_star then
      (match args with
       | [r] -> (match compute_info sl r with Some i -> Some (info_star i) | None -> None)
       | _ -> None)
    else if is_re_op f Re_option then
      (match args with
       | [r] -> (match compute_info sl r with Some i -> Some (info_opt i) | None -> None)
       | _ -> None)
    else if is_re_op f Re_complement then
      (match args with
       | [r] -> (match compute_info sl r with Some i -> Some (info_complement i) | None -> None)
       | _ -> None)
    else if is_re_op f Re_reverse then
      (match args with
       | [r] -> compute_info sl r
       | _ -> None)
    else if is_re_op f Re_concat then
      (match args with
       | [r1; r2] ->
         (match compute_info sl r1, compute_info sl r2 with
          | Some i1, Some i2 -> Some (info_concat i1 i2)
          | _, _ -> None)
       | _ -> None)
    else if is_re_op f Re_union then
      (match args with
       | [r1; r2] ->
         (match compute_info sl r1, compute_info sl r2 with
          | Some i1, Some i2 -> Some (info_union i1 i2)
          | _, _ -> None)
       | _ -> None)
    else if is_re_op f Re_intersect then
      (match args with
       | [r1; r2] ->
         (match compute_info sl r1, compute_info sl r2 with
          | Some i1, Some i2 -> Some (info_inter i1 i2)
          | _, _ -> None)
       | _ -> None)
    else if is_re_op f Re_diff then
      (match args with
       | [r1; r2] ->
         (match compute_info sl r1, compute_info sl r2 with
          | Some i1, Some i2 -> Some (info_diff i1 i2)
          | _, _ -> None)
       | _ -> None)
    else if is_re_op f Re_xor then
      (match args with
       | [r1; r2] ->
         (match compute_info sl r1, compute_info sl r2 with
          | Some i1, Some i2 -> Some (info_xor i1 i2)
          | _, _ -> None)
       | _ -> None)
    else if is_re_op f Re_loop then
      (match args, f.int_params with
       | [r], [lo] ->
         if lo >= 0 then (match compute_info sl r with Some i -> Some (info_loop i lo Infinite) | None -> None)
         else None
       | [r], [lo; hi] ->
         if lo >= 0 && hi >= lo then (match compute_info sl r with Some i -> Some (info_loop i lo (Bound hi)) | None -> None)
         else None
       | _ -> None)
    else if is_basic_op f Op_ite then
      (match args with
       | [_c; t; fe] ->
         (match compute_info sl t, compute_info sl fe with
          | Some i1, Some i2 -> Some (info_orelse i1 i2)
          | _, _ -> None)
       | _ -> None)
    else None

(* ----------------------------------------------------------------- *)
(* Per-operator soundness: `info_X i1 ... = info_sound (op l1 ...)`    *)
(* given `i1`/`l1`/... are already known to be sound of one another.  *)
(* These mirror compute_info's/to_lang's cases one-for-one and are    *)
(* assembled into the main structural induction below.                *)
(* ----------------------------------------------------------------- *)

val lemma_sound_star (#a:eqtype) (l:lang a) (i:info)
  : Lemma (requires info_sound i l) (ensures info_sound (info_star i) (re_star l))

val lemma_sound_opt (#a:eqtype) (l:lang a) (i:info)
  : Lemma (requires info_sound i l) (ensures info_sound (info_opt i) (re_opt l))

val lemma_plus_nullable_intro (#a:eqtype) (l:lang a)
  : Lemma (requires mem empty l) (ensures mem empty (re_plus l))

val lemma_plus_not_nullable (#a:eqtype) (l:lang a)
  : Lemma (requires ~(mem empty l)) (ensures ~(mem empty (re_plus l)))

val lemma_sound_plus (#a:eqtype) (l:lang a) (i:info)
  : Lemma (requires info_sound i l) (ensures info_sound (info_plus i) (re_plus l))

val lemma_sound_complement (#a:eqtype) (l:lang a) (i:info)
  : Lemma (requires info_sound i l) (ensures info_sound (info_complement i) (re_compl l))

val lemma_sound_concat (#a:eqtype) (l1 l2:lang a) (i1 i2:info)
  : Lemma (requires info_sound i1 l1 /\ info_sound i2 l2)
          (ensures info_sound (info_concat i1 i2) (re_concat l1 l2))

val lemma_sound_union (#a:eqtype) (l1 l2:lang a) (i1 i2:info)
  : Lemma (requires info_sound i1 l1 /\ info_sound i2 l2)
          (ensures info_sound (info_union i1 i2) (re_union l1 l2))

val lemma_sound_orelse (#a:eqtype) (l1 l2:lang a) (i1 i2:info)
  : Lemma (requires info_sound i1 l1 /\ info_sound i2 l2)
          (ensures info_sound (info_orelse i1 i2) l1 /\ info_sound (info_orelse i1 i2) l2)

val lemma_sound_inter (#a:eqtype) (l1 l2:lang a) (i1 i2:info)
  : Lemma (requires info_sound i1 l1 /\ info_sound i2 l2)
          (ensures info_sound (info_inter i1 i2) (re_inter l1 l2))

val lemma_sound_diff (#a:eqtype) (l1 l2:lang a) (i1 i2:info)
  : Lemma (requires info_sound i1 l1 /\ info_sound i2 l2)
          (ensures info_sound (info_diff i1 i2) (re_diff l1 l2))

val lemma_sound_xor (#a:eqtype) (l1 l2:lang a) (i1 i2:info)
  : Lemma (requires info_sound i1 l1 /\ info_sound i2 l2)
          (ensures info_sound (info_xor i1 i2) (re_xor l1 l2))

val lemma_sound_reverse (#a:eqtype) (l:lang a) (i:info)
  : Lemma (requires info_sound i l) (ensures info_sound i (re_reverse l))

val lemma_sound_loop_bounded (#a:eqtype) (l:lang a) (i:info) (lo hi:nat{lo <= hi})
  : Lemma (requires info_sound i l) (ensures info_sound (info_loop i lo (Bound hi)) (re_loop l lo hi))

val lemma_sound_loop_lo (#a:eqtype) (l:lang a) (i:info) (lo:nat)
  : Lemma (requires info_sound i l) (ensures info_sound (info_loop i lo Infinite) (re_loop_lo l lo))

let info_matches (#a:eqtype) (oi:option info) (ol:option (lang a)) : prop =
  match oi, ol with
  | Some i, Some l -> info_sound i l
  | None, None -> True
  | _, _ -> False

(* `compute_info sl e` is always a sound summary of `to_lang sl e`,
   for every expression `e`: the formal counterpart of `get_info`'s
   documented contract. The induction mirrors `compute_info`'s/
   `to_lang`'s own dispatch exactly, case for case, invoking the
   corresponding `lemma_sound_X` on the recursively-obtained
   induction hypotheses. *)
val lemma_compute_info_sound (#a:eqtype) (sl:seq_lit a) (e:expr)
  : Lemma (ensures info_matches #a (compute_info sl e) (to_lang sl e))


val lemma_union_cong (#a:eqtype) (l1 l1' l2 l2':lang a)
  : Lemma (requires equiv l1 l1' /\ equiv l2 l2') (ensures equiv (re_union l1 l2) (re_union l1' l2'))

val lemma_inter_cong (#a:eqtype) (l1 l1' l2 l2':lang a)
  : Lemma (requires equiv l1 l1' /\ equiv l2 l2') (ensures equiv (re_inter l1 l2) (re_inter l1' l2'))

val lemma_compl_cong (#a:eqtype) (l l':lang a)
  : Lemma (requires equiv l l') (ensures equiv (re_compl l) (re_compl l'))

val lemma_diff_cong (#a:eqtype) (l1 l1' l2 l2':lang a)
  : Lemma (requires equiv l1 l1' /\ equiv l2 l2') (ensures equiv (re_diff l1 l2) (re_diff l1' l2'))

val lemma_xor_cong (#a:eqtype) (l1 l1' l2 l2':lang a)
  : Lemma (requires equiv l1 l1' /\ equiv l2 l2') (ensures equiv (re_xor l1 l2) (re_xor l1' l2'))

val lemma_concat_cong (#a:eqtype) (l1 l1' l2 l2':lang a)
  : Lemma (requires equiv l1 l1' /\ equiv l2 l2') (ensures equiv (re_concat l1 l2) (re_concat l1' l2'))

val lemma_pow_cong (#a:eqtype) (l l':lang a) (n:nat)
  : Lemma (requires equiv l l') (ensures equiv (re_pow l n) (re_pow l' n))

val lemma_star_cong (#a:eqtype) (l l':lang a)
  : Lemma (requires equiv l l') (ensures equiv (re_star l) (re_star l'))

val lemma_plus_cong (#a:eqtype) (l l':lang a)
  : Lemma (requires equiv l l') (ensures equiv (re_plus l) (re_plus l'))

val lemma_opt_cong (#a:eqtype) (l l':lang a)
  : Lemma (requires equiv l l') (ensures equiv (re_opt l) (re_opt l'))

val lemma_reverse_cong (#a:eqtype) (l l':lang a)
  : Lemma (requires equiv l l') (ensures equiv (re_reverse l) (re_reverse l'))

val lemma_loop_cong (#a:eqtype) (l l':lang a) (lo hi:nat)
  : Lemma (requires equiv l l') (ensures equiv (re_loop l lo hi) (re_loop l' lo hi))

val lemma_loop_lo_cong (#a:eqtype) (l l':lang a) (lo:nat)
  : Lemma (requires equiv l l') (ensures equiv (re_loop_lo l lo) (re_loop_lo l' lo))

let compatible (#a:eqtype) (sl sl':seq_lit a) : prop =
  same_classification sl sl' /\ sl.char_le == sl'.char_le

let same_interpreted (oi oi':option info) : prop =
  match oi, oi' with
  | Some i, Some i' -> i.interpreted == i'.interpreted
  | None, None -> True
  | _, _ -> False

let langs_equiv_opt (#a:eqtype) (ol ol':option (lang a)) : prop =
  match ol, ol' with
  | Some l, Some l' -> equiv l l'
  | None, None -> True
  | _, _ -> False

let is_interpreted (oi:option info) : bool =
  match oi with
  | Some i -> i.interpreted
  | None -> false

(* The main groundness theorem: for `compatible` `sl`/`sl'`,
   `compute_info`'s `interpreted` flag agrees between them (it only
   ever depends on `classify`), and whenever that flag is `true`,
   `to_lang sl e` and `to_lang sl' e` denote the same (equivalent)
   language -- i.e. `interpreted` really does certify
   model-independence, exactly the property `rex::is_ground` is
   relied on for in `seq_rewriter.cpp`'s ground-regex bisimulation
   shortcut (`mk_eq_core`). The induction mirrors `compute_info`'s/
   `to_lang`'s dispatch exactly, as in `lemma_compute_info_sound`. *)
val lemma_compute_info_interpreted_sound (#a:eqtype) (sl sl':seq_lit a) (e:expr)
  : Lemma (requires compatible sl sl')
          (ensures same_interpreted (compute_info sl e) (compute_info sl' e) /\
                   (is_interpreted (compute_info sl e) ==> langs_equiv_opt #a (to_lang sl e) (to_lang sl' e)))
