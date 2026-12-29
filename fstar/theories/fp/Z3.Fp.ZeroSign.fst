module Z3.Fp.ZeroSign

(* ----------------------------------------------------------------- *)
(* The "kind" of a float result once it is known to be some zero      *)
(* (i.e. the case already isolated by `x = 0` together with the       *)
(* exact-round-trip equation and the `not(isnan result)` assertion).  *)
(* ----------------------------------------------------------------- *)

let lemma_old_constraint_is_vacuous ()
  : Lemma (forall (z:zkind). old_constraint z)
  = ()

(* Reproduction of the reported bug: `result = nzero` together with    *)
(* the current constraint is SATISFIABLE, even though `ieee_ground_    *)
(* truth` is violated -- i.e. the current encoding admits an invalid    *)
(* model, exactly #7431's symptom. *)
let lemma_old_constraint_admits_invalid_model ()
  : Lemma (old_constraint NZero /\ ~(ieee_ground_truth NZero))
  = ()

(* ----------------------------------------------------------------- *)
(* The FIX: replace the disjunction with the single equation           *)
(* `result = pzero` (dropping the `nzero` disjunct unconditionally,     *)
(* for every rounding mode -- there is no mode-dependent case here,     *)
(* since the input `x = 0` carries no sign to round from).              *)
(* ----------------------------------------------------------------- *)

let lemma_new_constraint_sound ()
  : Lemma (forall (z:zkind). new_constraint z ==> ieee_ground_truth z)
  = ()

(* The fix is strictly stronger than the current constraint: every     *)
(* `z` satisfying `new_constraint` also satisfies `old_constraint`,     *)
(* but not conversely (`NZero` is a counterexample to the converse).    *)
let lemma_new_constraint_stronger ()
  : Lemma ((forall (z:zkind). new_constraint z ==> old_constraint z) /\
           (old_constraint NZero /\ ~(new_constraint NZero)))
  = ()

(* The fix does not lose the genuine witness: `result = pzero` (the    *)
(* only IEEE-754-correct answer) remains satisfiable under it. *)
let lemma_new_constraint_complete ()
  : Lemma (new_constraint PZero)
  = ()

(* ----------------------------------------------------------------- *)
(* Capstone: the fix is exactly "replace `old_constraint` by `new_     *)
(* constraint`" -- i.e. `new_constraint` is the unique strengthening    *)
(* of `old_constraint` that both (a) is implied by, and implies,        *)
(* `ieee_ground_truth`, and (b) is satisfiable (nonempty). This          *)
(* confirms there is no weaker repair than "always +0": any predicate   *)
(* strictly between `new_constraint` and `old_constraint` on a two-      *)
(* element domain does not exist (there is no third `zkind` value       *)
(* to admit partially), so "x = 0 -> result = pzero" is the minimal,     *)
(* and only, correct fix.                                               *)
(* ----------------------------------------------------------------- *)

let lemma_fix_is_minimal_and_unique ()
  : Lemma (forall (p:zkind -> bool).
             (forall z. p z ==> old_constraint z) /\     // p refines old_constraint
             (forall z. p z ==> ieee_ground_truth z) /\   // p is sound w.r.t. ground truth
             (exists z. p z)                              // p is satisfiable
             ==> (forall z. p z <==> new_constraint z))
  = ()
