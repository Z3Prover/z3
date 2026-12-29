module Z3.Fp.ToRealSign

open FStar.Real

(* ----------------------------------------------------------------- *)
(* Abstract real-number spec: only the facts actually used below.    *)
(* A symbolic power of 2 (whatever base-2 exponent arithmetic Z3      *)
(* reconstructs it with) is some strictly positive real; that is all *)
(* the sign argument needs.                                           *)
(* ----------------------------------------------------------------- *)

let lemma_to_real_sign_pos (rsig pw: real)
  : Lemma (requires (1.0R <=. rsig /\ rsig <. 2.0R /\ pw >. 0.0R))
          (ensures  (to_real_shape Pos rsig pw >. 0.0R))
  = ()

let lemma_to_real_sign_neg (rsig pw: real)
  : Lemma (requires (1.0R <=. rsig /\ rsig <. 2.0R /\ pw >. 0.0R))
          (ensures  (to_real_shape Neg rsig pw <. 0.0R))
  = ()

(* ----------------------------------------------------------------- *)
(* 2. Composition through RTN rounding and to_int, at spec level.     *)
(*    Modelled abstractly: `rtn` rounds towards -infinity (its result *)
(*    never exceeds its argument); `to_int` floors (its result never  *)
(*    exceeds its argument). Composing two "never increases" maps     *)
(*    with a non-positive input yields a non-positive output.         *)
(* ----------------------------------------------------------------- *)

let lemma_compose_nonpos (rtn to_int_f: real -> real) (x: real)
  : Lemma (requires (never_increases rtn /\ never_increases to_int_f /\ x <=. 0.0R))
          (ensures  (to_int_f (rtn x) <=. 0.0R))
  = ()

(* The repro's full composed expression, `F <= 0`: *)
let repro_is_unsat (rtn to_int_f : real -> real) (x : real)
  : Lemma (requires (never_increases rtn /\ never_increases to_int_f /\ x <=. 0.0R))
          (ensures  (~ (to_int_f (rtn x) >. 0.0R)))
  = lemma_compose_nonpos rtn to_int_f x

(* ----------------------------------------------------------------- *)
(* 3. The fix is a sound (non-restricting) redundant assertion: for   *)
(*    every `sgn`/`rsig`/`pw` satisfying `to_real_shape`'s own         *)
(*    preconditions, the fix's two implications both hold -- so       *)
(*    asserting them changes no satisfying assignment, it only        *)
(*    exposes a fact the backend already had to reconstruct the hard  *)
(*    way.                                                             *)
(* ----------------------------------------------------------------- *)

let fix_holds (sgn: sign) (rsig pw: real)
  : Lemma (requires (1.0R <=. rsig /\ rsig <. 2.0R /\ pw >. 0.0R))
          (ensures ((sgn = Neg ==> to_real_shape sgn rsig pw <. 0.0R) /\
                    (sgn = Pos ==> to_real_shape sgn rsig pw >. 0.0R)))
  = ()

(* Sanity: the fix is not vacuous -- both branches are reachable, and *)
(* the two conclusions place the result on opposite sides of 0 (a real *)
(* encoding bug could not satisfy both for the same model). *)
let lemma_fix_branches_exclusive (rsig pw: real)
  : Lemma (requires (1.0R <=. rsig /\ rsig <. 2.0R /\ pw >. 0.0R))
          (ensures (to_real_shape Pos rsig pw >. 0.0R /\ to_real_shape Neg rsig pw <. 0.0R))
  = ()
