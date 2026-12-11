module Z3.Preprocessing.ElimMonotone

#set-options "--z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open FStar.Real
open FStar.List.Tot
module C = FStar.Classical
module ID = FStar.IndefiniteDescription

(* Value-level audit of elim_monotone.cpp, not a translation of its AST
   traversal. Rows denote the parser's collected affine polynomials. *)

let lemma_put_real_wf (s:signature) (m:model) (x:nat) (r:real)
  : Lemma (requires wf_model s m /\ s x == RealSort)
          (ensures wf_model s (put_real m x r) /\
                   (forall (y:nat). y <> x ==> put_real m x r y == m y)) =
  let at (y:nat) : Lemma (has_sort (put_real m x r y) (s y)) =
    if y = x then () else ()
  in C.forall_intro at

let rec lemma_row_split (x:nat) (ts:list (nat & real)) (m:model)
  : Lemma (sum ts m == coefficient x ts *. real_at m x +. residual x ts m)
          (decreases ts) =
  match ts with
  | [] -> ()
  | (y, _) :: tail ->
    lemma_row_split x tail m;
    if y = x then () else ()

let rec lemma_residual_update (x:nat) (ts:list (nat & real)) (m:model) (v:real)
  : Lemma (residual x ts (put_real m x v) == residual x ts m)
          (decreases ts) =
  match ts with
  | [] -> ()
  | (y, _) :: tail ->
    lemma_residual_update x tail m v;
    if y = x then () else ()

let rec lemma_erase_well_sorted (s:signature) (x:nat) (positive:bool) (f:formula)
  : Lemma (requires well_sorted s f)
          (ensures well_sorted s (erase x positive f))
          (decreases f) =
  match f with
  | Literal _ | Boolean _ -> ()
  | Compare r -> if involved x r then () else ()
  | Not p -> lemma_erase_well_sorted s x (not positive) p
  | And p q | Or p q ->
    lemma_erase_well_sorted s x positive p;
    lemma_erase_well_sorted s x positive q
  | Implies p q ->
    lemma_erase_well_sorted s x (not positive) p;
    lemma_erase_well_sorted s x positive q
  | Ite _ p q ->
    lemma_erase_well_sorted s x positive p;
    lemma_erase_well_sorted s x positive q

let rec lemma_bounded_weaken (increase:bool) (a b:real) (bs:list real)
  : Lemma (requires bounded increase a bs /\ (if increase then a <=. b else b <=. a))
          (ensures bounded increase b bs)
          (decreases bs) =
  match bs with [] -> () | _ :: tail -> lemma_bounded_weaken increase a b tail

let rec lemma_extreme (increase:bool) (bs:list real)
  : Lemma (bounded increase (extreme increase bs) bs)
          (decreases bs) =
  match bs with
  | [] | [_] -> ()
  | _ :: tail ->
    lemma_extreme increase tail;
    lemma_bounded_weaken increase (extreme increase tail) (extreme increase bs) tail

let rec lemma_bounded_append (increase:bool) (v:real) (xs ys:list real)
  : Lemma (bounded increase v (xs @ ys) <==>
           bounded increase v xs /\ bounded increase v ys)
          (decreases xs) =
  match xs with [] -> () | _ :: tail -> lemma_bounded_append increase v tail ys

let rec lemma_independent_update (x:nat) (f:formula) (m:model) (v:real)
  : Lemma (requires independent x f)
          (ensures holds f (put_real m x v) <==> holds f m)
          (decreases f) =
  match f with
  | Literal _ | Boolean _ -> ()
  | Compare r ->
    lemma_row_split x r.terms m;
    lemma_row_split x r.terms (put_real m x v);
    lemma_residual_update x r.terms m v
  | Not p -> lemma_independent_update x p m v
  | And p q | Or p q | Implies p q ->
    lemma_independent_update x p m v;
    lemma_independent_update x q m v
  | Ite c p q ->
    lemma_independent_update x c m v;
    lemma_independent_update x p m v;
    lemma_independent_update x q m v

let rec lemma_weakening (x:nat) (positive:bool) (f:formula) (m:model)
  : Lemma (if positive then holds f m ==> holds (erase x positive f) m
           else holds (erase x positive f) m ==> holds f m)
          (decreases f) =
  match f with
  | Literal _ | Boolean _ -> ()
  | Compare r -> if involved x r then () else ()
  | Not p -> lemma_weakening x (not positive) p m
  | And p q | Or p q ->
    lemma_weakening x positive p m;
    lemma_weakening x positive q m
  | Implies p q ->
    lemma_weakening x (not positive) p m;
    lemma_weakening x positive q m
  | Ite _ p q ->
    lemma_weakening x positive p m;
    lemma_weakening x positive q m

let lemma_row_witness (x:nat) (increase positive:bool) (r:row) (m:model) (cap:real)
  : Lemma (requires involved x r /\ row_allowed x increase positive r /\
                     (if increase then bound x r m <=. cap else cap <=. bound x r m))
          (ensures (row_holds r (put_real m x
                     (cap +. (if increase then 1.0R else 0.0R -. 1.0R)))) <==> positive == true) =
  let c = coefficient x r.terms in
  let rest = r.constant +. residual x r.terms m in
  let b = bound x r m in
  let v = cap +. (if increase then 1.0R else 0.0R -. 1.0R) in
  lemma_row_split x r.terms (put_real m x v);
  lemma_residual_update x r.terms m v;
  assert (c *. b +. rest == 0.0R);
  assert (row_value r (put_real m x v) == c *. (v -. b));
  ()

let rec lemma_lift_context (x:nat) (increase positive:bool) (f:formula)
                          (m:model) (cap:real)
  : Lemma (requires allowed x increase positive f /\ bounded increase cap (bounds x f m))
          (ensures holds f (put_real m x (cap +. (if increase then 1.0R else 0.0R -. 1.0R)))
                   <==> holds (erase x positive f) m)
          (decreases f) =
  let v = cap +. (if increase then 1.0R else 0.0R -. 1.0R) in
  match f with
  | Literal _ | Boolean _ -> ()
  | Compare r ->
    if involved x r then lemma_row_witness x increase positive r m cap
    else (
      lemma_row_split x r.terms m;
      lemma_row_split x r.terms (put_real m x v);
      lemma_residual_update x r.terms m v)
  | Not p -> lemma_lift_context x increase (not positive) p m cap
  | And p q | Or p q ->
    lemma_bounded_append increase cap (bounds x p m) (bounds x q m);
    lemma_lift_context x increase positive p m cap;
    lemma_lift_context x increase positive q m cap
  | Implies p q ->
    lemma_bounded_append increase cap (bounds x p m) (bounds x q m);
    lemma_lift_context x increase (not positive) p m cap;
    lemma_lift_context x increase positive q m cap
  | Ite c p q ->
    lemma_independent_update x c m v;
    lemma_bounded_append increase cap (bounds x p m) (bounds x q m);
    lemma_lift_context x increase positive p m cap;
    lemma_lift_context x increase positive q m cap

let rec lemma_reconstruction_frame (steps:list step) (f:formula) (m:model) (y:nat)
  : Lemma (requires untouched steps y)
          (ensures reconstruct steps f m y == m y)
          (decreases steps) =
  match steps with
  | [] -> ()
  | (x, _) :: tail -> lemma_reconstruction_frame tail (erase x true f) m y

let rec lemma_chain_well_sorted (s:signature) (steps:list step) (f:formula)
  : Lemma (requires well_sorted s f)
          (ensures well_sorted s (simplify steps f))
          (decreases steps) =
  match steps with
  | [] -> ()
  | (x, _) :: tail ->
    lemma_erase_well_sorted s x true f;
    lemma_chain_well_sorted s tail (erase x true f)

let rec lemma_chain_weakening (steps:list step) (f:formula) (m:model)
  : Lemma (holds f m ==> holds (simplify steps f) m)
          (decreases steps) =
  match steps with
  | [] -> ()
  | (x, _) :: tail ->
    lemma_weakening x true f m;
    lemma_chain_weakening tail (erase x true f) m

let rec lemma_chain_reconstruction (s:signature) (steps:list step) (f:formula) (m:model)
  : Lemma (requires valid s steps f /\ wf_model s m)
          (ensures wf_model s (reconstruct steps f m) /\
                   (holds f (reconstruct steps f m) <==> holds (simplify steps f) m))
          (decreases steps) =
  match steps with
  | [] -> ()
  | (x, increase) :: tail ->
    lemma_chain_reconstruction s tail (erase x true f) m;
    let n = reconstruct tail (erase x true f) m in
    let bs = bounds x f n in
    lemma_extreme increase bs;
    lemma_lift_context x increase true f n (extreme increase bs);
    lemma_put_real_wf s n x (witness x increase f n)

let lemma_equisatisfiable (s:signature) (steps:list step) (f:formula)
  : Lemma (requires valid s steps f)
          (ensures satisfiable s f <==> satisfiable s (simplify steps f)) =
  let forward (m:model)
    : Lemma ((wf_model s m /\ holds f m) ==> satisfiable s (simplify steps f)) =
    lemma_chain_weakening steps f m
  in
  let backward (m:model)
    : Lemma ((wf_model s m /\ holds (simplify steps f) m) ==> satisfiable s f) =
    let complete (_: (wf_model s m /\ holds (simplify steps f) m))
      : Lemma (satisfiable s f) =
      lemma_chain_reconstruction s steps f m;
      C.exists_intro (fun n -> wf_model s n /\ holds f n) (reconstruct steps f m)
    in C.impl_intro complete
  in
  C.forall_to_exists forward;
  C.forall_to_exists backward

(* Refutation of a stronger, incorrect specification: the identity model
   converter does not preserve models in the reverse direction. *)
let lemma_identity_model_counterexample ()
  : Lemma (wf_model all_reals zero_model /\
           allowed 0 true true example /\
           holds (erase 0 true example) zero_model /\
           ~(holds example zero_model)) = ()

let lemma_strict_slack_is_necessary ()
  : Lemma (~(row_holds
      { terms = [(0, 0.0R -. 1.0R)]; constant = 0.0R; strict = true }
      (put_real zero_model 0 0.0R))) = ()

let lemma_mixed_direction_is_rejected ()
  : Lemma (~(allowed 0 true true
      (And example (Compare { terms = [(0, 1.0R)]; constant = 0.0R; strict = true }))) /\
           ~(allowed 0 false true
      (And example (Compare { terms = [(0, 1.0R)]; constant = 0.0R; strict = true })))) = ()

let lemma_ite_condition_is_not_eliminable ()
  : Lemma (~(allowed 0 true true (Ite example (Literal true) (Literal false)))) = ()
