module Z3.Arith.Syntax

#set-options "--smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open FStar.Real
open FStar.List.Tot
open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Clause
module S = Z3.Proof.Clause
module BS = Z3.Bool.Syntax
module A = Z3.Arith.Linear.Syntax
module E = Z3.Arith.Polynomial
module P = Z3.Arith.Linear.Semantics
module L = FStar.List.Tot

let lemma_zero_polynomial (p:A.poly) (rho:expr -> real)
  : Lemma (requires zero_polynomial p) (ensures P.value p rho == 0.0R) =
  P.lemma_collect p.mono [] rho;
  P.lemma_all_zero (P.collect p.mono []) rho

let lemma_same_polynomial (p q:A.poly) (x y:real) (rho:expr -> real)
  : Lemma (requires same_polynomial p q /\ E.denotes p x rho /\ E.denotes q y rho)
          (ensures x == y) =
  E.lemma_denotes_negative q y rho;
  E.lemma_denotes_add p (P.scale (-1) 1 q) x (0.0R -. y) rho;
  lemma_zero_polynomial (P.add p (P.scale (-1) 1 q)) rho;
  assert (of_int (P.add p (P.scale (-1) 1 q)).denom >. 0.0R)

let lemma_denotes_zero (p:A.poly) (x:real) (rho:expr -> real)
  : Lemma (requires E.denotes p x rho)
          (ensures P.value p rho == 0.0R <==> x == 0.0R) =
  assert (of_int p.denom >. 0.0R);
  assert (P.value p rho == of_int p.denom *. x)

let lemma_scaled_signs (a b x y:real)
  : Lemma (requires ~(a == 0.0R) /\ ~(b == 0.0R) /\ b *. x == a *. y)
          (ensures (x == 0.0R <==> y == 0.0R) /\
                   ((a >. 0.0R <==> b >. 0.0R) ==>
                    (x <. 0.0R <==> y <. 0.0R) /\
                    (x <=. 0.0R <==> y <=. 0.0R))) =
  if a >. 0.0R then () else ()

let lemma_proportional_polynomial (positive:bool) (p q:A.poly) (rho:expr -> real)
  : Lemma (requires proportional_polynomial positive p q)
          (ensures (P.value p rho == 0.0R <==> P.value q rho == 0.0R) /\
                   (positive ==>
                    (P.value p rho <. 0.0R <==> P.value q rho <. 0.0R) /\
                    (P.value p rho <=. 0.0R <==> P.value q rho <=. 0.0R))) =
  let a, e = Some?.v (first_nonzero (P.collect p.mono [])) in
  let b = coefficient e (P.collect q.mono []) in
  let raw_p = { p with denom = 1 } in
  let raw_q = { q with denom = 1 } in
  let x = P.value p rho in
  let y = P.value q rho in
  P.lemma_scale b 1 raw_p rho;
  P.lemma_scale a 1 raw_q rho;
  lemma_same_polynomial (P.scale b 1 raw_p) (P.scale a 1 raw_q)
                        (of_int b *. x) (of_int a *. y) rho;
  lemma_scaled_signs (of_int a) (of_int b) x y

let lemma_equation_polynomials (p q:A.poly) (rho:expr -> real)
  : Lemma (requires same_polynomial p q || same_polynomial p (P.scale (-1) 1 q) ||
                    proportional_polynomial false p q)
          (ensures P.value p rho == 0.0R <==> P.value q rho == 0.0R) =
  if proportional_polynomial false p q then lemma_proportional_polynomial false p q rho
  else (
    let x = P.value p rho /. of_int p.denom in
    let y = P.value q rho /. of_int q.denom in
    assert (of_int p.denom >. 0.0R /\ of_int q.denom >. 0.0R);
    assert (E.denotes p x rho /\ E.denotes q y rho);
    if same_polynomial p q then lemma_same_polynomial p q x y rho
    else (
      E.lemma_denotes_negative q y rho;
      lemma_same_polynomial p (P.scale (-1) 1 q) x (0.0R -. y) rho);
    assert (x == 0.0R <==> y == 0.0R);
    lemma_denotes_zero p x rho;
    lemma_denotes_zero q y rho)

let lemma_constant_truth (p:A.contribution) (rho:expr -> real) (b:bool)
  : Lemma (requires constant_truth p == Some b)
          (ensures P.holds p rho <==> b) =
  P.lemma_collect p.poly.mono [] rho;
  P.lemma_all_zero (P.collect p.poly.mono []) rho

let lemma_same_constraint (p q:A.contribution) (rho:expr -> real)
  : Lemma (requires same_constraint p q)
          (ensures P.holds p rho <==> P.holds q rho) =
  match constant_truth p, constant_truth q with
  | Some x, Some y ->
    lemma_constant_truth p rho x;
    lemma_constant_truth q rho y
  | _, _ ->
    if proportional_polynomial true p.poly q.poly then
      lemma_proportional_polynomial true p.poly q.poly rho
    else (
      let x = P.value p.poly rho /. of_int p.poly.denom in
      let y = P.value q.poly rho /. of_int q.poly.denom in
      assert (E.denotes p.poly x rho /\ E.denotes q.poly y rho);
      lemma_same_polynomial p.poly q.poly x y rho;
      assert (of_int p.poly.denom >. 0.0R /\ of_int q.poly.denom >. 0.0R))

let lemma_scaled_relation (positive:bool) (rel:A.relation) (d:pos) (v x y:real)
  : Lemma (requires rel <> A.Eq /\ v == of_int d *. E.difference positive rel x y)
          (ensures
            (if (if positive then rel = A.Lt || rel = A.Gt else rel = A.Le || rel = A.Ge)
             then v <. 0.0R else v <=. 0.0R) <==>
            (if positive then E.numeric_relation rel x y else ~(E.numeric_relation rel x y))) =
  assert (of_int d >. 0.0R);
  match rel with
  | A.Le | A.Lt | A.Ge | A.Gt | A.Eq -> if positive then () else ()
