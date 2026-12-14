module Z3.Arith.Real.RewriteCastComparisonTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module B = Z3.Arith.Real.RewriteBoundTests
module P = Z3.Arith.Real.RewriteCastComparison
module R = Z3.Proof.Clause
module RC = Z3.Arith.Real.RewriteCast
module RL = Z3.Arith.Real.Semantics

let pairs (variant:nat) : expr & expr =
  let rx, ry = RC.to_real B.x, RC.to_real B.y in
  let diff = P.difference B.x B.y in
  match variant with
  | 0 -> B.le rx ry, B.le diff B.zero
  | 1 -> B.lt rx ry, B.lt diff B.zero
  | 2 -> B.ge rx ry, B.ge diff B.zero
  | 3 -> B.gt rx ry, B.gt diff B.zero
  | 4 -> R.mk_eq_expr rx ry, R.mk_eq_expr diff B.zero
  | 5 -> B.le (RC.to_real (B.add B.x B.y)) ry, B.le (P.difference (B.add B.x B.y) B.y) B.zero
  | 6 -> B.le rx ry, B.lt diff B.zero
  | 7 -> B.le rx ry, B.le diff B.minus_one
  | 8 -> B.le rx ry, B.le (P.difference B.y B.x) B.zero
  | 9 -> B.le (App { RL.to_real_decl with interp = None } [B.x]) ry, B.le diff B.zero
  | 10 ->
    let bad = App { RL.to_int_decl with int_params = [1] } [rx] in
    B.le rx ry, B.le (B.add bad (B.mul B.minus_one (P.roundtrip B.y))) B.zero
  | _ -> B.le rx ry, B.le (B.add (P.roundtrip B.x) (P.roundtrip B.y)) B.zero

let comparisons ()
  : Lemma (P.check [] (fst (pairs 0)) (snd (pairs 0)) /\
           P.check [] (fst (pairs 1)) (snd (pairs 1)) /\
           P.check [] (fst (pairs 2)) (snd (pairs 2)) /\
           P.check [] (fst (pairs 3)) (snd (pairs 3)) /\
           P.check [] (fst (pairs 4)) (snd (pairs 4)) /\
           P.check [] (fst (pairs 5)) (snd (pairs 5))) =
  assert_norm (P.check [] (fst (pairs 0)) (snd (pairs 0)));
  assert_norm (P.check [] (fst (pairs 1)) (snd (pairs 1)));
  assert_norm (P.check [] (fst (pairs 2)) (snd (pairs 2)));
  assert_norm (P.check [] (fst (pairs 3)) (snd (pairs 3)));
  assert_norm (P.check [] (fst (pairs 4)) (snd (pairs 4)));
  assert_norm (P.check [] (fst (pairs 5)) (snd (pairs 5)))

let refusals ()
  : Lemma (not (P.check [] (fst (pairs 6)) (snd (pairs 6))) /\
           not (P.check [] (fst (pairs 7)) (snd (pairs 7))) /\
           not (P.check [] (fst (pairs 8)) (snd (pairs 8))) /\
           not (P.check [] (fst (pairs 9)) (snd (pairs 9))) /\
           not (P.check [] (fst (pairs 10)) (snd (pairs 10))) /\
           not (P.check [] (fst (pairs 11)) (snd (pairs 11)))) =
  assert_norm (not (P.check [] (fst (pairs 6)) (snd (pairs 6))));
  assert_norm (not (P.check [] (fst (pairs 7)) (snd (pairs 7))));
  assert_norm (not (P.check [] (fst (pairs 8)) (snd (pairs 8))));
  assert_norm (not (P.check [] (fst (pairs 9)) (snd (pairs 9))));
  assert_norm (not (P.check [] (fst (pairs 10)) (snd (pairs 10))));
  assert_norm (not (P.check [] (fst (pairs 11)) (snd (pairs 11))))
