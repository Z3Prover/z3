module Z3FocusedBvRewrite

#set-options "--fuel 3 --ifuel 1 --z3rlimit 100"

open Z3AstTheory
module B = Z3BvSyntax
module BV = Z3SortedBv
module D = Z3ExprScope
module V = Z3DatatypeValue
module U = FStar.UInt
module M = FStar.Math.Lemmas

let multiply_one (e:expr) : option expr =
  match e with
  | App f [x; y] ->
    (match B.arith f [x; y], B.numeral y with
     | Some (w, op), Some (q, n) ->
       if op = B.op_mul && w = q && n = 1 then Some x else None
     | _, _ -> None)
  | _ -> None

let check (a b:expr) : bool =
  if not (Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
          D.scoped [] a && D.scoped [] b) then false
  else B.word_rewrite a = Some b || B.word_rewrite b = Some a || B.equivalent a b ||
       multiply_one a = Some b || multiply_one b = Some a

let lemma_multiply_one (number:expr -> GTot int) (a b:expr)
  : Lemma (requires BV.add_model number /\ BV.arith_model number /\
                    D.scoped [] a /\ multiply_one a == Some b)
          (ensures get_sort a == get_sort b /\ number a == number b) =
  match a with
  | App f [x; y] ->
    let w, _ = Some?.v (B.arith f [x; y]) in
    assert (B.arith f [x; y] == Some (w, B.op_mul) /\ B.numeral y == Some (w, 1) /\ b == x);
    assert (number y == 1);
    assert (number a == B.calculate_nary w B.op_mul (BV.expression_words number w [x; y]));
    M.small_mod (number x) (pow2 w);
    M.small_mod (number y) (pow2 w);
    assert (number a == (number x * number y) % pow2 w)
  | _ -> ()

let lemma_check (#base:sort -> Type0) (sigma:V.signature)
                (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                (project:(s:sort -> V.value base sigma s -> GTot int))
                (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (a b:expr)
  : Lemma (requires check a b /\
                    BV.order_model (BV.typed_number sigma i rho project) (BV.typed_truth sigma i rho bproject) /\
                    BV.complement_model (BV.typed_number sigma i rho project) /\
                    BV.arith_model (BV.typed_number sigma i rho project) /\
                    BV.word_reflection sigma i rho project /\ BV.boolean_reflection sigma i rho bproject)
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b) =
  if B.word_rewrite a = Some b then BV.lemma_word_rewrite_typed sigma i rho project bproject a b
  else if B.word_rewrite b = Some a then BV.lemma_word_rewrite_typed sigma i rho project bproject b a
  else if B.equivalent a b then BV.lemma_equivalent_typed sigma i rho project a b
  else (
    let source, target = if multiply_one a = Some b then a, b else b, a in
    lemma_multiply_one (BV.typed_number sigma i rho project) source target;
    match source with
    | App f [x; y] ->
      let w, _ = Some?.v (B.arith f [x; y]) in
      assert (get_sort source == B.bv_sort w /\ get_sort target == B.bv_sort w)
    | _ -> ())
