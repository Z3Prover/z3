module Z3.Bv.ShiftCompose

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module L = Z3.Bv.Linear
module S = Z3.Bv.Slice
module A = Z3.Bv.ShiftArithmetic

#push-options "--fuel 6"
private let lemma_choice_shape (e c t u:expr)
  : Lemma (requires D.scoped [] e /\ B.ite_parts e == Some (c, t, u))
          (ensures D.scoped [] c /\ D.scoped [] t /\ D.scoped [] u /\
                   get_sort c == bool_sort /\ get_sort t == get_sort u /\
                   e == App (B.term_ite_decl (get_sort t)) [c; t; u])
  =
  match e with App _ [_; _; _] -> () | _ -> ()

private let lemma_shape (a b:expr) (d:reduction)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ parts a b == Some d)
          (ensures d.width <= 4096 /\
                   get_sort a == B.bv_sort d.width /\ get_sort b == B.bv_sort d.width /\
                   D.scoped [] d.inner /\ D.scoped [] d.sum /\ D.scoped [] d.shifted /\
                   D.scoped [] d.first /\ D.scoped [] d.second /\
                   get_sort d.first == B.bv_sort d.width /\
                   get_sort d.second == B.bv_sort d.width /\ get_sort d.sum == B.bv_sort d.width /\
                   get_sort d.shifted == B.bv_sort d.width /\
                   S.classify a == Some (d.width, S.VariableShift S.Left d.width d.second d.inner) /\
                   S.classify d.inner == Some (d.width, S.VariableShift S.Left d.width d.first d.operand) /\
                   S.classify d.shifted == Some (d.width, S.VariableShift S.Left d.width d.sum d.operand) /\
                   d.condition == B.unsigned d.width B.op_ule d.first d.sum /\
                   b == App (B.term_ite_decl (B.bv_sort d.width))
                            [d.condition; d.shifted; B.literal d.width 0] /\
                   (match d.sum with
                    | App f [x; y] -> x == d.first /\ y == d.second /\
                      L.classify f [x; y] == Some (d.width, L.Add)
                    | _ -> False))
  =
  match S.classify a with
  | Some (_, S.VariableShift S.Left _ _ inner) ->
    (match S.classify inner, B.ite_parts b with
     | Some (_, S.VariableShift S.Left _ _ _), Some (_, shifted, _) ->
       (match S.classify shifted with
        | Some (_, S.VariableShift S.Left _ sum _) ->
          (match sum with
           | App _ [_; _] ->
             lemma_choice_shape b d.condition d.shifted (B.literal d.width 0);
             S.lemma_classify a d.width (S.VariableShift S.Left d.width d.second d.inner);
             S.lemma_classify d.inner d.width (S.VariableShift S.Left d.width d.first d.operand);
             assert (D.scoped [] d.shifted);
             S.lemma_classify d.shifted d.width (S.VariableShift S.Left d.width d.sum d.operand)
           | _ -> ())
        | _ -> ())
     | _ -> ())
  | _ -> ()
#pop-options

let lemma_width a b =
  if Some? (parts a b) then lemma_shape a b (Some?.v (parts a b))
  else lemma_shape b a (Some?.v (parts b a))

private let lemma_sum (number:expr -> GTot int) (f:func_decl) (x y:expr) (w:pos)
  : Lemma (requires L.model number /\ D.scoped [] (App f [x; y]) /\
                    L.classify f [x; y] == Some (w, L.Add))
          (ensures number (App f [x; y]) == (number x + number y) % pow2 w)
  =
  L.lemma_application number f [x; y] w L.Add;
  assert (L.numbers [] number == []);
  assert (L.numbers [y] number == [number y]);
  assert (L.numbers [x; y] number == [number x; number y]);
  assert (L.isum [] == 0);
  assert (L.isum [number y] == number y);
  assert (L.isum [number x; number y] == number x + number y)

private let lemma_guard (number:expr -> GTot int) (truth:expr -> GTot bool) (w:pos) (x y:expr)
  : Lemma (requires BV.order_model number truth /\ w <= 4096 /\
                    D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w)
          (ensures D.scoped [] (B.unsigned w B.op_ule x y) /\
                   truth (B.unsigned w B.op_ule x y) == (number x <= number y))
  =
  BV.lemma_unsigned_shape w B.op_ule x y;
  BV.lemma_unsigned_parts number truth (B.unsigned w B.op_ule x y)
    {B.width = w; B.relation = B.op_ule; B.lhs = x; B.rhs = y};
  assert_norm (B.unsigned_value B.op_ule (number x) (number y) == (number x <= number y))

private let lemma_parts (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires BV.order_model number truth /\ BV.choice_model number truth /\
                    L.model number /\ S.model number /\ D.scoped [] a /\ D.scoped [] b /\
                    Some? (parts a b))
          (ensures get_sort a == get_sort b /\ number a == number b)
  =
  let d = Some?.v (parts a b) in
  lemma_shape a b d;
  BV.lemma_literal number truth d.width 0;
  lemma_guard number truth d.width d.first d.sum;
  assert (truth d.condition == (number d.first <= number d.sum))
    by (FStar.Tactics.V2.smt_sync' 0 0);
  assert (number b == (if truth d.condition then number d.shifted else 0));
  assert (BV.range_model number);
  assert (0 <= number d.first /\ number d.first < pow2 d.width /\
          0 <= number d.second /\ number d.second < pow2 d.width /\ 0 <= number d.sum);
  A.lemma_left_value number a d.second d.inner d.width;
  A.lemma_left_value number d.inner d.first d.operand d.width;
  A.lemma_left_value number d.shifted d.sum d.operand d.width;
  (match d.sum with
   | App f [x; y] -> lemma_sum number f x y d.width
   | _ -> ());
  assert (number d.sum == (number d.first + number d.second) % pow2 d.width);
  A.lemma_compose d.width (number d.operand) (number d.first) (number d.second);
  assert (number a == number b) by (FStar.Tactics.V2.smt_sync' 0 0)

let lemma_check number truth a b =
  if Some? (parts a b) then lemma_parts number truth a b else lemma_parts number truth b a
