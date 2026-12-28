module Z3.Bv.ShiftProduct

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module L = Z3.Bv.Linear
module S = Z3.Bv.Slice
module A = Z3.Bv.ShiftArithmetic

private let lemma_parts_width (a b:expr)
  : Lemma (requires Some? (parts a b))
          (ensures (match get_sort a with
                   | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096 /\ get_sort b == get_sort a
                   | _ -> False))
  =
  match a with
  | App f [s; y] ->
    (match L.classify f [s; y], S.classify s, S.classify b with
     | Some _, Some _, Some (_, S.VariableShift S.Left _ _ product) ->
       (match product with App _ [_; _] -> () | _ -> ())
     | _ -> ())
  | _ -> ()

let lemma_width a b =
  if Some? (parts a b) then lemma_parts_width a b else lemma_parts_width b a

private let lemma_product (number:expr -> GTot int) (f:func_decl) (x y:expr) (w:pos)
  : Lemma (requires L.model number /\ D.scoped [] (App f [x; y]) /\
                    L.classify f [x; y] == Some (w, L.Mul))
          (ensures number (App f [x; y]) == (number x * number y) % pow2 w)
  =
  L.lemma_application number f [x; y] w L.Mul;
  assert (L.numbers [] number == []);
  assert (L.numbers [y] number == [number y]);
  assert (L.numbers [x; y] number == [number x; number y]);
  assert (L.iproduct [] == 1);
  assert (L.iproduct [number y] == number y);
  assert (L.iproduct [number x; number y] == number x * number y)

private let lemma_parts (number:expr -> GTot int) (a b:expr)
  : Lemma (requires L.model number /\ S.model number /\ D.scoped [] a /\ D.scoped [] b /\
                    Some? (parts a b))
          (ensures get_sort a == get_sort b /\ number a == number b)
  =
  lemma_parts_width a b;
  match a with
  | App f [shifted; y] ->
    (match L.classify f [shifted; y], S.classify shifted, S.classify b with
     | Some (w, L.Mul), Some (_, S.VariableShift S.Left _ count x),
       Some (_, S.VariableShift S.Left _ amount product) ->
       (match product with
        | App h [p; q] ->
          assert (D.scoped [] shifted /\ D.scoped [] y);
          S.lemma_classify shifted w (S.VariableShift S.Left w amount x);
          S.lemma_classify b w (S.VariableShift S.Left w amount product);
          assert (BV.range_model number /\ 0 <= number amount);
          A.lemma_left_value number shifted amount x w;
          A.lemma_left_value number b amount product w;
          lemma_product number f shifted y w;
          lemma_product number h p q w;
          assert (number product == (number y * number x) % pow2 w)
            by (FStar.Tactics.V2.smt_sync' 0 0);
          A.lemma_product (pow2 w) (number x) (number y) (number amount);
          assert (number a == number b) by (FStar.Tactics.V2.smt_sync' 0 0)
        | _ -> ())
     | _ -> ())
  | _ -> ()

let lemma_check number a b =
  if Some? (parts a b) then lemma_parts number a b else lemma_parts number b a
