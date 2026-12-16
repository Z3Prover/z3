module ArenaSequenceHigherOrderTests

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module T = Z3.Seq.TraversalDispatch
module H = Z3.Seq.HigherOrderDispatch
module E = Z3.Seq.ElementDispatch
module L = FStar.List.Tot

let atom (s:sort) (name:string) =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []
let a = atom H.sequence_sort "A"
let b = atom H.sequence_sort "B"
let f = atom H.unary_sort "f"
let g = atom H.unary_sort "g"
let fi = atom H.binary_sort "fi"
let x = atom S.int_sort "x"
let y = atom S.int_sort "y"
let empty = S.empty_expr H.sequence_sort
let mutate (e:expr) (name:string) (tag:option int) (params:list int) =
  match e with
  | App decl xs -> App { decl with decl_name = name; interp = tag; int_params = params } xs
  | _ -> e

let positive_cases : list (expr & expr) =
  [(C.length (H.mapping f a), C.length a);
   (C.length (H.indexed fi (C.numeral 0) a), C.length a);
   (T.extract (H.mapping f a) x y, H.mapping f (T.extract a x y));
   (H.mapping f empty, empty);
   (H.mapping f (H.unit x), H.unit (H.selection f [x]));
   (H.mapping f (S.concat_expr H.sequence_sort [a; b]),
    S.concat_expr H.sequence_sort [H.mapping f a; H.mapping f b]);
   (H.indexed fi (C.numeral 0) empty, empty);
   (H.indexed fi (C.numeral 0) (H.unit x), H.unit (H.selection fi [C.numeral 0; x]));
   (H.folding fi x empty, x);
   (H.folding fi x (H.unit y), H.selection fi [x; y]);
   (T.extract (H.mapping f a) (C.numeral (-1)) (C.numeral 5),
    H.mapping f (T.extract a (C.numeral (-1)) (C.numeral 5)));
   (T.extract (H.mapping f a) (C.numeral 0) (C.numeral (-1)),
    H.mapping f (T.extract a (C.numeral 0) (C.numeral (-1))));
   (T.extract (H.mapping f a) (C.numeral 2) (C.numeral 0),
    H.mapping f (T.extract a (C.numeral 2) (C.numeral 0)));
   (T.extract (H.mapping f a) (C.numeral 10000000000) (C.numeral 3),
    H.mapping f (T.extract a (C.numeral 10000000000) (C.numeral 3)));
   (H.indexed fi y empty, empty);
   (H.indexed fi (C.numeral (-3)) (H.unit x),
    H.unit (H.selection fi [C.numeral (-3); x]))]

let negative_cases : list (expr & expr) =
  let mapped = H.mapping f (H.unit x) in
  let target = H.unit (H.selection f [x]) in
  let bools = atom (SortApp SeqSymbol [bool_sort]) "bools" in
  [(C.length (H.mapping f a), C.length b);
   (C.length (H.mapping fi a), C.length a);
   (mutate mapped "seq.map" (Some 434) [1], target);
   (mutate mapped "map" (Some 434) [], target);
   (mutate mapped "seq.map" None [], target);
   (mapped, H.unit (H.selection g [x]));
   (mapped, H.unit (H.selection f [y]));
   (mapped, H.unit (mutate (H.selection f [x]) "select" None []));
   (H.mapping f (S.concat_expr H.sequence_sort [a; b]),
    S.concat_expr H.sequence_sort [H.mapping f b; H.mapping f a]);
   (T.extract (H.mapping f a) x y, H.mapping f (T.extract a y x));
   (T.extract (H.mapping f a) x y, H.mapping g (T.extract a x y));
   (H.indexed fi (C.numeral 0) (H.unit x), H.unit (H.selection fi [C.numeral 1; x]));
   (H.folding fi x (H.unit y), H.selection fi [y; x]);
   (H.folding fi x empty, y);
   (C.length (H.mapping f (Var 0 H.sequence_sort)), C.length (Var 0 H.sequence_sort));
   (H.mapping f bools, empty)]

let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 32) =
  assert_norm (L.length cases == 32)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> H.check a b) positive_cases);
  assert_norm (L.for_all (fun (a, b) -> not (H.check a b)) negative_cases)

let indexed_extract_positive =
  [(T.extract (H.indexed fi y a) x (C.numeral 3),
    H.indexed fi (C.sum [y; x]) (T.extract a x (C.numeral 3)));
   (T.extract (H.indexed fi y a) (C.numeral (-1)) x,
    H.indexed fi (C.sum [y; C.numeral (-1)]) (T.extract a (C.numeral (-1)) x))]
let indexed_extract_negative =
  [(T.extract (H.indexed fi y a) x (C.numeral 3),
    H.indexed fi y (T.extract a x (C.numeral 3)));
   (T.extract (H.indexed fi y a) x (C.numeral 3),
    H.indexed fi (C.sum [y; x]) (T.extract b x (C.numeral 3)));
   (E.nth E.Interpreted (H.mapping f empty) (C.numeral 0),
    H.selection f [E.nth E.Interpreted empty (C.numeral 0)])]
let indexed_extract_cases = L.append indexed_extract_positive indexed_extract_negative
let indexed_extract_cases_length () : Lemma (L.length indexed_extract_cases == 5) =
  assert_norm (L.length indexed_extract_cases == 5)
let indexed_extract_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> H.check a b) indexed_extract_positive);
  assert_norm (L.for_all (fun (a, b) -> not (H.check a b)) indexed_extract_negative)
