module ArenaSequenceHigherAlgebraTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module N = Z3.Seq.HigherOrderAlgebra
module H = Z3.Seq.HigherOrderDispatch
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module F = Z3.Seq.FoldSummaryDispatch
module P = Z3.Seq.PredicateDispatch

let atom (name:string) (s:sort) =
  App { decl_name=name; domain=[]; range=s; interp=None; int_params=[] } []
let a = atom "a" H.sequence_sort
let b = atom "b" H.sequence_sort
let f = atom "f" H.unary_sort
let g = atom "g" H.unary_sort
let fi = atom "fi" H.binary_sort
let gi = atom "gi" H.binary_sort
let ff = atom "ff" H.binary_sort
let ffi = atom "ffi" N.ternary_sort
let x = atom "x" S.int_sort
let y = atom "y" S.int_sort
let zero = C.numeral 0
let minus = C.numeral (-3)
let empty = S.empty_expr H.sequence_sort
let join = S.concat_expr H.sequence_sort
let first =
  [(H.mapping N.identity a,a);
   (H.mapping g (H.mapping f a),H.mapping (N.compose g f) a);
   (H.indexed N.indexed_identity x a,a);
   (H.indexed fi zero (join [a;b]),
      join [H.indexed fi zero a;H.indexed fi (C.sum [zero;C.length a]) b]);
   (H.indexed fi x a,H.indexed (N.shift fi x) zero a)]
let second =
  [(H.indexed gi zero (H.indexed fi zero a),H.indexed (N.indexed_compose gi fi) zero a);
   (H.folding N.accumulator x a,x);
   (H.folding ff x (join [a;b]),H.folding ff (H.folding ff x a) b);
   (N.folding_indexed ffi x y (join [a;b]),
      N.folding_indexed ffi (C.sum [x;C.length a]) (N.folding_indexed ffi x y a) b);
   (H.folding ff x (H.mapping f a),H.folding (N.fold_map ff f) x a)]
let edges =
  [(H.mapping N.identity empty,empty);
   (H.mapping N.identity (H.unit x),H.unit x);
   (H.indexed N.indexed_identity minus a,a);
   (H.indexed fi minus (join [empty;b]),
      join [H.indexed fi minus empty;H.indexed fi (C.sum [minus;C.length empty]) b]);
   (H.indexed fi minus a,H.indexed (N.shift fi minus) zero a);
   (H.indexed gi zero (H.indexed fi zero empty),H.indexed (N.indexed_compose gi fi) zero empty);
   (H.folding N.accumulator minus empty,minus);
   (H.folding ff x (join [empty;b]),H.folding ff (H.folding ff x empty) b);
   (N.folding_indexed ffi minus y (join [empty;b]),
      N.folding_indexed ffi (C.sum [minus;C.length empty]) (N.folding_indexed ffi minus y empty) b);
   (H.folding ff x (H.mapping f empty),H.folding (N.fold_map ff f) x empty)]
let originals = L.append first (L.append second edges)
let positive = L.append originals (L.map (fun (e,out) -> out,e) originals)
let wrong (p:expr & expr) =
  let e,out=p in e,(if get_sort out=H.sequence_sort then b else C.numeral 99)
let bad (e out:expr) =
  match e with
  | App d es ->
    [(App {d with decl_name="forged"} es,out);
     (App {d with interp=None} es,out);
     (App {d with int_params=[99]} es,out);
     (App {d with domain=[]} es,out)]
  | _ -> []
let negative =
  L.append (L.map wrong (L.append first second))
    (L.append (bad (H.mapping N.identity a) a)
      (L.append (bad (H.indexed N.indexed_identity x a) a)
        (L.append (bad (H.folding N.accumulator x a) x)
          (L.append (bad (N.folding_indexed ffi x y (join [a;b]))
            (N.folding_indexed ffi (C.sum [x;C.length a]) (N.folding_indexed ffi x y a) b))
            [(H.mapping (N.lambda1 (Var 1 S.int_sort)) a,a);
             (H.mapping g (H.mapping (Var 0 H.unary_sort) a),
                H.mapping (N.compose g (Var 0 H.unary_sort)) a);
             (H.indexed fi zero (join [a;b]),join [H.indexed fi zero a;H.indexed fi zero b]);
             (H.indexed gi (C.numeral 1) (H.indexed fi zero a),
                H.indexed (N.indexed_compose gi fi) zero a);
             (H.folding (N.lambda2 N.element) x a,x);
             (N.folding_indexed ffi x y (join [a;b]),
                N.folding_indexed ffi x (N.folding_indexed ffi x y a) b)]))))
let cases = L.append positive negative
let cases_length () : Lemma (L.length cases==72) = assert_norm (L.length cases==72)
let first_positive () : Lemma True = assert_norm (L.for_all (fun (e,out) -> N.check e out) first)
let second_positive () : Lemma True = assert_norm (L.for_all (fun (e,out) -> N.check e out) second)
let edge_positive () : Lemma True = assert_norm (L.for_all (fun (e,out) -> N.check e out) edges)
let negative_controls () : Lemma True =
  assert_norm (L.for_all (fun (e,out) -> not (N.check e out)) negative)

let p = atom "p" bool_sort
let q = atom "q" bool_sort
let append_fold (t init s:expr) =
  F.folding H.sequence_sort (F.binary_lambda H.sequence_sort (F.append_body t)) init s
let plus_one = C.sum [C.numeral 1; F.element]
let boolean_fold (flipped:bool) (init s:expr) =
  F.folding bool_sort (F.binary_lambda bool_sort (F.and_body p flipped)) init s
let boolean_result (init s:expr) =
  F.choose (C.equal s empty) init (F.conjunction init p)
let summary_positive =
  [(append_fold F.element b a, join [b; a]);
   (append_fold plus_one b a, join [b; H.mapping (N.lambda1 plus_one) a]);
   (F.folding S.int_sort (F.binary_lambda S.int_sort (F.add_body (C.numeral 3) true)) x a,
    C.sum [x; S.multiply_expr (C.length a) (C.numeral 3)]);
   (F.indexed (F.ternary_lambda (F.indexed_body false)) x y a, F.indexed_result x y a);
   (boolean_fold false (C.truth false) a, C.truth false);
   (boolean_fold false q a, boolean_result q a);
   (F.indexed (F.ternary_lambda (F.indexed_body true)) minus y a, F.indexed_result minus y a);
   (boolean_fold true q a, boolean_result q a)]
let summary_negative =
  L.append (bad (append_fold F.element b a) (join [b; a]))
   [(append_fold F.element b a, join [a; b]);
    (append_fold plus_one b a, join [b; a]);
    (append_fold (Var 1 S.int_sort) b a, join [b; a]);
    (F.folding S.int_sort (F.binary_lambda S.int_sort (C.sum [C.numeral 3; F.element])) x a,
      C.sum [x; S.multiply_expr (C.length a) (C.numeral 3)]);
    (F.indexed (F.ternary_lambda (F.add_body F.element false)) x y a, F.indexed_result x y a);
    (F.indexed (F.ternary_lambda (F.indexed_body false)) x y a, F.indexed_result y x a);
    (boolean_fold false q a, q);
    (boolean_fold false q a,
      F.choose (C.equal a empty) q (F.conjunction q (C.truth true)))]
let summary_cases = L.append summary_positive summary_negative
let summary_cases_length () : Lemma (L.length summary_cases == 20) =
  assert_norm (L.length summary_cases == 20)
let summary_controls () : Lemma True =
  assert_norm (L.for_all (fun (e,out) -> F.check e out) summary_positive);
  assert_norm (L.for_all (fun (e,out) -> not (F.check e out)) summary_negative)

let boundary_replace (s:sort) (a b c:expr) =
  App (S.decl S.op_seq_replace (S.seq_name s "str.replace" "seq.replace") [s; s; s] s) [a; b; c]
let boundary_positive =
  let strings = SortApp SeqSymbol [SortApp CharSymbol []] in
  let s = atom "S" strings in let t = atom "T" strings in
  [(P.prefix (boundary_replace strings s t s) t, P.prefix s t);
   (P.suffix (boundary_replace strings s t s) t, P.suffix s t);
   (P.prefix (boundary_replace H.sequence_sort a b a) b, P.prefix a b);
   (P.suffix (boundary_replace H.sequence_sort a b a) b, P.suffix a b)]
let boundary_negative =
  let other = atom "other" H.sequence_sort in
  [(P.prefix (boundary_replace H.sequence_sort a b empty) b, P.prefix a b);
   (P.suffix (boundary_replace H.sequence_sort a b a) other, P.suffix a other);
   (P.prefix (boundary_replace H.sequence_sort a b a) b, P.suffix a b)]
let boundary_cases = L.append boundary_positive boundary_negative
let boundary_cases_length () : Lemma (L.length boundary_cases == 7) =
  assert_norm (L.length boundary_cases == 7)
let boundary_controls () : Lemma True =
  assert_norm (L.for_all (fun (e,out) -> C.check e out) boundary_positive);
  assert_norm (L.for_all (fun (e,out) -> not (C.check e out)) boundary_negative)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index>=47000 && I.v index<47020) {
    summary_cases_length ();
    let e,out=L.index summary_cases (I.v index-47000);
    ArenaReplay.check (Rewrite e out) e out
  } else if (I.v index>=47020 && I.v index<47027) {
    boundary_cases_length ();
    let e,out=L.index boundary_cases (I.v index-47020);
    ArenaReplay.check (Rewrite e out) e out
  } else if (I.v index>=43000 && I.v index<43072) {
    cases_length ();
    let e,out=L.index cases (I.v index-43000);
    ArenaReplay.check (Rewrite e out) e out
  } else if (I.v index=43080) {
    let e,out=L.index first 0;
    ArenaReplay.check (Rewrite e out) e b
  } else if (I.v index=43081) {
    let e,out=L.index first 0;
    ArenaReplay.check (Trans (Rewrite e out) (Refl b)) e b
  } else if (I.v index=43082) {
    let e=H.mapping f a;
    let p=Rewrite e a;
    ArenaReplay.check (Trans p (Sym p)) e e
  } else {
    ArenaSequenceReplaceAllTests.run index
  }
}
