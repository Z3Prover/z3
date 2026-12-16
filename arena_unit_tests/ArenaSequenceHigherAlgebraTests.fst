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
module T = Z3.Seq.TraversalDispatch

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

let extract_pair (k i n:expr) =
  T.extract (H.indexed fi k a) i n,
  H.indexed fi (C.sum [k;i]) (T.extract a i n)
let extract_source, extract_target = extract_pair zero x y
let extract_examples =
  [extract_pair zero x y;
   extract_pair minus x y;
   extract_pair y (C.numeral (-1)) (C.numeral 3);
   extract_pair y (C.numeral 2) zero;
   extract_pair y (C.numeral 2) (C.numeral (-1));
   extract_pair y (C.numeral 10000000000) (C.numeral 3)]
let extract_positive =
  L.append extract_examples (L.map (fun (e,out) -> out,e) extract_examples)
let rec large_sequence (n:nat) : expr =
  if n=0 then a else join [empty;large_sequence (n-1)]
let extract_negative =
  L.append
    [(extract_source,H.indexed fi (C.sum [zero;y]) (T.extract a x y));
     (T.extract (H.indexed fi y a) x y,H.indexed fi x (T.extract a x y));
     (extract_source,H.indexed fi (C.sum [zero;x]) (T.extract a y x));
     (extract_source,H.indexed gi (C.sum [zero;x]) (T.extract a x y));
     (extract_source,H.indexed fi (C.sum [zero;x]) (T.extract b x y));
     extract_pair zero (Var 0 S.int_sort) y;
     (T.extract (H.indexed fi zero (large_sequence 260)) x y,
      H.indexed fi (C.sum [zero;x]) (T.extract (large_sequence 260) x y))]
    (L.append (bad extract_source extract_target)
      (L.map (fun (e,_) -> T.extract e x y,extract_target)
        (bad (H.indexed fi zero a) extract_target)))
let extract_cases = L.append extract_positive extract_negative
let extract_cases_length () : Lemma (L.length extract_cases==27) =
  assert_norm (L.length extract_cases==27)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index>=43100 && I.v index<43127) {
    extract_cases_length ();
    let e,out=L.index extract_cases (I.v index-43100);
    ArenaReplay.check (Rewrite e out) e out
  } else if (I.v index=43130) {
    ArenaReplay.check (Rewrite extract_source extract_target) extract_source b
  } else if (I.v index=43131) {
    ArenaReplay.check (Trans (Rewrite extract_source extract_target) (Refl b))
      extract_source b
  } else if (I.v index=43132) {
    let p=Rewrite extract_source b;
    ArenaReplay.check (Trans p (Sym p)) extract_source extract_source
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
