module ArenaSequenceSearchExtendedTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module N = Z3.Seq.SearchExtendedDispatch
module R = Z3.Seq.SearchDispatch
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module B = Z3.Seq.BoundaryDispatch
module H = Z3.Seq.ConditionalDispatch

let iseq = SortApp SeqSymbol [S.int_sort]
let sseq = G.string_sort
let unknown (s:sort) (name:string) = App (S.decl 0 name [] s) []
let a = unknown iseq "a"
let b = unknown iseq "b"
let s = unknown sseq "s"
let t = unknown sseq "t"
let i = unknown S.int_sort "i"
let x = unknown S.int_sort "x"
let y = unknown S.int_sort "y"
let zero = C.numeral 0
let one = C.numeral 1
let two = C.numeral 2
let three = C.numeral 3
let fail = C.numeral (-1)
let unit (e:expr) = App (S.decl Z3.Ast.Tags.op_seq_unit "seq.unit" [S.int_sort] iseq) [e]
let cat (es:list expr) = S.concat_expr iseq es
let repl (p q:expr) =
  App (S.decl S.op_seq_replace "seq.replace" [iseq;iseq;iseq] iseq) [a;p;q]
let prefix (p q:expr) =
  App (S.decl C.op_prefix "seq.prefixof" [iseq;iseq] bool_sort) [p;q]
let step (e:expr) =
  H.choose (B.relation B.Ge e zero) (C.sum [one;e]) fail
let first =
  let nil = S.empty_expr sseq in
  let tail = R.index a b zero in
  [(R.index s nil i,H.choose (B.junction true [B.relation B.Le zero i;
       B.relation B.Le i (C.length s)]) i fail);
   (R.index nil s i,H.choose (B.junction true [C.equal i zero;C.equal s nil]) zero fail);
   (R.index s s i,H.choose (C.equal zero i) zero fail);
   (R.index (cat [unit x;a]) b one,step tail);
   (R.index (cat [unit one;a]) (cat [unit two;b]) zero,
      step (R.index a (cat [unit two;b]) zero))]
let second =
  [(R.index (unit x) (unit y) i,H.choose (B.relation B.Le i fail) fail
      (H.choose (C.equal i zero) (H.choose (C.equal (unit x) (unit y)) zero fail) fail));
   (R.index (cat [unit x;a]) b zero,
      H.choose (prefix b (cat [unit x;a])) zero (step (R.index a b zero)));
   (R.index (repl (unit one) (unit two)) (unit three) zero,R.index a (unit three) zero);
   (R.last (unit x) (unit y),H.choose (C.equal (unit x) (unit y)) zero fail);
   (R.last (cat [unit one;unit two;unit three]) (unit two),C.length (unit one))]
let originals = L.append first second
let positive = L.append originals (L.map (fun (x,y) -> y,x) originals)
let bad (e out:expr) =
  match e with
  | App d es ->
    [(App {d with decl_name="forged"} es,out);
     (App {d with interp=None} es,out);
     (App {d with int_params=[99]} es,out);
     (App {d with domain=[]} es,out);
     (App {d with range=bool_sort} es,C.truth true);
     (App d [Var 0 iseq] ,out)]
  | _ -> []
let negative_first = L.append
  (L.map (fun (e,_) -> e,C.numeral 77) originals)
  [(R.index (repl (unit one) (unit three)) (unit three) zero,R.index a (unit three) zero);
   (R.index (repl (unit three) (unit two)) (unit three) zero,R.index a (unit three) zero);
   (R.index (repl (unit one) (cat [unit two;unit two])) (unit three) zero,R.index a (unit three) zero);
   (R.index (cat [unit x;a]) b two,step (R.index a b zero));
   (R.last (cat [unit one;unit two;unit two]) (unit two),one);
   (R.index (Var 0 sseq) (Var 0 sseq) i,H.choose (C.equal zero i) zero fail)]
let negative_second =
  let p,q = L.index first 0 in
  let u,v = L.index second 3 in
  L.append (bad p q) (bad u v)
let negative = L.append negative_first negative_second
let cases = L.append positive negative
let cases_length () : Lemma (L.length cases==48) = assert_norm (L.length cases==48)
let first_positive () : Lemma True = assert_norm (L.for_all (fun (x,y) -> N.check x y) first)
let second_positive () : Lemma True = assert_norm (L.for_all (fun (x,y) -> N.check x y) second)
let negative_controls () : Lemma True =
  assert_norm (L.for_all (fun (x,y) -> not (N.check x y)) negative)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index>=39000 && I.v index<39048) {
    cases_length ();
    let a,b = L.index cases (I.v index-39000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index=39050) {
    let source,target = L.index first 0;
    ArenaReplay.check (Rewrite source target) source zero
  } else if (I.v index=39051) {
    let source,target = L.index first 0;
    ArenaReplay.check (Trans (Rewrite source target) (Refl one)) source one
  } else if (I.v index=39052) {
    let p = Rewrite a b;
    ArenaReplay.check (Trans p (Sym p)) a a
  } else if (I.v index>=9800 && I.v index<9849) {
    ArenaSequenceSearchTests.run index
  } else {
    ArenaSequenceReplacementTests.run index
  }
}
