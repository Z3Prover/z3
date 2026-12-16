module ArenaSequenceReplaceAllTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module N = Z3.Seq.ReplaceAllDispatch
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module H = Z3.Seq.ConditionalDispatch
module M = Z3.Regex.MembershipDispatch

let text (cs:list int) =
  App { (S.decl G.op_string_literal "String" [] G.string_sort) with int_params=cs } []
let atom (name:string) (s:sort) = App (S.decl 0 name [] s) []
let s = atom "s" G.string_sort
let t = atom "t" G.string_sort
let empty = S.empty_expr G.string_sort
let ints = SortApp SeqSymbol [S.int_sort]
let a = atom "a" ints
let b = atom "b" ints
let int_empty = S.empty_expr ints
let unit (e:expr) =
  App (S.decl Z3.Ast.Tags.op_seq_unit "seq.unit" [get_sort e] (SortApp SeqSymbol [get_sort e])) [e]
let join = S.concat_expr
let regex = atom "r" (SortApp ReSymbol [G.string_sort])
let other_regex = atom "q" (SortApp ReSymbol [G.string_sort])
let int_regex = atom "ri" (SortApp ReSymbol [ints])
let first =
  [(N.application s empty t,s);
   (N.application s t t,s);
   (N.application (text [97;98;97;98;97]) (text [98;97]) (text [99]),text [97;99;99]);
   (N.application s s t,H.choose (C.equal s empty) empty t);
   (N.application empty s empty,empty)]
let second =
  [(N.application (text [97]) (text [97;98]) s,text [97]);
   (N.application (text [97;98;97]) (text [97]) s,join G.string_sort [s;text [98];s]);
   (N.application (join ints [unit (C.numeral 1);unit (C.numeral 2);unit (C.numeral 1)])
      (unit (C.numeral 1)) a,join ints [a;unit (C.numeral 2);a]);
   (M.member (N.application s t t) regex,M.member s regex);
   (M.member (N.application s empty t) regex,M.member s regex)]
let edges =
  [(N.application empty s t,empty);
   (N.application (text [97;97;97;97]) (text [97;97]) (text [98]),text [98;98]);
   (N.application (text [97;98;97]) (text [97]) empty,text [98]);
   (N.application (text [97;97;97]) (text [97;97]) (text [97;97]),text [97;97;97]);
   (N.application int_empty a b,int_empty);
   (N.application a int_empty b,a);
   (N.application a b b,a);
   (N.application a a b,H.choose (C.equal a int_empty) int_empty b);
   (N.application (text [98;97]) (text [97;98]) (text [97]),text [98;97]);
   (M.member (N.application a int_empty b) int_regex,M.member a int_regex)]
let originals = L.append first (L.append second edges)
let positive = L.append originals (L.map (fun (x,y) -> y,x) originals)
let wrong (p:expr & expr) =
  let e,out=p in
  e,(if get_sort out=bool_sort then M.member s other_regex
     else if get_sort out=G.string_sort then text [122] else unit (C.numeral 99))
let bad (e out:expr) =
  match e with
  | App d es ->
    [(App {d with decl_name="forged"} es,out);
     (App {d with interp=None} es,out);
     (App {d with int_params=[99]} es,out);
     (App {d with domain=[]} es,out);
     (App {d with range=bool_sort} es,C.truth true);
     (App d [],out)]
  | _ -> []
let bad_member =
  match M.member (N.application s empty t) regex with
  | App d es ->
    [(App {d with decl_name="forged"} es,M.member s regex);
     (App {d with interp=None} es,M.member s regex)]
  | _ -> []
let rec repeat (n:nat) (c:int) : list int = if n=0 then [] else c::repeat (n-1) c
let rec nested (n:nat) : expr = if n=0 then s else N.application (nested (n-1)) empty t
let negative =
  L.append (L.map wrong (L.append first second))
    (L.append (bad (N.application s empty t) s)
      (L.append bad_member
        [(N.application (text [97;97;97]) (text [97;97]) (text [98]),text [98;98]);
         (N.application (unit (atom "x" S.int_sort)) (unit (C.numeral 1)) a,a);
         (N.application (Var 0 G.string_sort) empty t,Var 0 G.string_sort);
         (N.application s empty t,a);
         (N.application (text (repeat 33 97)) (text [97]) (text [98]),text (repeat 33 98));
         (nested 20,s);
         (M.member (N.application s empty t) (Var 0 (SortApp ReSymbol [G.string_sort])),M.member s regex);
         (App (S.decl 447 "seq.replace_all" [ints;ints;ints] ints) [a;int_empty;b],a);
         (N.application s s t,t);
         (N.application empty empty t,t)]))
let cases = L.append positive negative
let cases_length () : Lemma (L.length cases==68 /\ L.length negative==28) =
  assert_norm (L.length cases==68 /\ L.length negative==28)
let first_positive () : Lemma True = assert_norm (L.for_all (fun (x,y) -> N.check x y) first)
let second_positive () : Lemma True = assert_norm (L.for_all (fun (x,y) -> N.check x y) second)
let edge_positive () : Lemma True = assert_norm (L.for_all (fun (x,y) -> N.check x y) edges)
let negative_controls () : Lemma True =
  assert_norm (L.for_all (fun (x,y) -> not (N.check x y)) negative)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index>=42000 && I.v index<42068) {
    cases_length ();
    let x,y = L.index cases (I.v index-42000);
    if (N.check x y) { ArenaReplay.check (Rewrite x y) x y } else { 1ul }
  } else if (I.v index=42069) {
    cases_length ();
    let x,y = L.index negative 22;
    ArenaReplay.check (Rewrite x y) x y
  } else if (I.v index=42070) {
    let source,target = L.index first 0;
    ArenaReplay.check (Rewrite source target) source empty
  } else if (I.v index=42071) {
    let source,target = L.index first 0;
    ArenaReplay.check (Trans (Rewrite source target) (Refl empty)) source empty
  } else if (I.v index=42072) {
    let p=Rewrite (N.application s s t) t;
    ArenaReplay.check (Trans p (Sym p)) (N.application s s t) (N.application s s t)
  } else {
    ArenaSequenceNumericTests.run index
  }
}
