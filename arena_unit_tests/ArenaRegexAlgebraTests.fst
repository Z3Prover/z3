module ArenaRegexAlgebraTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module S = Z3.Regex.RewriteDispatch
module A = Z3.Regex.AlgebraDispatch
module P = Z3.Regex.LoopDispatch
module Legacy = ArenaSeqTests
module Reverse = ArenaRegexReverseTests
module Loop = ArenaRegexLoopTests
module Closure = ArenaRegexClosureTests
module Membership = ArenaRegexMembershipTests

let s = SortApp ReSymbol [SortApp SeqSymbol [SortApp CharSymbol []]]
let atom (name:string) =
  App { decl_name=name; domain=[]; range=s; interp=None; int_params=[] } []
let r = atom "R"
let q = atom "Q"
let v = atom "V"
let full = S.full_expr s
let empty = S.empty_expr s
let allchar = App (S.decl 439 "re.allchar" [] s) []
let star (x:expr) = S.unary_expr s op_re_star "re.*" x
let concat = A.concat
let plus = A.plus
let positives : list (expr & expr) = [
  (concat full full, full);
  (concat (concat r full) full, concat r full);
  (concat full (concat full r), concat full r);
  (concat allchar full, plus allchar);
  (concat (star r) (star r), star r);
  (concat (star r) (concat (star r) q), concat (star r) q);
  (concat (star r) r, concat r (star r));
  (concat (concat r q) v, concat r (concat q v));
  (star allchar, full);
  (plus (plus allchar), plus allchar)
]
let mutate (e:expr) (name:string) (tag:option int) (parameters:list int) =
  match e with
  | App d xs -> App { d with decl_name=name; interp=tag; int_params=parameters } xs
  | _ -> e
let wrong_domain (e:expr) =
  match e with App d xs -> App { d with domain=[bool_sort] } xs | _ -> e
let wrong_arity (e:expr) =
  match e with App d xs -> App d (r :: xs) | _ -> e
let negatives : list (expr & expr) = [
  (concat full full, r);
  (concat (concat r full) full, concat q full);
  (concat full (concat full r), concat full q);
  (concat allchar full, allchar);
  (concat (star r) (star r), star q);
  (concat (star r) (concat (star r) q), concat (star r) r);
  (concat (star r) r, r);
  (concat (concat r q) v, concat q (concat r v));
  (star allchar, empty);
  (plus (plus allchar), empty);
  (mutate (concat full full) "concat" (Some op_re_concat) [], full);
  (mutate (concat full full) "re.++" (Some op_re_union) [], full);
  (mutate (concat full full) "re.++" (Some op_re_concat) [0], full);
  (wrong_domain (concat full full), full);
  (wrong_arity (concat full full), full);
  (star (mutate allchar "re.allchar" (Some 439) [0]), full)
]
let classifier_controls () : Lemma True =
  assert_norm (L.length positives == 10 /\ L.length negatives == 16);
  assert_norm (L.for_all (fun (a,b) -> A.check a b && A.check b a) positives);
  assert_norm (L.for_all (fun (a,b) -> not (A.check a b)) negatives)

let boundary_positives : list (expr & expr) = [
  (A.union r q, A.union q r);
  (A.union (A.union v r) (A.union r q), A.union v (A.union r q));
  (P.expression_lower r (P.numeral (-1)), empty);
  (P.expression_lower r (P.numeral (-3)), empty)
]
let boundary_negatives : list (expr & expr) = [
  (A.union r q, r);
  (A.union (A.union v r) (A.union r q), A.union v r);
  (mutate (A.union r q) "fake-union" (Some op_re_union) [], A.union q r);
  (mutate (A.union r q) "re.union" None [], A.union q r);
  (mutate (A.union r q) "re.union" (Some op_re_union) [1], A.union q r);
  (wrong_domain (A.union r q), A.union q r);
  (P.expression_lower r (P.numeral (-1)), full);
  (mutate (P.expression_lower r (P.numeral (-1))) "fake-loop" (Some 440) [], empty);
  (mutate (P.expression_lower r (P.numeral (-1))) "re.loop" None [], empty);
  (mutate (P.expression_lower r (P.numeral (-1))) "re.loop" (Some 440) [0], empty);
  (App { (S.decl 440 "re.loop" [s] s) with int_params=[-1] } [r], empty);
  (P.expression_lower r (Var 0 P.int_sort), empty)
]

let rec chain (n:nat) : Tot expr (decreases n) =
  if n=0 then r else
  App { decl_name="opaque-regex"; domain=[s]; range=s; interp=None; int_params=[] }
      [chain (n-1)]

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 31000 && I.v index < 31020) {
    let offset=I.v index-31000;
    match L.nth positives (offset / 2) {
      Some pair -> {
        let a,b=pair;
        if (offset % 2=0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967295ul }
    }
  } else if (I.v index >= 31100 && I.v index < 31116) {
    match L.nth negatives (I.v index-31100) {
      Some pair -> { let a,b=pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967295ul }
    }
  } else if (I.v index >= 31300 && I.v index < 31308) {
    let offset=I.v index-31300;
    match L.nth boundary_positives (offset / 2) {
      Some pair -> {
        let a,b=pair;
        if (offset % 2=0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967295ul }
    }
  } else if (I.v index >= 31400 && I.v index < 31412) {
    match L.nth boundary_negatives (I.v index-31400) {
      Some pair -> { let a,b=pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967295ul }
    }
  } else if (I.v index=31500) {
    ArenaReplay.check (Rewrite (P.expression_lower r (P.numeral (-1))) empty)
      (P.expression_lower r (P.numeral (-1))) r
  } else if (I.v index=31501) {
    ArenaReplay.check (Trans (Rewrite (P.expression_lower r (P.numeral (-1))) empty) (Refl r))
      (P.expression_lower r (P.numeral (-1))) r
  } else if (I.v index=31502) {
    let bad=Rewrite (A.union r q) r;
    ArenaReplay.check (Trans bad (Sym bad)) (A.union r q) (A.union r q)
  } else if (I.v index=31200) {
    ArenaReplay.check (Rewrite (concat full full) full) (concat full full) r
  } else if (I.v index=31201) {
    ArenaReplay.check (Trans (Rewrite (concat full full) full) (Refl r)) (concat full full) r
  } else if (I.v index=31202) {
    let bad=Rewrite r q;
    ArenaReplay.check (Trans bad (Sym bad)) r r
  } else if (I.v index=31210 || I.v index=31211 || I.v index=31212) {
    let term=if I.v index=31212 then Var 0 s else chain (if I.v index=31210 then 507 else 508);
    let a=concat (concat term full) full;
    let b=concat term full;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 6000 && I.v index < 6032) {
    let pairs=if I.v index < 6016 then Legacy.cases Legacy.string_re else Legacy.cases Legacy.integer_re;
    let offset=if I.v index < 6016 then 6000 else 6016;
    let a,b=Legacy.at (I.v index-offset) pairs;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 6100 && I.v index < 6108) {
    let a,b=Legacy.at (I.v index-6100) Legacy.controls;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 6200 && I.v index < 6250) {
    let pairs=if I.v index < 6225 then Legacy.boolean_cases Legacy.string_re else Legacy.boolean_cases Legacy.integer_re;
    let offset=if I.v index < 6225 then 6200 else 6225;
    let a,b=Legacy.at (I.v index-offset) pairs;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 6300 && I.v index < 6308) {
    let a,b=Legacy.at (I.v index-6300) Legacy.boolean_controls;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 10400 && I.v index < 10440) {
    Reverse.cases_length ();
    let a,b=L.index Reverse.cases (I.v index-10400);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 10500 && I.v index < 10532) {
    Loop.cases_length ();
    let a,b=L.index Loop.cases (I.v index-10500);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 10600 && I.v index < 10640) {
    Closure.cases_length ();
    let a,b=L.index Closure.cases (I.v index-10600);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 32000 && I.v index < 32040) {
    Membership.cases_length ();
    let a,b=L.index Membership.cases (I.v index-32000);
    ArenaReplay.check (Rewrite a b) a b
  } else { 4294967295ul }
}
