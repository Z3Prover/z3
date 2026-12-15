module ArenaPbTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module L = FStar.List.Tot
module I = FStar.UInt32
module C = Z3.Proof.Clause
module F = Z3.PseudoBoolean.RewriteDispatch

let atom (name:string) =
  App { decl_name = name; domain = []; range = bool_sort; interp = None; int_params = [] } []
let p = atom "pb.p"
let q = atom "pb.q"
let r = atom "pb.r"
let u = atom "pb.u"
let neg = C.mk_not_expr
let both (xs:list expr) = App (C.and_decl xs) xs
let either (xs:list expr) = App (C.or_decl xs) xs
let pb (tag:int) (name:string) (parameters:list int) (args:list expr) =
  App { decl_name = name; domain = L.map (fun _ -> bool_sort) args;
        range = bool_sort; interp = Some tag; int_params = parameters } args
let ge (k:int) (cs:list int) (args:list expr) = pb 500 "pbge" (k :: cs) args
let le (k:int) (cs:list int) (args:list expr) = pb 501 "pble" (k :: cs) args
let eq (k:int) (cs:list int) (args:list expr) = pb 502 "pbeq" (k :: cs) args
let at_least (k:int) (args:list expr) = pb 503 "at-least" [k] args
let at_most (k:int) (args:list expr) = pb 504 "at-most" [k] args
let source = ge 3 [2; 2] [C.true_expr; p]
let cases : list (expr & expr) = [
  (source, p);
  (ge 2 [0; 2; 3] [p; C.false_expr; q], q);
  (ge 6 [2; 3] [p; q], C.false_expr);
  (eq 0 [3] [p], neg p);
  (ge 5 [2; 2; 3] [C.true_expr; p; q], ge 3 [2; 3] [p; q]);
  (le 1 [1; 1] [p; q], ge 1 [1; 1] [neg p; neg q]);
  (ge 2 [3; 2] [neg p; q], ge (-1) [-3; 2] [p; q]);
  (ge 2 [1; 1; 1] [p; p; q], p);
  (ge 0 [-2; 1] [p; q], neg p);
  (ge 3 [1; 2; 2] [p; q; r], at_least 2 [p; q; r]);
  (ge 2 [5; 1] [p; q], p);
  (ge 6 [2; 4] [p; q], both [p; q]);
  (ge 3 [2; 2; 2] [p; q; r], at_least 2 [p; q; r]);
  (ge 3 [3; 3; 3] [p; q; r], either [p; q; r]);
  (ge 3 [3; 1; 1] [p; q; r], p);
  (eq 0 [2; 3] [p; q], neg (either [p; q]));
  (eq 5 [2; 3] [p; q], both [p; q]);
  (at_least 1 [p; q; r], either [p; q; r]);
  (at_least 3 [p; q; r], both [p; q; r]);
  (ge 4 [3; 2; 1] [p; q; r], both [p; either [q; r]]);
  (ge 3 [3; 2; 1] [p; q; r], either [p; both [q; r]]);
  (at_most 1 [p; q], neg (both [p; q]))
]
let retag (e:expr) (tag:option int) =
  match e with App f args -> App { f with interp = tag } args | _ -> e
let rename (e:expr) =
  match e with App f args -> App { f with decl_name = "spoofed" } args | _ -> e
let rerange (e:expr) =
  match e with App f args -> App { f with range = SortApp IntSymbol [] } args | _ -> e
let redomain (e:expr) =
  match e with App f args -> App { f with domain = [] } args | _ -> e
let rec chain (n:nat) (a:expr) : Tot expr (decreases n) =
  if n = 0 then a else neg (chain (n - 1) a)
let rec repeat (n:nat) (a:expr) : Tot (list expr) (decreases n) =
  if n = 0 then [] else a :: repeat (n - 1) a
let negatives : list (expr & expr) = [
  (source, q);
  (ge 4 [2; 2] [C.true_expr; p], C.true_expr);
  (ge 3 [1; 1] [C.true_expr; p], p);
  (ge 2 [3; 2] [neg p; q], ge 1 [-3; 2] [p; q]);
  (le 1 [1; 1] [p; q], both [p; q]);
  (eq 1 [1; 1] [p; q], either [p; q]);
  (at_least 2 [p; q; r], either [p; q; r]);
  (at_most 1 [p; q], both [p; q]);
  (retag source None, p);
  (retag source (Some 501), p);
  (rename source, p);
  (rerange source, p);
  (redomain source, p);
  (ge 3 [2] [C.true_expr; p], p);
  (ge 3 [2; 2; 9] [C.true_expr; p], p);
  (pb 503 "at-least" [1; 1] [p], p);
  (at_least (-1) [p], C.true_expr);
  (ge 1 [1; 1; 1; 1; 1] [p; p; p; p; p], p);
  (ge 1 [1; 1; 1; 1] [p; q; r; u], either [p; q; r; u]);
  (ge 1 [1] [Var 0 bool_sort], Var 0 bool_sort);
  (chain 5 source, neg p);
  (both (repeat 65 source), p)
]

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index = 14200) {
    ArenaReplay.check (Rewrite source p) source q
  } else if (I.v index = 14201) {
    ArenaReplay.check (Trans (Rewrite source p) (Refl q)) source q
  } else if (I.v index = 14202) {
    let bad = Rewrite source q;
    ArenaReplay.check (Trans bad (Sym bad)) source source
  } else if (I.v index >= 14000 && I.v index < 14044) {
    let offset = I.v index - 14000;
    match L.nth cases (offset / 2) {
      Some pair -> {
        let a, b = pair;
        if (offset % 2 = 0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967295ul }
    }
  } else if (I.v index >= 14100 && I.v index < 14122) {
    match L.nth negatives (I.v index - 14100) {
      Some pair -> {
        let a, b = pair;
        if (I.v index = 14117 || I.v index = 14120) {
          // These are Shannon-engine scope boundaries, not invalid equivalences.
          if (F.check a b) { 0ul } else { 1ul }
        } else { ArenaReplay.check (Rewrite a b) a b }
      }
      None -> { 4294967295ul }
    }
  } else { 4294967295ul }
}
