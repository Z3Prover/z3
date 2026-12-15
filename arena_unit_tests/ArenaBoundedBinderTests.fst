module ArenaBoundedBinderTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module R = Z3.Proof.Clause
module B = Z3.Quantifier.BooleanRewrite
module D = Z3.Quantifier.DerRewrite
module I = FStar.UInt32

let t = BaseSort "binder-carrier"
let atom (name:string) (s:sort) =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []
let x = atom "x" t
let y = atom "y" t
let p = atom "p" bool_sort
let v = Var 0 t
let pred_decl = { decl_name = "predicate"; domain = [t]; range = bool_sort; interp = None; int_params = [] }
let pred (e:expr) = App pred_decl [e]
let next = { decl_name = "next"; domain = [t]; range = t; interp = None; int_params = [] }
let relation = { decl_name = "relation"; domain = [t; t]; range = bool_sort; interp = None; int_params = [] }
let body = pred v
let conjunction = App (R.and_decl [body; p]) [body; p]
let quantified = Quantifier Forall_k [t] bool_sort conjunction
let distributed = B.distributed false [t] body p
let negative_source = Quantifier Forall_k [t] bool_sort (B.combined true body p)
let negative_target = B.distributed true [t] body p
let existential = D.single Exists_k t x body
let universal = D.single Forall_k t x body
let dependent_body = App relation [Var 1 t; v]
let dependent = D.dependent t t next x dependent_body
let dependent_target = App relation [App next [x]; x]
let boolean_der = D.single Exists_k bool_sort p (Var 0 bool_sort)
let false_source =
  Quantifier Forall_k [bool_sort] bool_sort
    (App (R.and_decl [Var 0 bool_sort; p]) [Var 0 bool_sort; p])
let wrong_capture = Quantifier Forall_k [t] bool_sort (pred (Var 1 t))
let wrong_decl =
  match quantified with
  | Quantifier k bs s (App f args) -> Quantifier k bs s (App { f with interp = None } args)
  | _ -> quantified
let cyclic = D.single Exists_k t v body
let changed_dependent = App relation [x; App next [x]]
let lambda = Quantifier Lambda_k [t] t x

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  match I.v index {
    23000 -> { ArenaReplay.check (Rewrite quantified distributed) quantified distributed }
    23001 -> { ArenaReplay.check (Rewrite negative_source negative_target) negative_source negative_target }
    23002 -> { ArenaReplay.check (Rewrite existential (pred x)) existential (pred x) }
    23003 -> { ArenaReplay.check (Rewrite universal (pred x)) universal (pred x) }
    23004 -> { ArenaReplay.check (Rewrite boolean_der p) boolean_der p }
    23005 -> { ArenaReplay.check (Rewrite dependent dependent_target) dependent dependent_target }
    23006 -> { ArenaReplay.check (Rewrite false_source R.false_expr) false_source R.false_expr }
    23007 -> { ArenaReplay.check (Rewrite existential (pred y)) existential (pred y) }
    23008 -> { ArenaReplay.check (Rewrite universal (pred y)) universal (pred y) }
    23009 -> { ArenaReplay.check (Rewrite dependent changed_dependent) dependent changed_dependent }
    23010 -> { ArenaReplay.check (Rewrite wrong_decl distributed) wrong_decl distributed }
    23011 -> { ArenaReplay.check (Rewrite wrong_capture p) wrong_capture p }
    23012 -> { ArenaReplay.check (Rewrite cyclic (pred x)) cyclic (pred x) }
    23013 -> { ArenaReplay.check (Rewrite false_source R.true_expr) false_source R.true_expr }
    23014 -> { ArenaReplay.check (Rewrite quantified R.true_expr) quantified R.true_expr }
    23015 -> { ArenaReplay.check (Rewrite quantified distributed) quantified R.true_expr }
    23016 -> { ArenaReplay.check (Rewrite distributed quantified) distributed quantified }
    23017 -> { ArenaReplay.check (Rewrite (Quantifier Exists_k [t] bool_sort conjunction) distributed)
                                (Quantifier Exists_k [t] bool_sort conjunction) distributed }
    23018 -> { ArenaReplay.check (Rewrite lambda x) lambda x }
    _ -> { 4294967295ul }
  }
}
