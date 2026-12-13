module ArenaBasicTests

open Z3.Ast.Syntax
open FStar.List.Tot
module C = Z3.Proof.BasicRewrite
module R = Z3.Proof.Clause
module T = Z3.Semantics.Core

let term (s:sort) (name:string) : expr =
  App { decl_name=name; domain=[]; range=s; interp=None; int_params=[] } []

let variable (w:pos) (name:string) : expr = term (SortApp (BvSymbol w) []) name
let boolean_variable (name:string) : expr = term bool_sort name

let distinct (args:list expr) : expr =
  let s = match args with [] -> bool_sort | x :: _ -> get_sort x in
  Z3.Proof.Distinct.mk_distinct_expr s args

let boolean_distinct (count:nat{count <= 3}) : expr =
  distinct (if count = 0 then [] else if count = 1 then [boolean_variable "p"]
    else if count = 2 then [boolean_variable "p"; boolean_variable "q"]
    else [boolean_variable "p"; boolean_variable "q"; boolean_variable "r"])

let word_distinct (w:pos) (extra:bool) : expr =
  distinct ([variable w "a"; variable w "b"; variable w "c"; variable w "d"] @
    (if extra then [variable w "e"] else []))

let unknown_distinct (s:sort) : expr = distinct [term s "a"; term s "b"; term s "c"]

let changed_definition (e:expr) (f:func_decl) : expr =
  match e with App _ args -> App f args | _ -> e

let distinct_metadata_cases () : bool =
  let e = word_distinct 2 true in let f = App?.decl e in
  not (C.check (changed_definition e {f with interp=None}) R.false_expr) &&
  not (C.check (changed_definition e {f with int_params=[2]}) R.false_expr) &&
  not (C.check (changed_definition e {f with range=SortApp (BvSymbol 1) []}) R.false_expr) &&
  not (C.check (changed_definition e {f with domain=[]}) R.false_expr) &&
  not (C.check (changed_definition e {f with decl_name="distinct-lookalike"}) R.false_expr) &&
  not (C.check (Z3.Proof.Distinct.mk_distinct_expr (SortApp (BvSymbol 1) [])
    [variable 1 "a"; variable 1 "b"; variable 2 "wrong-width"]) R.false_expr)

let lemma_distinct_cases () : Lemma True =
  assert_norm (C.check (boolean_distinct 0) R.true_expr);
  assert_norm (C.check (boolean_distinct 1) R.true_expr);
  assert_norm (C.check (distinct [variable 65 "singleton"]) R.true_expr);
  assert_norm (not (C.check (boolean_distinct 2) R.false_expr));
  assert_norm (C.check (boolean_distinct 3) R.false_expr);
  assert_norm (C.check R.false_expr (boolean_distinct 3));
  assert_norm (C.check (distinct [variable 1 "a"; variable 1 "b"; variable 1 "c"]) R.false_expr);
  assert_norm (not (C.check (word_distinct 2 false) R.false_expr));
  assert_norm (C.check (word_distinct 2 true) R.false_expr);
  assert_norm (not (C.check (word_distinct 3 true) R.false_expr));
  assert_norm (not (C.check (word_distinct 65 true) R.false_expr));
  assert_norm (not (C.check (word_distinct 256 true) R.false_expr));
  assert_norm (not (C.check (boolean_distinct 3) R.true_expr));
  assert_norm (not (C.check (unknown_distinct (BaseSort "unknown")) R.false_expr));
  assert_norm (not (C.check (unknown_distinct (SortApp (DatatypeSymbol 7) [])) R.false_expr));
  assert_norm (distinct_metadata_cases ())

let ite (c a b:expr) : expr = App (T.ite_decl (get_sort a)) [c; a; b]
let opaque_a = term (BaseSort "unknown") "a"
let opaque_b = term (BaseSort "unknown") "b"

let lemma_basic_cases () : Lemma True =
  let p = boolean_variable "p" in
  assert_norm (C.check (R.mk_eq_expr opaque_a opaque_a) R.true_expr);
  assert_norm (C.check (ite R.true_expr opaque_a opaque_b) opaque_a);
  assert_norm (C.check (ite R.false_expr opaque_a opaque_b) opaque_b);
  assert_norm (C.check opaque_a (ite p opaque_a opaque_a));
  assert_norm (not (C.check (ite p opaque_a opaque_b) opaque_a));
  let e = ite R.true_expr opaque_a opaque_b in
  assert_norm (not (C.check (changed_definition e {(App?.decl e) with interp=None}) opaque_a));
  assert_norm (not (C.check (changed_definition (R.mk_eq_expr opaque_a opaque_a)
    {(App?.decl (R.mk_eq_expr opaque_a opaque_a)) with interp=None}) R.true_expr))
