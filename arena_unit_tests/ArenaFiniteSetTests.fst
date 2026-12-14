module ArenaFiniteSetTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module F = Z3.FiniteSet.RewriteDispatch
module R = Z3.Proof.Clause
module I = FStar.UInt32

let int_sort = SortApp IntSymbol []
let set = SortApp FiniteSetSymbol [int_sort]
let atom (name:string) (s:sort) =
  App { decl_name = name; domain = []; range = s; interp = None; int_params = [] } []
let a = atom "s" set
let b = atom "t" set
let x = atom "x" int_sort
let y = atom "y" int_sort
let un (s t:expr) = F.set_binary 402 "set.union" s t
let inter (s t:expr) = F.set_binary 403 "set.intersect" s t
let diff (s t:expr) = F.set_binary 404 "set.difference" s t
let subset (s t:expr) =
  App { decl_name = "set.subset"; domain = [get_sort s; get_sort t];
        range = bool_sort; interp = Some 405; int_params = [] } [s; t]
let single (v:expr) =
  App { decl_name = "set.singleton"; domain = [get_sort v];
        range = SortApp FiniteSetSymbol [get_sort v]; interp = Some 401; int_params = [] } [v]
let empty = F.empty_expr set
let inc = F.member_expr x

let classifier_controls () : Lemma True =
  assert_norm (F.check (un a a) a);
  assert_norm (F.check (un empty a) a);
  assert_norm (F.check (inter a empty) empty);
  assert_norm (F.check (un a (inter b a)) a);
  assert_norm (F.check (diff a a) empty);
  let native_empty = App { decl_name = "seq.empty"; domain = []; range = set;
                           interp = Some 400; int_params = [] } [] in
  assert_norm (F.check (diff a a) native_empty);
  let fake_empty = App { decl_name = "seq.empty"; domain = []; range = set;
                         interp = None; int_params = [] } [] in
  assert_norm (not (F.check (diff a a) fake_empty));
  assert_norm (F.check (diff a empty) a);
  assert_norm (F.check (subset a a) R.true_expr);
  assert_norm (F.check (subset a empty) (R.mk_eq_expr empty a));
  assert_norm (F.check (subset a b) (R.mk_eq_expr a (inter a b)));
  assert_norm (F.check (inc empty) R.false_expr);
  assert_norm (F.check (inc (single y)) (R.mk_eq_expr y x));
  assert_norm (F.check (inc (un a b)) (App (R.or_decl [inc a; inc b]) [inc a; inc b]));
  assert_norm (F.check (inc (inter a b)) (App (R.and_decl [inc a; inc b]) [inc a; inc b]));
  assert_norm (F.check (inc (diff a b))
                        (App (R.and_decl [inc a; App R.not_decl [inc b]]) [inc a; App R.not_decl [inc b]]));
  assert_norm (not (F.check (un a b) a));
  assert_norm (not (F.check (un a empty) empty));
  assert_norm (not (F.check (inc (single y)) R.true_expr));
  assert_norm (not (F.check (inc (un a b)) (App (R.and_decl [inc a; inc b]) [inc a; inc b])));
  assert_norm (not (F.check (un a (F.empty_expr (SortApp FiniteSetSymbol [bool_sort]))) a));
  let fake = App { decl_name = "set.union"; domain = [set; set]; range = set;
                   interp = None; int_params = [] } [a; a] in
  assert_norm (not (F.check fake a));
  let parameterized = App { decl_name = "set.union"; domain = [set; set]; range = set;
                            interp = Some 402; int_params = [1] } [a; a] in
  assert_norm (not (F.check parameterized a))

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  match I.v index {
    7000 -> { ArenaReplay.check (Rewrite (un a a) a) (un a a) a }
    7001 -> { ArenaReplay.check (Rewrite (un a b) a) (un a b) a }
    7002 -> { ArenaReplay.check (Rewrite (un a empty) empty) (un a empty) empty }
    7003 -> { ArenaReplay.check (Rewrite (inc (single y)) R.true_expr) (inc (single y)) R.true_expr }
    7004 -> {
      let wrong = App (R.and_decl [inc a; inc b]) [inc a; inc b];
      ArenaReplay.check (Rewrite (inc (un a b)) wrong) (inc (un a b)) wrong
    }
    7005 -> { ArenaReplay.check (Rewrite (un a a) a) (un a a) b }
    7006 -> { ArenaReplay.check (Trans (Rewrite (un a a) a) (Refl b)) (un a a) b }
    7007 -> {
      let q = Rewrite (un a b) a;
      ArenaReplay.check (Trans q (Sym q)) (un a b) (un a b)
    }
    _ -> { 4294967295ul }
  }
}
