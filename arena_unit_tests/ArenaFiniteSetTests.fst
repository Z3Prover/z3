module ArenaFiniteSetTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module F = Z3.FiniteSet.RewriteDispatch
module E = Z3.FiniteSet.ExtendedDispatch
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
let sf = atom "sf" E.function_sort
let pred = atom "pred" E.predicate_sort
let size (s:expr) = App (E.decl 601 "set.size" [set] int_sort) [s]
let range = E.interval x y
let range_length = E.choose (E.le x y) (E.add (E.sub y x) (E.number 1)) (E.number 0)
let map_single = E.single (E.select sf x int_sort)
let filter_single = E.choose (E.select pred x bool_sort) (E.single x) E.empty
let fake_range =
  App { decl_name = "set.range"; domain = [int_sort; int_sort]; range = set;
        interp = None; int_params = [] } [x; y]
let parameterized_range =
  App { decl_name = "set.range"; domain = [int_sort; int_sort]; range = set;
        interp = Some 600; int_params = [1] } [x; y]
let bad_select =
  App (E.decl 3 "select" [E.function_sort; int_sort] bool_sort) [sf; x]

let extension_controls () : Lemma True =
  let z = atom "z" int_sort in
  assert_norm (E.check (inter range (E.interval y z))
                      (E.interval (E.choose (E.le x y) y x) (E.choose (E.le y z) y z)));
  assert_norm (E.check (inc (E.interval y z))
                      (App (R.and_decl [E.le y x; E.le x z]) [E.le y x; E.le x z]));
  assert_norm (E.check (size E.empty) (E.number 0));
  assert_norm (E.check (size (E.single x)) (E.number 1));
  assert_norm (E.check (size range) range_length);
  assert_norm (E.check (E.image sf (E.single x)) map_single);
  assert_norm (E.check (E.image sf (un a b)) (un (E.image sf a) (E.image sf b)));
  assert_norm (E.check (E.filter pred E.empty) E.empty);
  assert_norm (E.check (E.filter pred (E.single x)) filter_single);
  assert_norm (E.check (E.filter pred (diff a b)) (diff (E.filter pred a) (E.filter pred b)));
  assert_norm (E.check (R.mk_eq_expr (E.single x) (E.single y)) (R.mk_eq_expr y x));
  assert_norm (not (E.check (size range) (E.number 0)));
  assert_norm (not (E.check (E.image sf (inter a b)) (inter (E.image sf a) (E.image sf b))));
  assert_norm (not (E.check (E.filter pred (E.single x)) (E.single x)));
  assert_norm (not (E.check (size fake_range) range_length));
  assert_norm (not (E.check (size parameterized_range) range_length));
  assert_norm (not (E.check (E.filter pred (E.single x))
                          (E.choose bad_select (E.single x) E.empty)));
  let bool_set = SortApp FiniteSetSymbol [bool_sort] in
  let bool_empty = App (E.decl 400 "seq.empty" [] bool_set) [] in
  let bool_size = App (E.decl 601 "set.size" [bool_set] int_sort) [bool_empty] in
  assert_norm (not (E.check bool_size (E.number 0)));
  let bad_number = App { decl_name = "Int"; domain = []; range = int_sort;
                         interp = Some 22; int_params = [1; 0] } [] in
  assert_norm (not (E.check (size (E.single x)) bad_number))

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
    7008 -> { ArenaReplay.check (Rewrite (size range) range_length) (size range) range_length }
    7009 -> { ArenaReplay.check (Rewrite (E.image sf (E.single x)) map_single) (E.image sf (E.single x)) map_single }
    7010 -> { ArenaReplay.check (Rewrite (E.filter pred (E.single x)) filter_single) (E.filter pred (E.single x)) filter_single }
    7011 -> { ArenaReplay.check (Rewrite (size range) (E.number 0)) (size range) (E.number 0) }
    7012 -> {
      let left = E.image sf (inter a b);
      let right = inter (E.image sf a) (E.image sf b);
      ArenaReplay.check (Rewrite left right) left right
    }
    7013 -> { ArenaReplay.check (Rewrite (E.filter pred (E.single x)) (E.single x)) (E.filter pred (E.single x)) (E.single x) }
    7014 -> { ArenaReplay.check (Rewrite (size fake_range) range_length) (size fake_range) range_length }
    7015 -> { ArenaReplay.check (Rewrite (size parameterized_range) range_length) (size parameterized_range) range_length }
    7016 -> {
      let right = E.choose bad_select (E.single x) E.empty;
      ArenaReplay.check (Rewrite (E.filter pred (E.single x)) right) (E.filter pred (E.single x)) right
    }
    7017 -> { ArenaReplay.check (Rewrite (size range) range_length) (size range) (E.number 0) }
    7018 -> { ArenaReplay.check (Trans (Rewrite (size range) range_length) (Refl x)) (size range) x }
    7019 -> {
      let q = Rewrite (size range) (E.number 0);
      ArenaReplay.check (Trans q (Sym q)) (size range) (size range)
    }
    _ -> { 4294967295ul }
  }
}
