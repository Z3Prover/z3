module ArenaCharacterTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module C = Z3.Char.NativeDispatch

let atom (name:string) =
  App {decl_name=name; domain=[]; range=C.char_sort; interp=None; int_params=[]} []
let x = atom "character-x"
let y = atom "character-y"
let app (op:int) (name:string) (range:sort) (xs:list expr) =
  App (C.decl op name (L.map get_sort xs) range) xs
let le (a b:expr) = app 980 "char.<=" bool_sort [a;b]
let to_bits (a:expr) = app 981 "char.to_bv" C.bits_sort [a]
let from_bits (a:expr) = app 982 "char.from_bv" C.char_sort [a]
let digit (a:expr) = app 983 "char.is_digit" bool_sort [a]
let conjunction (a b:expr) = app 13 "and" bool_sort [a;b]
let equal (a b:expr) = app 7 "=" bool_sort [a;b]
let positives : list (expr & expr) = [
  (le (C.character 0) x,C.truth true);
  (le x (C.character 196607),C.truth true);
  (le (C.character 97) (C.character 98),C.truth true);
  (le (C.character 98) (C.character 97),C.truth false);
  (le x x,C.truth true);
  (to_bits (C.character 97),C.bits 97);
  (to_bits (C.character 196607),C.bits 196607);
  (from_bits (C.bits 97),C.character 97);
  (from_bits (C.bits 196607),C.character 196607);
  (from_bits (to_bits x),x);
  (digit (C.character 55),C.truth true);
  (digit (C.character 47),C.truth false);
  (equal (C.character 97) (C.character 98),C.truth false);
  (conjunction (le (C.character 98) x) (le x (C.character 97)),C.truth false)
]
let opaque_le =
  App {decl_name="char.<="; domain=[C.char_sort;C.char_sort]; range=bool_sort;
       interp=None; int_params=[]} [C.character 0;x]
let parameterized_le =
  App {(C.decl 980 "char.<=" [C.char_sort;C.char_sort] bool_sort) with int_params=[0]}
      [C.character 0;x]
let wide = SortApp (BvSymbol 19) []
let wide_bits =
  App {decl_name="bv"; domain=[]; range=wide; interp=Some 108; int_params=[19;97]} []
let negatives : list (expr & expr) = [
  (le (C.character 0) x,C.truth false);
  (le x (C.character 196607),C.truth false);
  (le (C.character 98) (C.character 97),C.truth true);
  (to_bits (C.character 97),C.bits 98);
  (from_bits (C.bits 97),C.character 98);
  (from_bits (C.bits 196608),C.character 0);
  (from_bits wide_bits,C.character 97);
  (app 981 "char.to_bv" wide [C.character 97],wide_bits);
  (opaque_le,C.truth true);
  (parameterized_le,C.truth true);
  (app 980 "char.<=" bool_sort [C.truth true;C.truth false],C.truth true);
  (to_bits (C.character 196608),C.bits 196608);
  (le (C.character (-1)) x,C.truth true);
  (conjunction (le (C.character 98) x) (le x (C.character 100)),C.truth false);
  (conjunction (le (C.character 98) x) (le y (C.character 97)),C.truth false);
  (from_bits (to_bits x),y);
  (from_bits (App {(C.decl 108 "bv" [] C.bits_sort) with int_params=[97;18]} []),C.character 97);
  (digit (C.character 58),C.truth true)
]
let rec chain (n:nat) : Tot expr (decreases n) =
  if n=0 then x else
  App {decl_name="opaque-character"; domain=[C.char_sort]; range=C.char_sort;
       interp=None; int_params=[]} [chain (n-1)]

let boundary_equal = equal x (C.character 97)
let boundary_conjunction = app 13 "and" bool_sort
let boundary_not (e:expr) = app 1 "not" bool_sort [e]
let boundary_range =
  [le (C.character 97) x;le x (C.character 122)]
let boundary_first =
  [(boundary_conjunction (L.append boundary_range
      [C.truth true;equal x x;boundary_not (equal (C.character 97) (C.character 98));
       le (C.character 97) (C.character 98);
       boundary_not (le (C.character 98) (C.character 97))]),
    boundary_conjunction boundary_range);
   (conjunction boundary_equal (le x (C.character 122)),boundary_equal);
   (conjunction boundary_equal
      (conjunction (equal (C.character 97) (C.character 97))
        (le (C.character 97) (C.character 122))),boundary_equal)]
let boundary_positive =
  L.append boundary_first (L.map (fun (a,b) -> b,a) boundary_first)
let boundary_negative =
  [(conjunction (equal x (C.character 123)) (le x (C.character 122)),equal x (C.character 123));
   (conjunction boundary_equal (le y (C.character 122)),boundary_equal);
   (conjunction boundary_equal (le x (C.character 96)),boundary_equal);
   (boundary_not (equal (C.character 97) (C.character 98)),C.truth false);
   (App {(C.decl 13 "and" [bool_sort;bool_sort] bool_sort) with int_params=[1]}
      [boundary_equal;C.truth true],boundary_equal);
   (App {(C.decl 1 "not" [bool_sort] bool_sort) with interp=None}
      [C.truth false],C.truth true);
   (conjunction (equal (Var 0 C.char_sort) (C.character 97)) (C.truth true),
      equal (Var 0 C.char_sort) (C.character 97));
   (boundary_conjunction boundary_range,C.truth true)]
let boundary_cases = L.append boundary_positive boundary_negative

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 30300 && I.v index < 30314) {
    match L.nth boundary_cases (I.v index-30300) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967295ul }
    }
  } else if (I.v index >= 30000 && I.v index < 30028) {
    let offset=I.v index-30000;
    match L.nth positives (offset / 2) {
      Some pair -> {
        let a,b=pair;
        if (offset % 2=0) { ArenaReplay.check (Rewrite a b) a b }
        else { ArenaReplay.check (Rewrite b a) b a }
      }
      None -> { 4294967295ul }
    }
  } else if (I.v index >= 30100 && I.v index < 30118) {
    match L.nth negatives (I.v index-30100) {
      Some pair -> { let a,b=pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967295ul }
    }
  } else if (I.v index=30200) {
    ArenaReplay.check (Rewrite (from_bits (to_bits x)) x) (from_bits (to_bits x)) y
  } else if (I.v index=30201) {
    ArenaReplay.check (Trans (Rewrite (from_bits (to_bits x)) x) (Refl y)) (from_bits (to_bits x)) y
  } else if (I.v index=30202) {
    let bad=Rewrite (from_bits (to_bits x)) y;
    ArenaReplay.check (Trans bad (Sym bad)) (from_bits (to_bits x)) (from_bits (to_bits x))
  } else if (I.v index=30210 || I.v index=30211) {
    let term=chain (if I.v index=30210 then 62 else 63);
    ArenaReplay.check (Rewrite (from_bits (to_bits term)) term) (from_bits (to_bits term)) term
  } else if (I.v index=30212) {
    let term=Var 0 C.char_sort;
    ArenaReplay.check (Rewrite (from_bits (to_bits term)) term) (from_bits (to_bits term)) term
  } else { 4294967295ul }
}
