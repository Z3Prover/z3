module ArenaNaryDivisionTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module N = Z3.Arith.NaryDivisionDispatch

let atom (name:string) (c:N.carrier) : expr =
  App { decl_name = name; domain = []; range = N.carrier_sort c;
        interp = None; int_params = [] } []
let x = atom "x" N.Integer
let y = atom "y" N.Integer
let z = atom "z" N.Integer
let r = atom "r" N.Real
let s = atom "s" N.Real
let t = atom "t" N.Real
let zero : expr =
  App { decl_name = "Int"; domain = []; range = N.carrier_sort N.Integer;
        interp = Some 22; int_params = [0; 1] } []
let raw (c:N.carrier) (args:list expr) = App (N.declaration c (L.length args)) args
let binary (c:N.carrier) (a b:expr) = raw c [a; b]
let product (c:N.carrier) (a b:expr) =
  App { decl_name = "*"; domain = [N.carrier_sort c; N.carrier_sort c];
        range = N.carrier_sort c; interp = Some (if c = N.Integer then 17 else 24);
        int_params = [] } [a; b]
let source = raw N.Integer [x; y; z]
let target = N.lower N.Integer x [y; z]
let real_source = raw N.Real [r; s; t]
let real_target = N.lower N.Real r [s; t]
let rec repeat (n:nat) (e:expr) : Tot (list expr) (decreases n) =
  if n = 0 then [] else e :: repeat (n - 1) e
let rec wrap (n:nat) (e:expr) : Tot expr (decreases n) =
  if n = 0 then e
  else App { decl_name = "opaque"; domain = [get_sort e]; range = get_sort e;
             interp = None; int_params = [] } [wrap (n - 1) e]
let maximal = x :: repeat 31 x
let within = wrap 16 x :: repeat 31 x
let over = wrap 17 x :: repeat 31 x
let positive_cases : list (expr & expr) = [
  (source, target);
  (real_source, real_target);
  (target, source);
  (real_target, real_source);
  (raw N.Integer [x; y; z; x], N.lower N.Integer x [y; z; x]);
  (raw N.Real [r; s; t; r], N.lower N.Real r [s; t; r]);
  (raw N.Integer [x; zero; zero], N.lower N.Integer x [zero; zero]);
  (raw N.Integer [x; binary N.Integer y z; zero],
   N.lower N.Integer x [binary N.Integer y z; zero]);
  (raw N.Integer maximal, N.lower N.Integer x (repeat 31 x));
  (raw N.Integer within, N.lower N.Integer (wrap 16 x) (repeat 31 x))
]
let changed (f:func_decl) : expr = App f [x; y; z]
let integer_decl = N.declaration N.Integer 3
let negative_cases : list (expr & expr) = [
  (source, binary N.Integer x (binary N.Integer y z));
  (source, N.lower N.Integer x [z; y]);
  (raw N.Integer [x; zero; zero], binary N.Integer x zero);
  (real_source, binary N.Real r (binary N.Real s t));
  (source, x);
  (changed { integer_decl with decl_name = "spoofed" }, target);
  (changed { integer_decl with interp = None }, target);
  (changed { integer_decl with interp = Some 26 }, target);
  (changed { integer_decl with int_params = [1] }, target);
  (changed { integer_decl with domain = [N.carrier_sort N.Integer; N.carrier_sort N.Integer] }, target);
  (changed { integer_decl with range = N.carrier_sort N.Real }, target);
  (raw N.Integer [x; y; r], target);
  (raw N.Integer [x; y; z], real_target);
  (raw N.Integer (x :: repeat 32 x), N.lower N.Integer x (repeat 32 x));
  (raw N.Integer over, N.lower N.Integer (wrap 17 x) (repeat 31 x));
  (raw N.Integer [Var 0 (N.carrier_sort N.Integer); y; z],
   N.lower N.Integer (Var 0 (N.carrier_sort N.Integer)) [y; z]);
  (raw N.Integer [x; y; z], binary N.Integer (binary N.Integer x z) y);
  (raw N.Integer [x; y; z], raw N.Integer [z; y; x]);
  (source, binary N.Integer x (product N.Integer y z));
  (real_source, binary N.Real r (product N.Real s t))
]

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 48000 && I.v index < 48010) {
    match L.nth positive_cases (I.v index - 48000) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index >= 48100 && I.v index < 48120) {
    match L.nth negative_cases (I.v index - 48100) {
      Some pair -> { let a, b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967294ul }
    }
  } else if (I.v index = 48200) {
    ArenaReplay.check (Rewrite source target) source x
  } else if (I.v index = 48201) {
    ArenaReplay.check (Trans (Rewrite source target) (Refl x)) source x
  } else if (I.v index = 48202) {
    let bad = Rewrite source x;
    ArenaReplay.check (Trans bad (Sym bad)) source source
  } else {
    4294967294ul
  }
}
