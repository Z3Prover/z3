module ArenaRegexLoopAlgebraTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module K = Z3.Regex.LoopDispatch
module M = Z3.Regex.MembershipDispatch
module A = Z3.Regex.AlgebraDispatch
module G = Z3.Seq.GroundDispatch
module C = Z3.Seq.ScalarDispatch
module N = Z3.Regex.LoopAlgebraDispatch
module Previous = ArenaRegexIntervalWordTests

let atom (name:string) (s:sort) =
  App {decl_name=name; domain=[]; range=s; interp=None; int_params=[]} []
let r = atom "R" H.string_regex_sort
let q = atom "Q" H.string_regex_sort
let full = S.full_expr H.string_regex_sort
let concat = H.binary op_re_concat "re.++"
let union = H.binary op_re_union "re.union"
let inter = H.binary op_re_inter "re.inter"
let text (ns:list int) =
  App { (S.decl 422 "String" [] G.string_sort) with int_params=ns } []
let nonempty = A.plus (H.allchar_expr H.string_regex_sort)
let abc = M.to_re (text [97;98;99])
let first =
  [(concat full (union (concat full r) q), union (concat full r) (concat full q));
   (concat (inter (concat r full) (concat q full)) full, inter (concat r full) (concat q full));
   (concat (K.bounded r 2 4) (K.bounded r 3 6), K.bounded r 5 10);
   (concat (K.unbounded r 2) (K.unbounded r 3), K.unbounded r 5);
   (concat (K.bounded r 2 4) (K.unbounded r 3), K.unbounded r 5);
   (concat (K.bounded r 2 4) (H.star r), K.unbounded r 2);
   (concat (K.unbounded r 2) (H.star r), K.unbounded r 2);
   (concat (K.bounded r 2 4) r, K.bounded r 3 5);
   (union nonempty abc, nonempty);
   (inter nonempty abc, abc)]
let positive = L.append first (L.map (fun (x,y) -> y,x) first)
let mutate (e:expr) (name:string) (tag:option int) (parameters:list int) =
  match e with App f xs -> App {f with decl_name=name; interp=tag; int_params=parameters} xs | _ -> e
let wrong_domain (e:expr) =
  match e with App f xs -> App {f with domain=[]} xs | _ -> e
let negative_first =
  let x,y = L.index first 2 in
  [(mutate x "named-concat" (Some op_re_concat) [],y);
   (mutate x "re.++" None [],y);
   (mutate x "re.++" (Some op_re_concat) [1],y);
   (wrong_domain x,y);
   (x,K.bounded r 5 9);
   (x,K.bounded r 6 10);
   (concat (K.bounded r 4 2) (K.bounded r 3 6),K.bounded r 7 8);
   (concat (K.bounded r 2 4) (K.bounded q 3 6),y);
   (concat (K.unbounded r 2) (K.unbounded q 3),K.unbounded r 5);
   (concat (K.bounded r 2 4) (H.star q),K.unbounded r 2);
   (concat (K.bounded r 2 4) q,K.bounded r 3 5);
   (concat (K.bounded r 2 4) r,K.bounded r 2 4);
   (concat (K.unbounded r 2) (H.star r),K.unbounded r 3);
   (concat (K.bounded (Var 0 H.string_regex_sort) 2 4) (Var 0 H.string_regex_sort),
    K.bounded (Var 0 H.string_regex_sort) 3 5)]
let long = text [97;97;97;97;97;97;97;97;97;97;97;97;97;97;97;97;
                 97;97;97;97;97;97;97;97;97;97;97;97;97;97;97;97;97]
let negative_second =
  [(union nonempty (M.to_re (text [])),nonempty);
   (inter nonempty (M.to_re (text [])),M.to_re (text []));
   (union nonempty (M.to_re (atom "s" G.string_sort)),nonempty);
   (union nonempty (M.to_re long),nonempty);
   (inter nonempty abc,nonempty);
   (union nonempty abc,abc);
   (union (A.plus (atom "re.allchar" H.string_regex_sort)) abc,nonempty);
   (union (A.plus (mutate (H.allchar_expr H.string_regex_sort) "re.allchar" None [])) abc,nonempty);
   (union nonempty (mutate abc "str.to_re" None []),nonempty);
   (union nonempty (M.to_re (text [196608])),nonempty);
   (concat full (inter (concat full r) q),union (concat full r) (concat full q));
   (concat (inter (concat r full) (concat q r)) full,inter (concat r full) (concat q r));
   (concat full (union (concat r full) q),union (concat r full) (concat full q));
   (concat (inter (concat r full) (concat q full)) r,inter (concat r full) (concat q full))]
let negative = L.append negative_first negative_second
let cases = L.append positive negative
let cases_length () : Lemma (L.length cases==48) = assert_norm (L.length cases==48)
let positive_controls () : Lemma True =
  assert_norm (L.for_all (fun (x,y) -> N.check x y) positive)
let negative_controls () : Lemma True =
  assert_norm (L.for_all (fun (x,y) -> not (N.check x y)) negative)

let boundary_v = atom "V" H.string_regex_sort
let boundary_nested = H.star (union (union (H.star r) q) (A.plus boundary_v))
let boundary_flat = H.star (union (union r q) boundary_v)
let boundary_unfolded (r:expr) =
  union (M.to_re (text [])) (concat r (H.star r))
let boundary_equal = C.equal (H.star r) (boundary_unfolded r)
let boundary_first =
  [(boundary_nested,boundary_flat);
   (boundary_equal,C.truth true);
   (C.equal (H.star abc) (boundary_unfolded abc),C.truth true)]
let boundary_positive =
  L.append boundary_first (L.map (fun (a,b) -> b,a) boundary_first)
let boundary_negative =
  [(boundary_nested,H.star (union r boundary_v));
   (H.star (union (union r q) boundary_v),union (union r q) boundary_v);
   (C.equal (H.star r) (union (M.to_re (text [])) (concat q (H.star r))),C.truth true);
   (boundary_equal,C.truth false);
   (mutate boundary_nested "re.*" None [],boundary_flat);
   (mutate boundary_nested "re.*" (Some op_re_star) [1],boundary_flat);
   (C.equal (H.star (Var 0 H.string_regex_sort))
      (boundary_unfolded (Var 0 H.string_regex_sort)),C.truth true);
   (wrong_domain boundary_equal,C.truth true)]
let boundary_cases = L.append boundary_positive boundary_negative

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index>=46300 && I.v index<46314) {
    match L.nth boundary_cases (I.v index-46300) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967295ul }
    }
  } else if (I.v index=46320) {
    ArenaReplay.check (Rewrite boundary_nested boundary_flat) boundary_nested r
  } else if (I.v index=46321) {
    ArenaReplay.check (Trans (Rewrite boundary_nested boundary_flat) (Refl r)) boundary_nested r
  } else if (I.v index=46322) {
    let p = Rewrite r q;
    ArenaReplay.check (Trans p (Sym p)) r r
  } else if (I.v index>=40000 && I.v index<40048) {
    cases_length ();
    let a,b = L.index cases (I.v index-40000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index=40050) {
    let a,b = L.index first 2;
    ArenaReplay.check (Rewrite a b) a r
  } else if (I.v index=40051) {
    let a,b = L.index first 2;
    ArenaReplay.check (Trans (Rewrite a b) (Refl r)) a r
  } else if (I.v index=40052) {
    let p = Rewrite r q;
    ArenaReplay.check (Trans p (Sym p)) r r
  } else {
    Previous.run index
  }
}
