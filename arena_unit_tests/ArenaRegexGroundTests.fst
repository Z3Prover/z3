module ArenaRegexGroundTests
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
module G = Z3.Seq.GroundDispatch
module Q = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module N = Z3.Regex.GroundDispatch
module Previous = ArenaRegexStructuralTests

let text (ns:list int) =
  App { (S.decl 422 "String" [] G.string_sort) with int_params=ns } []
let a = text [97]
let b = text [98]
let ab = text [97; 98]
let aa = text [97; 97]
let z = text [122]
let az = H.range_expr a z
let epsilon = S.epsilon_expr H.string_regex_sort
let empty = S.empty_expr H.string_regex_sort
let full = S.full_expr H.string_regex_sort
let r = App { decl_name="R"; domain=[]; range=H.string_regex_sort; interp=None; int_params=[] } []
let to_re = M.to_re
let union = H.binary op_re_union "re.union"
let inter = H.binary op_re_inter "re.inter"
let diff = H.binary op_re_diff "re.diff"
let concat = H.binary op_re_concat "re.++"
let claim (s r:expr) (result:bool) = (M.member s r, C.truth result)
let power (s:expr) (n:int) =
  App (Q.decl Q.op_seq_power "seq.power" [G.string_sort; Q.int_sort] G.string_sort)
    [s; K.numeral n]
let positive_first =
  [(H.range_expr z a, empty);
   (H.range_expr a a, to_re a);
   claim (text [97; 98; 99]) (concat az full) true;
   claim (text [97; 97; 97]) (K.bounded (to_re a) 2 4) true;
   claim (power ab 9) (H.star (to_re ab)) true]
let positive_second =
  [claim a (union r (to_re a)) true;
   claim a (inter r (to_re b)) false;
   claim a (inter r (S.complement_expr H.string_regex_sort (to_re a))) false;
   claim a (concat (union epsilon r) (union r (to_re a))) true;
   claim aa (H.star (union r (to_re a))) true]
let positive_third =
  [claim a (H.allchar_expr H.string_regex_sort) true;
   claim ab (H.allchar_expr H.string_regex_sort) false;
   claim a az true;
   claim (text [123]) az false;
   claim b (to_re a) false]
let positive_fourth =
  [claim a (diff (to_re a) (to_re b)) true;
   claim a (inter full (to_re a)) true;
   claim a (concat epsilon (to_re a)) true;
   claim (Q.empty_expr G.string_sort) (H.star r) true;
   claim (Q.empty_expr G.string_sort) (K.bounded r 0 0) true]
let positive_cases = L.append positive_first
  (L.append positive_second (L.append positive_third positive_fourth))
let mutate (e:expr) (name:string) (tag:option int) (parameters:list int) =
  match e with
  | App f xs -> App {f with decl_name=name; interp=tag; int_params=parameters} xs
  | _ -> e
let wrong_domain (e:expr) =
  match e with App f xs -> App {f with domain=[]} xs | _ -> e
let range = H.range_expr z a
let member = M.member a (to_re a)
let long = text [97;97;97;97;97;97;97;97;97;97;97;97;97;97;97;97;
                 97;97;97;97;97;97;97;97;97;97;97;97;97;97;97;97;97]
let negative_cases =
  [(mutate range "named-range" (Some 438) [], empty);
   (mutate range "re.range" None [], empty);
   (mutate range "re.range" (Some 438) [1], empty);
   (wrong_domain range, empty);
   (mutate member "named-member" (Some 442) [], C.truth true);
   (mutate member "str.in_re" None [], C.truth true);
   (mutate member "str.in_re" (Some 442) [1], C.truth true);
   (wrong_domain member, C.truth true);
   claim (text [196608]) (to_re (text [196608])) true;
   claim (App (Q.decl op_seq_unit "seq.unit" [G.char_sort] G.string_sort)
     [Var 0 G.char_sort]) (H.allchar_expr H.string_regex_sort) true;
   claim a r true;
   claim b (union r (to_re a)) false;
   claim a (inter r (to_re a)) true;
   claim a (diff r (to_re b)) true;
   claim a (concat r (to_re a)) true;
   claim b (H.star (to_re a)) false;
   claim a (K.bounded (to_re a) 1 9) true;
   claim long (to_re long) true;
   claim (App {decl_name="ints"; domain=[]; range=SortApp SeqSymbol [Q.int_sort];
     interp=None; int_params=[]} []) r true;
   claim aa (H.star (to_re a)) false;
   claim aa (H.star (union (to_re a) (to_re aa))) true;
   claim (text [97; 97; 98]) (concat (concat (to_re a) (to_re a)) (to_re b)) true;
   claim a (K.bounded (to_re a) 1 4294967295) true;
   claim a (H.star (concat r full)) true;
   claim a (S.complement_expr H.string_regex_sort (to_re a)) true;
   claim a (S.complement_expr H.string_regex_sort r) true;
   claim aa (S.complement_expr H.string_regex_sort (H.star (union (to_re a) (to_re aa)))) false;
   claim a (mutate (S.complement_expr H.string_regex_sort (to_re b))
     "named-complement" (Some 408) []) true]
let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 48) =
  assert_norm (L.length cases == 48)
let positive_controls_first () : Lemma True =
  assert_norm (L.for_all (fun (x,y) -> N.check x y) positive_first)
let positive_controls_second () : Lemma True =
  assert_norm (L.for_all (fun (x,y) -> N.check x y) positive_second)
let positive_controls_third () : Lemma True =
  assert_norm (L.for_all (fun (x,y) -> N.check x y) positive_third)
let positive_controls_fourth () : Lemma True =
  assert_norm (L.for_all (fun (x,y) -> N.check x y) positive_fourth)
let refusal_controls () : Lemma True =
  assert_norm (L.for_all (fun (x,y) -> not (N.check x y)) negative_cases)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 34000 && I.v index < 34048) {
    cases_length ();
    let a,b = L.index cases (I.v index-34000);
    if (N.check a b) { ArenaReplay.check (Rewrite a b) a b } else { 1ul }
  } else {
    Previous.run index
  }
}
