module ArenaRegexIntervalWordTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module M = Z3.Regex.MembershipDispatch
module G = Z3.Seq.GroundDispatch
module Q = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module N = Z3.Regex.IntervalWordDispatch
module Previous = ArenaRegexLanguageTests

let text (ns:list int) =
  App { (S.decl 422 "String" [] G.string_sort) with int_params=ns } []
let atom (name:string) (s:sort) =
  App {decl_name=name; domain=[]; range=s; interp=None; int_params=[]} []
let r = atom "R" H.string_regex_sort
let s = atom "S" G.string_sort
let t = atom "T" G.string_sort
let u = atom "U" G.string_sort
let p = atom "p" bool_sort
let nil = text []
let concat = H.binary op_re_concat "re.++"
let union = H.binary op_re_union "re.union"
let inter = H.binary op_re_inter "re.inter"
let diff = H.binary op_re_diff "re.diff"
let range (lo hi:int) = H.range_expr (text [lo]) (text [hi])
let to_re = M.to_re
let member = M.member
let both (a b:expr) = M.connective true [a;b]
let seqconcat (a b:expr) = Q.concat_expr G.string_sort [a;b]
let empty_test (a:expr) = C.equal (C.length a) (C.numeral 0)
let optional (a b:expr) = H.choose (empty_test a) (C.truth true) (member a b)
let singleton_concat = concat (to_re s) (to_re t)
let merged = to_re (seqconcat s t)
let adjacent = union (range 97 99) (range 100 102)
let first =
  [(singleton_concat, merged);
   (union (range 97 98) (range 97 122), range 97 122);
   (adjacent, range 97 102);
   (inter (range 97 102) (range 100 122), range 100 102);
   (diff (range 97 122) (range 97 109), range 110 122)]
let second =
  [(member nil (concat r (to_re s)), both (member nil r) (C.equal nil s));
   (member u (H.choose p (to_re s) (to_re t)), C.equal u (H.choose p s t));
   (member s (union (to_re nil) r), optional s r);
   (member nil (concat (to_re s) r), both (C.equal nil s) (member nil r));
   (union (range 100 102) (range 97 99), range 97 102)]
let third =
  [(merged, singleton_concat);
   (range 97 122, union (range 97 98) (range 97 122));
   (range 100 102, inter (range 97 102) (range 100 122));
   (range 110 122, diff (range 97 122) (range 97 109));
   (both (member nil r) (C.equal nil s), member nil (concat r (to_re s)))]
let fourth =
  [(C.equal u (H.choose p s t), member u (H.choose p (to_re s) (to_re t)));
   (optional s r, member s (union (to_re nil) r));
   (both (C.equal nil s) (member nil r), member nil (concat (to_re s) r));
   (union (range 97 102) (range 100 122), range 97 122);
   (inter (range 97 122) (range 100 102), range 100 102)]
let positive = L.append first (L.append second (L.append third fourth))
let mutate (e:expr) (name:string) (tag:option int) (parameters:list int) =
  match e with App f xs -> App {f with decl_name=name; interp=tag; int_params=parameters} xs | _ -> e
let wrong_domain (e:expr) =
  match e with App f xs -> App {f with domain=[]} xs | _ -> e
let conditional = member u (H.choose p (to_re s) (to_re t))
let long = text [97;97;97;97;97;97;97;97;97;97;97;97;97;97;97;97;
                 97;97;97;97;97;97;97;97;97;97;97;97;97;97;97;97;97]
let negative_first =
  [(mutate adjacent "named-union" (Some op_re_union) [], range 97 102);
   (mutate adjacent "re.union" None [], range 97 102);
   (mutate adjacent "re.union" (Some op_re_union) [1], range 97 102);
   (wrong_domain adjacent, range 97 102);
   (adjacent, range 97 103);
   (union (range 97 98) (range 100 102), range 97 102);
   (inter (range 97 102) (range 100 122), range 97 102);
   (diff (range 97 122) (range 97 109), range 109 122);
   (diff (range 97 122) (range 100 109), range 110 122);
   (singleton_concat, to_re (seqconcat t s));
   (member (text [97]) (concat r (to_re s)),
     both (member (text [97]) r) (C.equal (text [97]) s));
   (member nil (concat r (to_re s)), M.connective false [member nil r;C.equal nil s]);
   (member s (union (to_re nil) r),
     H.choose (C.equal (C.length s) (C.numeral 1)) (C.truth true) (member s r));
   (member s (union (to_re nil) r),
     H.choose (empty_test s) (member s r) (C.truth true))]
let negative_second =
  [(mutate conditional "named-membership" (Some 442) [], C.equal u (H.choose p s t));
   (mutate conditional "str.in_re" None [], C.equal u (H.choose p s t));
   (mutate conditional "str.in_re" (Some 442) [1], C.equal u (H.choose p s t));
   (wrong_domain conditional, C.equal u (H.choose p s t));
   (conditional, C.equal u (H.choose p t s));
   (member u (H.choose (C.numeral 1) (to_re s) (to_re t)),
     C.equal u (H.choose (C.numeral 1) s t));
   (union (H.range_expr long (text [122])) (range 97 122), range 97 122);
   (union (range 196608 196608) (range 97 122), range 97 122);
   (member s (union r (to_re nil)), optional s r);
   (concat (to_re (Var 0 G.string_sort)) (to_re t), merged);
   (union (H.range_expr (C.numeral 97) (text [122])) (range 97 122), range 97 122);
   (union (range 100 97) (range 97 122), range 97 122);
   (member u (H.choose (Var 0 bool_sort) (to_re s) (to_re t)), C.equal u (H.choose p s t));
   (member s (union (to_re (text [196608])) r), optional s r)]
let negative = L.append negative_first negative_second
let cases = L.append positive negative
let cases_length () : Lemma (L.length cases == 48) = assert_norm (L.length cases == 48)
let first_positive () : Lemma True = assert_norm (L.for_all (fun (x,y) -> N.check x y) first)
let second_positive () : Lemma True = assert_norm (L.for_all (fun (x,y) -> N.check x y) second)
let third_positive () : Lemma True = assert_norm (L.for_all (fun (x,y) -> N.check x y) third)
let fourth_positive () : Lemma True = assert_norm (L.for_all (fun (x,y) -> N.check x y) fourth)
let first_negative () : Lemma True =
  assert_norm (L.for_all (fun (x,y) -> not (N.check x y)) negative_first)
let second_negative () : Lemma True =
  assert_norm (L.for_all (fun (x,y) -> not (N.check x y)) negative_second)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 36000 && I.v index < 36048) {
    cases_length ();
    let a,b = L.index cases (I.v index-36000);
    if (N.check a b) { ArenaReplay.check (Rewrite a b) a b } else { 1ul }
  } else {
    Previous.run index
  }
}
