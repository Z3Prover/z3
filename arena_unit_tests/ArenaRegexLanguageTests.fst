module ArenaRegexLanguageTests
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
module N = Z3.Regex.LanguageDispatch
module Previous = ArenaRegexGroundTests

let text (ns:list int) =
  App { (S.decl 422 "String" [] G.string_sort) with int_params=ns } []
let atom (name:string) (s:sort) =
  App {decl_name=name; domain=[]; range=s; interp=None; int_params=[]} []
let r = atom "R" H.string_regex_sort
let q = atom "Q" H.string_regex_sort
let v = atom "V" H.string_regex_sort
let s = atom "S" G.string_sort
let t = atom "T" G.string_sort
let ch = atom "ch" G.char_sort
let unit = App (Q.decl op_seq_unit "seq.unit" [G.char_sort] G.string_sort) [ch]
let concat = H.binary op_re_concat "re.++"
let union = H.binary op_re_union "re.union"
let inter = H.binary op_re_inter "re.inter"
let both (a b:expr) = M.connective true [a; b]
let either (a b:expr) = M.connective false [a; b]
let reverse = H.reverse_expr
let to_re = M.to_re
let empty = N.empty
let none = S.empty_expr H.string_regex_sort
let seqconcat (a b:expr) = Q.concat_expr G.string_sort [a; b]
let a = text [97]
let z = text [122]
let abc = text [97; 98; 99]
let cba = text [99; 98; 97]
let first =
  [(reverse (to_re abc), to_re cba);
   (reverse (to_re unit), to_re unit);
   (reverse (to_re (seqconcat s t)), N.reverse_concat s t);
   (empty (union r q), both (empty r) (empty q));
   (empty (concat r q), either (empty r) (empty q))]
let second =
  [(empty (H.star r), C.truth false);
   (empty (H.range_expr a z), C.truth false);
   (empty (K.bounded r 0 4), C.truth false);
   (empty (K.bounded r 2 4), empty r);
   (empty (inter (union r q) v), empty (N.distribute r q v))]
let third =
  [(C.equal none (union r q), both (empty r) (empty q));
   (to_re cba, reverse (to_re abc));
   (empty (K.bounded r 1 1), empty r);
   (empty (H.range_expr a a), C.truth false);
   (C.truth false, empty (H.star r))]
let fourth =
  [(empty (union q r), both (empty q) (empty r));
   (empty (concat q r), either (empty q) (empty r));
   (empty (K.bounded r 0 0), C.truth false);
   (reverse (to_re (seqconcat s a)), N.reverse_concat s a);
   (C.equal none (K.bounded r 2 4), empty r)]
let positive = L.append first (L.append second (L.append third fourth))
let mutate (e:expr) (name:string) (tag:option int) (parameters:list int) =
  match e with App f xs -> App {f with decl_name=name; interp=tag; int_params=parameters} xs | _ -> e
let wrong_domain (e:expr) =
  match e with App f xs -> App {f with domain=[]} xs | _ -> e
let star_empty = empty (H.star r)
let abc_reverse = reverse (to_re abc)
let long = text [97;97;97;97;97;97;97;97;97;97;97;97;97;97;97;97;
                 97;97;97;97;97;97;97;97;97;97;97;97;97;97;97;97;97]
let intseq = SortApp SeqSymbol [Q.int_sort]
let intunit = App (Q.decl op_seq_unit "seq.unit" [Q.int_sort] intseq) [K.numeral 1]
let negative_first =
  [(mutate star_empty "named-equality" (Some op_eq) [], C.truth false);
   (mutate star_empty "=" None [], C.truth false);
   (mutate star_empty "=" (Some op_eq) [1], C.truth false);
   (wrong_domain star_empty, C.truth false);
   (empty (union r q), either (empty r) (empty q));
   (empty (concat r q), both (empty r) (empty q));
   (star_empty, C.truth true);
   (star_empty, empty r);
   (empty (H.range_expr a z), C.truth true);
   (empty (K.bounded r 2 4), C.truth false);
   (empty (K.bounded r 4 2), C.truth false);
   (empty (K.unbounded r 2), empty r);
   (empty (inter r q), C.truth false);
   (empty (inter (union r q) v), empty (union r q))]
let negative_second =
  [(mutate abc_reverse "named-reverse" (Some 437) [], to_re cba);
   (mutate abc_reverse "re.reverse" None [], to_re cba);
   (mutate abc_reverse "re.reverse" (Some 437) [1], to_re cba);
   (wrong_domain abc_reverse, to_re cba);
   (abc_reverse, to_re abc);
   (reverse (to_re unit), to_re a);
   (reverse (to_re (seqconcat s t)), N.reverse_concat t s);
   (reverse (to_re long), to_re long);
   (reverse (to_re (text [196608])), to_re (text [196608]));
   (reverse (to_re intunit), to_re intunit);
   (empty (mutate (H.star r) "named-star" (Some op_re_star) []), C.truth false);
   (empty (mutate (H.range_expr a z) "named-range" (Some 438) []), C.truth false);
   (empty (K.bounded (Var 0 H.string_regex_sort) 0 4), C.truth false);
   (reverse (to_re (App (Q.decl op_seq_unit "seq.unit" [G.char_sort] G.string_sort)
     [Var 0 G.char_sort])), to_re unit)]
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
  if (I.v index >= 35000 && I.v index < 35048) {
    cases_length ();
    let a,b = L.index cases (I.v index-35000);
    if (N.check a b) { ArenaReplay.check (Rewrite a b) a b } else { 1ul }
  } else {
    Previous.run index
  }
}
