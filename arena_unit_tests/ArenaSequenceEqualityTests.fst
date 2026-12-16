module ArenaSequenceEqualityTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module Previous = ArenaSequenceAlgebraTests
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module B = Z3.Seq.BoundaryDispatch
module N = Z3.Seq.EqualityDispatch

let iseq = Previous.integer_seq
let sseq = G.string_sort
let a = Previous.atom iseq "A"
let b = Previous.atom iseq "B"
let d = Previous.atom iseq "D"
let s = Previous.atom sseq "S"
let t = Previous.atom sseq "T"
let x = Previous.atom S.int_sort "x"
let y = Previous.atom S.int_sort "y"
let ch = Previous.atom G.char_sort "ch"
let unit (e:expr) =
  let sort = SortApp SeqSymbol [get_sort e] in
  App (S.decl op_seq_unit "seq.unit" [get_sort e] sort) [e]
let cat = Previous.cat
let text (ns:list int) =
  App { (S.decl 422 "String" [] sseq) with int_params=ns } []
let eq = C.equal
let pref (x y:expr) =
  let sort = get_sort x in
  App (S.decl C.op_prefix (S.seq_name sort "str.prefixof" "seq.prefixof")
    [sort;sort] bool_sort) [x;y]
let conj (p q:expr) = B.junction true [p;q]
let nil = S.empty_expr iseq
let one = unit (C.numeral 1)
let two = unit (C.numeral 2)
let ux = unit x
let uy = unit y
let first =
  [(eq (cat iseq [a;b]) (cat iseq [a;d]), eq b d);
   (eq (cat iseq [ux;a]) (cat iseq [uy;b]), conj (eq x y) (eq a b));
   (eq (cat iseq [one;a]) (cat iseq [two;b]), C.truth false);
   (eq (cat sseq [unit ch;s]) (text [97;98;99]),
     conj (eq (G.character 97) ch) (eq s (text [98;99])));
   (eq (cat sseq [text [97;98;99];s]) (cat sseq [text [97;98];t]),
     eq t (cat sseq [text [99];s]))]
let second =
  [(eq (cat sseq [text [97;98;99];s]) (cat sseq [text [97;98;100];t]), C.truth false);
   (eq (cat iseq [a;cat iseq [one;b]]) (cat iseq [a;b]), C.truth false);
   (eq (cat iseq [a;b]) (cat iseq [a;cat iseq [d;b]]), eq nil d);
   (eq (cat iseq [a;b]) (cat iseq [a;cat iseq [ux;b]]), C.truth false);
   (pref (cat sseq [text [97;98];s]) (cat sseq [text [97;98;99];t]),
     pref s (cat sseq [text [99];t]))]
let third =
  [(pref (cat sseq [text [97;98];s]) (cat sseq [text [97;99];t]), C.truth false);
   (pref (cat iseq [one;a]) (cat iseq [two;b]), C.truth false);
   (eq b d, eq (cat iseq [a;b]) (cat iseq [a;d]));
   (conj (eq y x) (eq a b), eq (cat iseq [ux;a]) (cat iseq [uy;b]));
   (C.truth false, eq (cat iseq [one;a]) (cat iseq [two;b]))]
let fourth =
  [(conj (eq ch (G.character 97)) (eq s (text [98;99])),
     eq (cat sseq [unit ch;s]) (text [97;98;99]));
   (eq t (cat sseq [text [99];s]),
     eq (cat sseq [text [97;98;99];s]) (cat sseq [text [97;98];t]));
   (C.truth false, eq (cat sseq [text [97;98;99];s]) (cat sseq [text [97;98;100];t]));
   (C.truth false, eq (cat iseq [a;cat iseq [one;b]]) (cat iseq [a;b]));
   (eq nil d, eq (cat iseq [a;b]) (cat iseq [a;cat iseq [d;b]]))]
let positive = L.append first (L.append second (L.append third fourth))
let mutate (e:expr) (kind:nat) =
  match e with
  | App f xs ->
    App (if kind=0 then {f with decl_name="uninterpreted"}
         else if kind=1 then {f with interp=None}
         else if kind=2 then {f with int_params=[1]} else {f with domain=[]}) xs
  | _ -> e
let bad (e out:expr) = L.map (fun k -> mutate e k,out) [0;1;2;3]
let root1 = eq (cat iseq [a;b]) (cat iseq [a;d])
let root2 = pref (cat iseq [one;a]) (cat iseq [two;b])
let root3 = eq (cat sseq [unit ch;s]) (text [97;98;99])
let negative_first =
  [(root1,eq b a);
   (eq (cat iseq [a;b]) (cat iseq [b;a]),C.truth true);
   (root2,C.truth true);
   (root3,conj (eq (G.character 98) ch) (eq s (text [98;99])));
   (eq (cat iseq [ux;a]) (cat iseq [uy;b]),conj (eq x y) (eq a d));
   (pref (cat sseq [text [97;98];s]) (cat sseq [text [97;98;99];t]),
     pref s (cat sseq [text [100];t]));
   (eq (cat iseq [a;b]) (cat iseq [a;cat iseq [d;b]]),eq nil a);
   (eq (cat iseq [a;b]) (cat iseq [a;cat iseq [d;b]]),C.truth false);
   (eq (cat iseq [a;b]) (cat iseq [a;cat iseq [ux;b]]),C.truth true);
   (pref (cat iseq [ux;a]) (cat iseq [uy;b]),C.truth false);
   (eq (cat iseq [ux;a]) (cat iseq [uy;b]),eq x y);
   (eq (cat sseq [text [97];s]) (cat sseq [text [98];t]),eq s t);
   (eq (cat iseq [a;b]) (cat iseq [a;d]),eq (cat sseq [s;t]) s)]
let negative_second =
  L.append (bad root1 (eq b d))
    (L.append (bad root2 (C.truth false))
      (L.append (bad root3 (conj (eq (G.character 97) ch) (eq s (text [98;99]))))
        [(eq (cat iseq [Var 0 iseq;b]) (cat iseq [Var 0 iseq;d]),eq b d);
         (pref (cat sseq [text [97];Var 0 sseq]) (cat sseq [text [97];t]),
           pref (Var 0 sseq) t);
         (eq (cat iseq (L.append (S.repeat_expr a 513) [b]))
             (cat iseq (L.append (S.repeat_expr a 513) [d])),eq b d)]))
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

let contains (s p:expr) =
  let sort = get_sort s in
  App (S.decl C.op_contains (S.seq_name sort "str.contains" "seq.contains")
    [sort;sort] bool_sort) [s;p]
let ground_word = cat iseq [one;two]
let ground_needle = unit (C.numeral 3)
let ground_absent = contains ground_word ground_needle
let ground_present = contains (cat iseq [one;one;two]) (cat iseq [one;two])
let ground_first =
  [(ground_absent,C.truth false);
   (ground_present,C.truth true);
   (contains (text [97;98]) (text [99]),C.truth false);
   (contains (text [97;98;97;98]) (text [98;97]),C.truth true)]
let ground_positive = L.append ground_first (L.map (fun (a,b) -> b,a) ground_first)
let ground_negative =
  L.append
    [(ground_absent,C.truth true);
     (ground_present,C.truth false);
     (contains ux uy,C.truth false);
     (contains ux uy,C.truth true);
     (contains a ground_needle,C.truth false);
     (contains (unit (Var 0 S.int_sort)) ground_needle,C.truth false);
     (contains (cat iseq (S.repeat_expr one 513)) ground_needle,C.truth false);
     (contains (unit (G.character 196608)) (unit (G.character 97)),C.truth false)]
    (L.append (bad ground_absent (C.truth false))
      (L.map (fun k -> contains ground_word (mutate ground_needle k),C.truth false) [0;1;2;3]))
let ground_cases = L.append ground_positive ground_negative
let ground_cases_length () : Lemma (L.length ground_cases == 24) =
  assert_norm (L.length ground_cases == 24)
let ground_positive_controls () : Lemma True =
  assert_norm (L.for_all (fun (a,b) -> N.check a b) ground_positive)
let ground_negative_controls () : Lemma True =
  assert_norm (L.for_all (fun (a,b) -> not (N.check a b)) ground_negative)

let boundary_source = contains (cat sseq [text [97;97;97];s;text [97;97;97]]) (text [98])
let boundary_target = contains s (text [98])
let boundary_needle = cat iseq [ground_needle;a]
let boundary_absent = contains ground_word boundary_needle
let boundary_first =
  [(boundary_source,boundary_target);
   (contains (cat iseq [one;a;two]) ground_needle,contains a ground_needle);
   (contains (cat iseq [a;one;b;two]) ground_needle,contains (cat iseq [a;b]) ground_needle);
   (boundary_absent,eq boundary_needle nil)]
let boundary_positive = L.append boundary_first (L.map (fun (a,b) -> b,a) boundary_first)
let boundary_unknown = contains (cat iseq [ux;a]) ground_needle
let boundary_unknown_target = contains a ground_needle
let boundary_negative =
  L.append
    [(contains (cat sseq [text [98];s;text [97]]) (text [98]),boundary_target);
     (boundary_source,contains t (text [98]));
     (boundary_unknown,boundary_unknown_target);
     (contains (cat iseq [one;ux]) boundary_needle,C.truth false);
     (contains (cat sseq [text [97];s;text [97]]) (text [97;98]),
       contains s (text [97;98]));
     (contains (cat iseq [one;a]) nil,C.truth false);
     (contains (cat iseq [one;Var 0 iseq;two]) ground_needle,C.truth false);
     (contains (cat iseq (L.append (S.repeat_expr one 513) [a])) ground_needle,
       boundary_unknown_target)]
    (L.append (bad boundary_source boundary_target)
      (L.map (fun k ->
        contains (cat sseq [mutate (unit (G.character 97)) k;s;text [97;97;97]]) (text [98]),
        boundary_target) [0;1;2;3]))
let boundary_cases = L.append boundary_positive boundary_negative
let boundary_cases_length () : Lemma (L.length boundary_cases == 24) =
  assert_norm (L.length boundary_cases == 24)
let boundary_positive_controls () : Lemma True =
  assert_norm (L.for_all (fun (a,b) -> N.check a b) boundary_positive)
let boundary_negative_controls () : Lemma True =
  assert_norm (L.for_all (fun (a,b) -> not (N.check a b)) boundary_negative)

let expansion_first =
  [(contains ux b,B.junction false [pref b ux;eq b nil]);
   (contains (cat iseq [ux;a]) b,
     B.junction false [pref b (cat iseq [ux;a]);contains a b]);
   (contains (cat iseq [ux;uy]) b,
     B.junction false [pref b (cat iseq [ux;uy]);pref b uy;eq b nil])]
let expansion_positive =
  L.append expansion_first (L.map (fun (a,b) -> b,a) expansion_first)
let expansion_root = fst (L.index expansion_first 1)
let expansion_target = snd (L.index expansion_first 1)
let expansion_negative =
  L.append
    [(expansion_root,B.junction false [pref b ux;contains a b]);
     (expansion_root,B.junction false [pref b (cat iseq [ux;a]);contains d b]);
     (contains a b,C.truth true);
     (contains (cat iseq [unit (Var 0 S.int_sort);a]) b,expansion_target)]
    (bad expansion_root expansion_target)
let expansion_cases = L.append expansion_positive expansion_negative

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index >= 46100 && I.v index < 46114) {
    match L.nth expansion_cases (I.v index-46100) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967295ul }
    }
  } else if (I.v index = 46120) {
    ArenaReplay.check (Rewrite expansion_root expansion_target) expansion_root (C.truth false)
  } else if (I.v index = 46121) {
    ArenaReplay.check (Trans (Rewrite expansion_root expansion_target) (Refl s)) expansion_root s
  } else if (I.v index = 46122) {
    let p = Rewrite (contains a b) (C.truth true);
    ArenaReplay.check (Trans p (Sym p)) (contains a b) (contains a b)
  } else if (I.v index >= 46027 && I.v index < 46051) {
    boundary_cases_length ();
    let a,b = L.index boundary_cases (I.v index-46027);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 46051) {
    ArenaReplay.check (Rewrite boundary_source boundary_target) boundary_source (C.truth false)
  } else if (I.v index = 46052) {
    let other = Previous.atom bool_sort "other";
    ArenaReplay.check (Trans (Rewrite boundary_source boundary_target) (Refl other))
      boundary_source other
  } else if (I.v index = 46053) {
    let p = Rewrite boundary_unknown boundary_unknown_target;
    ArenaReplay.check (Trans p (Sym p)) boundary_unknown boundary_unknown
  } else if (I.v index >= 46000 && I.v index < 46024) {
    ground_cases_length ();
    let a,b = L.index ground_cases (I.v index-46000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 46024) {
    ArenaReplay.check (Rewrite ground_absent (C.truth false)) ground_absent (C.truth true)
  } else if (I.v index = 46025) {
    let other = Previous.atom bool_sort "other";
    ArenaReplay.check (Trans (Rewrite ground_absent (C.truth false)) (Refl other))
      ground_absent other
  } else if (I.v index = 46026) {
    let e = contains ux uy;
    let p = Rewrite e (C.truth false);
    ArenaReplay.check (Trans p (Sym p)) e e
  } else if (I.v index >= 6600 && I.v index < 6628) {
    let pairs = L.append (Previous.cases Previous.string_seq) (Previous.cases Previous.integer_seq);
    let a,b = Previous.at (I.v index-6600) pairs;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 6700 && I.v index < 6716) {
    let a,b = Previous.at (I.v index-6700) Previous.controls;
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index >= 37000 && I.v index < 37048) {
    cases_length ();
    let a,b = L.index cases (I.v index-37000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index = 37048) {
    let a = Previous.atom bool_sort "p";
    ArenaReplay.check (Refl a) a a
  } else if (I.v index = 37050) {
    let source,target = L.index first 0;
    ArenaReplay.check (Rewrite source target) source (C.truth false)
  } else if (I.v index = 37051) {
    let source,target = L.index first 0;
    let other = Previous.atom bool_sort "other";
    ArenaReplay.check (Trans (Rewrite source target) (Refl other)) source other
  } else if (I.v index = 37052) {
    let a = Previous.atom bool_sort "p";
    let b = Previous.atom bool_sort "q";
    let p = Rewrite a b;
    ArenaReplay.check (Trans p (Sym p)) a a
  } else {
    let a = Previous.atom bool_sort "p";
    let b = Previous.atom bool_sort "q";
    ArenaReplay.check (Rewrite a b) a b
  }
}
