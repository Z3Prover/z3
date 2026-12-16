module ArenaSequenceReplacementTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module Previous = ArenaSequenceEqualityTests
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module N = Z3.Seq.ReplacementDispatch

let a = Previous.a
let b = Previous.b
let d = Previous.d
let s = Previous.s
let x = Previous.x
let iseq = Previous.iseq
let sseq = Previous.sseq
let unit = Previous.unit
let cat = Previous.cat
let text = Previous.text
let nil = S.empty_expr iseq
let one = unit (C.numeral 1)
let two = unit (C.numeral 2)
let three = unit (C.numeral 3)
let repl (s p r:expr) =
  let t = get_sort s in
  App (S.decl 418 (S.seq_name t "str.replace" "seq.replace") [t;t;t] t) [s;p;r]
let contains (s p:expr) =
  let t = get_sort s in
  App (S.decl C.op_contains (S.seq_name t "str.contains" "seq.contains")
    [t;t] bool_sort) [s;p]
let extract (s i n:expr) =
  let t = get_sort s in
  App (S.decl 415 (S.seq_name t "str.substr" "seq.extract")
    [t;S.int_sort;S.int_sort] t) [s;i;n]
let at (s i:expr) =
  let t = get_sort s in
  App (S.decl 416 (S.seq_name t "str.at" "seq.at") [t;S.int_sort] t) [s;i]
let length = C.length
let first =
  [(repl (text [97;98;97;98;97]) (text [98;97]) (text [99]),text [97;99;98;97]);
   (repl (cat iseq [a;b]) a d,cat iseq [d;b]);
   (repl (cat sseq [text [97;98;99;97];s]) (text [98;99]) (text [88]),
     cat sseq [text [97;88;97];s]);
   (repl (cat iseq [one;two;a]) two b,cat iseq [one;b;a]);
   (repl (cat iseq [one;a]) two b,cat iseq [one;repl a two b])]
let second =
  [(repl (cat iseq [one;unit x;a]) two b,cat iseq [one;repl (cat iseq [unit x;a]) two b]);
   (repl s (at s (C.numeral 0)) (text []),extract s (C.numeral 1) (length s));
   (contains (repl s (text [97]) (text [98])) (text [99]),contains s (text [99]));
   (contains (repl a one two) three,contains a three);
   (contains (extract (cat iseq [repl a one two;b]) x (C.numeral 7)) three,
     contains (extract (cat iseq [a;b]) x (C.numeral 7)) three)]
let positive = L.append first (L.append second
  (L.map (fun (a,b) -> b,a) (L.append first second)))
let mutate (e:expr) (kind:nat) =
  match e with
  | App f xs ->
    App (if kind=0 then {f with decl_name="uninterpreted"}
         else if kind=1 then {f with interp=None}
         else if kind=2 then {f with int_params=[1]} else {f with domain=[]}) xs
  | _ -> e
let bad (e out:expr) = L.map (fun k -> mutate e k,out) [0;1;2;3]
let negative_first =
  [(repl (text [97;98;97;98;97]) (text [98;97]) (text [99]),text [97;99;99]);
   (repl (cat iseq [a;b]) a d,cat iseq [b;d]);
   (repl (cat iseq [unit x;a]) two b,cat iseq [unit x;repl a two b]);
   (repl (cat iseq [a;b]) b d,cat iseq [a;d]);
   (repl (cat iseq [one;a]) two b,cat iseq [b;a]);
   (repl s (at s (C.numeral 1)) (text []),extract s (C.numeral 1) (length s));
   (repl s (at s (C.numeral 0)) (text []),extract s (C.numeral 1) (C.numeral 0));
   (contains (repl a one three) three,contains a three);
   (contains (repl a three two) three,contains a three);
   (contains (extract (repl a one (cat iseq [two;two])) x (C.numeral 1)) three,
     contains (extract a x (C.numeral 1)) three);
   (contains (repl a (cat iseq [one;two]) two) three,contains a three);
   (contains (repl a one (unit x)) three,contains a three);
   (repl a nil b,cat iseq [a;b]);
   (repl (cat iseq [one;a]) two b,cat sseq [s;s]);
   (repl (cat iseq [Var 0 iseq;b]) (Var 0 iseq) d,cat iseq [d;b]);
   (repl (cat iseq (S.repeat_expr a 513)) a b,b)]
let negative_second =
  let p,q = L.index first 0 in
  let r,t = L.index second 2 in
  let u,v = L.index second 4 in
  L.append (bad p q) (L.append (bad r t) (bad u v))
let negative = L.append negative_first negative_second
let cases = L.append positive negative
let cases_length () : Lemma (L.length cases==48) = assert_norm (L.length cases==48)
let first_positive () : Lemma True = assert_norm (L.for_all (fun (x,y) -> N.check x y) first)
let second_positive () : Lemma True = assert_norm (L.for_all (fun (x,y) -> N.check x y) second)
let first_negative () : Lemma True =
  assert_norm (L.for_all (fun (x,y) -> not (N.check x y)) negative_first)
let second_negative () : Lemma True =
  assert_norm (L.for_all (fun (x,y) -> not (N.check x y)) negative_second)

let length_first =
  [(length (repl s (text [97;98]) (text [99;100])),length s);
   (length (repl a (unit x) two),length a);
   (length (repl s (text []) (text [])),length s);
   (length (repl a (cat iseq [one;unit x]) (cat iseq [two;three])),length a)]
let length_positive =
  L.append length_first (L.map (fun (a,b) -> b,a) length_first)
let length_source = fst (L.index length_first 0)
let length_target = snd (L.index length_first 0)
let length_negative =
  L.append
    [(length (repl s (text [97;98]) (text [99])),length s);
     (length (repl s (text []) (text [99])),length s);
     (length_source,length (Previous.text [97]));
     (length (repl s s Previous.t),length s)]
    (L.append (bad length_source length_target)
      [(match length_source with
        | App f xs -> App {f with range=bool_sort} xs | _ -> length_source),length_target;
       (length (mutate (repl s (text [97;98]) (text [99;100])) 0),length s);
       (length (mutate (repl s (text [97;98]) (text [99;100])) 1),length s);
       (length (mutate (repl s (text [97;98]) (text [99;100])) 2),length s);
       (length (mutate (repl s (text [97;98]) (text [99;100])) 3),length s);
       (length (repl (Var 0 sseq) (text [97]) (text [98])),length (Var 0 sseq));
       (length (repl a (unit (Var 0 S.int_sort)) two),length a);
       (length (repl a (cat iseq (S.repeat_expr one 513))
                           (cat iseq (S.repeat_expr two 513))),length a)])
let length_cases = L.append length_positive length_negative
let length_cases_checked () : Lemma (L.length length_cases==24) =
  assert_norm (L.length length_cases==24);
  assert_norm (L.for_all (fun (a,b) -> N.check_length a b) length_positive);
  assert_norm (L.for_all (fun (a,b) -> not (N.check_length a b)) length_negative)

fn run_length (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index>=45000 && I.v index<45024) {
    length_cases_checked ();
    let a,b = L.index length_cases (I.v index-45000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index=45024) {
    ArenaReplay.check (Rewrite length_source length_target) length_source (C.numeral 0)
  } else if (I.v index=45025) {
    ArenaReplay.check (Trans (Rewrite length_source length_target) (Refl s)) length_source s
  } else {
    let a,b = L.index length_negative 0;
    let p = Rewrite a b;
    ArenaReplay.check (Trans p (Sym p)) a a
  }
}

let boundary_pref (a b:expr) = Previous.pref a b
let boundary_suff (a b:expr) =
  let t = get_sort a in
  App (S.decl C.op_suffix (S.seq_name t "str.suffixof" "seq.suffixof")
    [t;t] bool_sort) [a;b]
let window_source = repl (cat iseq [one;two]) (cat iseq [two;a]) d
let window_target =
  Z3.Seq.ConditionalDispatch.choose (C.equal two (cat iseq [two;a]))
    (cat iseq [one;d]) (cat iseq [one;two])
let boundary_first =
  [(boundary_pref (repl s Previous.t s) Previous.t,boundary_pref s Previous.t);
   (boundary_suff (repl s Previous.t s) Previous.t,boundary_suff s Previous.t);
   (window_source,window_target);
   (boundary_pref (repl a b a) b,boundary_pref a b)]
let boundary_positive =
  L.append boundary_first (L.map (fun (a,b) -> b,a) boundary_first)
let boundary_source = fst (L.index boundary_first 0)
let boundary_target = snd (L.index boundary_first 0)
let boundary_negative =
  L.append
    [(boundary_source,boundary_pref s s);
     (boundary_suff (repl s Previous.t s) Previous.t,boundary_suff s s);
     (boundary_pref (repl s Previous.t (text [97])) Previous.t,boundary_target);
     (window_source,Z3.Seq.ConditionalDispatch.choose (C.equal two (cat iseq [two;a]))
       (cat iseq [two;d]) (cat iseq [one;two]));
     (repl (cat iseq [one;unit x]) (cat iseq [unit x;a]) d,window_target);
     (repl (cat iseq [two;two]) (cat iseq [two;a]) d,window_target);
     (repl (cat iseq [one;two]) (cat iseq [two;Var 0 iseq]) d,window_target);
     (window_source,cat iseq [one;d])]
    (bad boundary_source boundary_target)
let boundary_cases = L.append boundary_positive boundary_negative

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index>=46200 && I.v index<46220) {
    match L.nth boundary_cases (I.v index-46200) {
      Some pair -> { let a,b = pair; ArenaReplay.check (Rewrite a b) a b }
      None -> { 4294967295ul }
    }
  } else if (I.v index=46220) {
    ArenaReplay.check (Rewrite boundary_source boundary_target) boundary_source (C.truth false)
  } else if (I.v index=46221) {
    ArenaReplay.check (Trans (Rewrite boundary_source boundary_target) (Refl s)) boundary_source s
  } else if (I.v index=46222) {
    let p = Rewrite window_source (cat iseq [one;d]);
    ArenaReplay.check (Trans p (Sym p)) window_source window_source
  } else if (I.v index>=38000 && I.v index<38048) {
    cases_length ();
    let a,b = L.index cases (I.v index-38000);
    ArenaReplay.check (Rewrite a b) a b
  } else if (I.v index=38050) {
    let source,target = L.index first 0;
    ArenaReplay.check (Rewrite source target) source (text [97])
  } else if (I.v index=38051) {
    let source,target = L.index first 0;
    ArenaReplay.check (Trans (Rewrite source target) (Refl s)) source s
  } else if (I.v index=38052) {
    let p = Rewrite a b;
    ArenaReplay.check (Trans p (Sym p)) a a
  } else {
    Previous.run index
  }
}
