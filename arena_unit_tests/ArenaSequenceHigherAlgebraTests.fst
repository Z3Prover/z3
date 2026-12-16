module ArenaSequenceHigherAlgebraTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module N = Z3.Seq.HigherOrderAlgebra
module H = Z3.Seq.HigherOrderDispatch
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module FS = Z3.Seq.FoldSummaryDispatch
module P = Z3.Seq.PredicateDispatch
module T = Z3.Seq.TraversalDispatch
module F = Z3.Seq.FoldDispatch
module B = Z3.Seq.BoundaryDispatch
module Ite = Z3.Seq.ConditionalDispatch
module R = Z3.Regex.SequenceDispatch
module M = Z3.Regex.MembershipDispatch
module Element = Z3.Seq.ElementDispatch
module Rep = ArenaSequenceReplacementTests
module Replacement = Z3.Seq.ReplacementDispatch
module Eq = ArenaSequenceEqualityTests

let atom (name:string) (s:sort) =
  App { decl_name=name; domain=[]; range=s; interp=None; int_params=[] } []
let a = atom "a" H.sequence_sort
let b = atom "b" H.sequence_sort
let f = atom "f" H.unary_sort
let g = atom "g" H.unary_sort
let fi = atom "fi" H.binary_sort
let gi = atom "gi" H.binary_sort
let ff = atom "ff" H.binary_sort
let ffi = atom "ffi" N.ternary_sort
let x = atom "x" S.int_sort
let y = atom "y" S.int_sort
let zero = C.numeral 0
let minus = C.numeral (-3)
let empty = S.empty_expr H.sequence_sort
let join = S.concat_expr H.sequence_sort
let first =
  [(H.mapping N.identity a,a);
   (H.mapping g (H.mapping f a),H.mapping (N.compose g f) a);
   (H.indexed N.indexed_identity x a,a);
   (H.indexed fi zero (join [a;b]),
      join [H.indexed fi zero a;H.indexed fi (C.sum [zero;C.length a]) b]);
   (H.indexed fi x a,H.indexed (N.shift fi x) zero a)]
let second =
  [(H.indexed gi zero (H.indexed fi zero a),H.indexed (N.indexed_compose gi fi) zero a);
   (H.folding N.accumulator x a,x);
   (H.folding ff x (join [a;b]),H.folding ff (H.folding ff x a) b);
   (N.folding_indexed ffi x y (join [a;b]),
      N.folding_indexed ffi (C.sum [x;C.length a]) (N.folding_indexed ffi x y a) b);
   (H.folding ff x (H.mapping f a),H.folding (N.fold_map ff f) x a)]
let edges =
  [(H.mapping N.identity empty,empty);
   (H.mapping N.identity (H.unit x),H.unit x);
   (H.indexed N.indexed_identity minus a,a);
   (H.indexed fi minus (join [empty;b]),
      join [H.indexed fi minus empty;H.indexed fi (C.sum [minus;C.length empty]) b]);
   (H.indexed fi minus a,H.indexed (N.shift fi minus) zero a);
   (H.indexed gi zero (H.indexed fi zero empty),H.indexed (N.indexed_compose gi fi) zero empty);
   (H.folding N.accumulator minus empty,minus);
   (H.folding ff x (join [empty;b]),H.folding ff (H.folding ff x empty) b);
   (N.folding_indexed ffi minus y (join [empty;b]),
      N.folding_indexed ffi (C.sum [minus;C.length empty]) (N.folding_indexed ffi minus y empty) b);
   (H.folding ff x (H.mapping f empty),H.folding (N.fold_map ff f) x empty)]
let originals = L.append first (L.append second edges)
let positive = L.append originals (L.map (fun (e,out) -> out,e) originals)
let wrong (p:expr & expr) =
  let e,out=p in e,(if get_sort out=H.sequence_sort then b else C.numeral 99)
let bad (e out:expr) =
  match e with
  | App d es ->
    [(App {d with decl_name="forged"} es,out);
     (App {d with interp=None} es,out);
     (App {d with int_params=[99]} es,out);
     (App {d with domain=[]} es,out)]
  | _ -> []
let negative =
  L.append (L.map wrong (L.append first second))
    (L.append (bad (H.mapping N.identity a) a)
      (L.append (bad (H.indexed N.indexed_identity x a) a)
        (L.append (bad (H.folding N.accumulator x a) x)
          (L.append (bad (N.folding_indexed ffi x y (join [a;b]))
            (N.folding_indexed ffi (C.sum [x;C.length a]) (N.folding_indexed ffi x y a) b))
            [(H.mapping (N.lambda1 (Var 1 S.int_sort)) a,a);
             (H.mapping g (H.mapping (Var 0 H.unary_sort) a),
                H.mapping (N.compose g (Var 0 H.unary_sort)) a);
             (H.indexed fi zero (join [a;b]),join [H.indexed fi zero a;H.indexed fi zero b]);
             (H.indexed gi (C.numeral 1) (H.indexed fi zero a),
                H.indexed (N.indexed_compose gi fi) zero a);
             (H.folding (N.lambda2 N.element) x a,x);
             (N.folding_indexed ffi x y (join [a;b]),
                N.folding_indexed ffi x (N.folding_indexed ffi x y a) b)]))))
let cases = L.append positive negative
let cases_length () : Lemma (L.length cases==72) = assert_norm (L.length cases==72)
let first_positive () : Lemma True = assert_norm (L.for_all (fun (e,out) -> N.check e out) first)
let second_positive () : Lemma True = assert_norm (L.for_all (fun (e,out) -> N.check e out) second)
let edge_positive () : Lemma True = assert_norm (L.for_all (fun (e,out) -> N.check e out) edges)
let negative_controls () : Lemma True =
  assert_norm (L.for_all (fun (e,out) -> not (N.check e out)) negative)

let p = atom "p" bool_sort
let q = atom "q" bool_sort
let summary_append_fold (t init s:expr) =
  FS.folding H.sequence_sort (FS.binary_lambda H.sequence_sort (FS.append_body t)) init s
let plus_one = C.sum [C.numeral 1; FS.element]
let boolean_fold (flipped:bool) (init s:expr) =
  FS.folding bool_sort (FS.binary_lambda bool_sort (FS.and_body p flipped)) init s
let boolean_result (init s:expr) =
  FS.choose (C.equal s empty) init (FS.conjunction init p)
let summary_positive =
  [(summary_append_fold FS.element b a, join [b; a]);
   (summary_append_fold plus_one b a, join [b; H.mapping (N.lambda1 plus_one) a]);
   (FS.folding S.int_sort (FS.binary_lambda S.int_sort (FS.add_body (C.numeral 3) true)) x a,
    C.sum [x; S.multiply_expr (C.length a) (C.numeral 3)]);
   (FS.indexed (FS.ternary_lambda (FS.indexed_body false)) x y a, FS.indexed_result x y a);
   (boolean_fold false (C.truth false) a, C.truth false);
   (boolean_fold false q a, boolean_result q a);
   (FS.indexed (FS.ternary_lambda (FS.indexed_body true)) minus y a, FS.indexed_result minus y a);
   (boolean_fold true q a, boolean_result q a)]
let summary_negative =
  L.append (bad (summary_append_fold FS.element b a) (join [b; a]))
   [(summary_append_fold FS.element b a, join [a; b]);
    (summary_append_fold plus_one b a, join [b; a]);
    (summary_append_fold (Var 1 S.int_sort) b a, join [b; a]);
    (FS.folding S.int_sort (FS.binary_lambda S.int_sort (C.sum [C.numeral 3; FS.element])) x a,
      C.sum [x; S.multiply_expr (C.length a) (C.numeral 3)]);
    (FS.indexed (FS.ternary_lambda (FS.add_body FS.element false)) x y a, FS.indexed_result x y a);
    (FS.indexed (FS.ternary_lambda (FS.indexed_body false)) x y a, FS.indexed_result y x a);
    (boolean_fold false q a, q);
    (boolean_fold false q a,
      FS.choose (C.equal a empty) q (FS.conjunction q (C.truth true)))]
let summary_cases = L.append summary_positive summary_negative
let summary_cases_length () : Lemma (L.length summary_cases == 20) =
  assert_norm (L.length summary_cases == 20)
let summary_controls () : Lemma True =
  assert_norm (L.for_all (fun (e,out) -> FS.check e out) summary_positive);
  assert_norm (L.for_all (fun (e,out) -> not (FS.check e out)) summary_negative)

let boundary_replace (s:sort) (a b c:expr) =
  App (S.decl S.op_seq_replace (S.seq_name s "str.replace" "seq.replace") [s; s; s] s) [a; b; c]
let boundary_positive =
  let strings = SortApp SeqSymbol [SortApp CharSymbol []] in
  let s = atom "S" strings in let t = atom "T" strings in
  [(P.prefix (boundary_replace strings s t s) t, P.prefix s t);
   (P.suffix (boundary_replace strings s t s) t, P.suffix s t);
   (P.prefix (boundary_replace H.sequence_sort a b a) b, P.prefix a b);
   (P.suffix (boundary_replace H.sequence_sort a b a) b, P.suffix a b)]
let boundary_negative =
  let other = atom "other" H.sequence_sort in
  [(P.prefix (boundary_replace H.sequence_sort a b empty) b, P.prefix a b);
   (P.suffix (boundary_replace H.sequence_sort a b a) other, P.suffix a other);
   (P.prefix (boundary_replace H.sequence_sort a b a) b, P.suffix a b)]
let boundary_cases = L.append boundary_positive boundary_negative
let boundary_cases_length () : Lemma (L.length boundary_cases == 7) =
  assert_norm (L.length boundary_cases == 7)
let boundary_controls () : Lemma True =
  assert_norm (L.for_all (fun (e,out) -> C.check e out) boundary_positive);
  assert_norm (L.for_all (fun (e,out) -> not (C.check e out)) boundary_negative)
let extract_pair (k i n:expr) =
  T.extract (H.indexed fi k a) i n,
  H.indexed fi (C.sum [k;i]) (T.extract a i n)
let extract_source, extract_target = extract_pair zero x y
let extract_examples =
  [extract_pair zero x y;
   extract_pair minus x y;
   extract_pair y (C.numeral (-1)) (C.numeral 3);
   extract_pair y (C.numeral 2) zero;
   extract_pair y (C.numeral 2) (C.numeral (-1));
   extract_pair y (C.numeral 10000000000) (C.numeral 3)]
let extract_positive =
  L.append extract_examples (L.map (fun (e,out) -> out,e) extract_examples)
let rec large_sequence (n:nat) : expr =
  if n=0 then a else join [empty;large_sequence (n-1)]
let extract_negative =
  L.append
    [(extract_source,H.indexed fi (C.sum [zero;y]) (T.extract a x y));
     (T.extract (H.indexed fi y a) x y,H.indexed fi x (T.extract a x y));
     (extract_source,H.indexed fi (C.sum [zero;x]) (T.extract a y x));
     (extract_source,H.indexed gi (C.sum [zero;x]) (T.extract a x y));
     (extract_source,H.indexed fi (C.sum [zero;x]) (T.extract b x y));
     extract_pair zero (Var 0 S.int_sort) y;
     (T.extract (H.indexed fi zero (large_sequence 260)) x y,
      H.indexed fi (C.sum [zero;x]) (T.extract (large_sequence 260) x y))]
    (L.append (bad extract_source extract_target)
      (L.map (fun (e,_) -> T.extract e x y,extract_target)
        (bad (H.indexed fi zero a) extract_target)))
let extract_cases = L.append extract_positive extract_negative
let extract_cases_length () : Lemma (L.length extract_cases==27) =
  assert_norm (L.length extract_cases==27)

let append_fold (g seed xs:expr) = F.folding H.sequence_sort (F.lambda H.sequence_sort (F.append_body g)) seed xs
let meet_fold (seed xs:expr) = F.folding bool_sort (F.lambda bool_sort (F.and_body p)) seed xs
let meet_result (seed xs:expr) =
  Ite.choose (C.equal xs empty) seed (B.junction true [seed;p])
let increment = C.sum [N.element;C.numeral 1]
let reversed_increment = C.sum [C.numeral 1;N.element]
let fold_examples =
  [(append_fold N.element b a,join [b;a]);
   (append_fold increment b a,join [b;H.mapping (N.lambda1 increment) a]);
   (append_fold reversed_increment b a,join [b;H.mapping (N.lambda1 reversed_increment) a]);
   (append_fold N.element empty a,join [empty;a]);
   (H.folding (N.lambda2 (F.add_body (C.numeral 3))) x a,
     C.sum [x;S.multiply_expr (C.length a) (C.numeral 3)]);
   (H.folding (N.lambda2 (C.sum [C.numeral 3;N.first])) x a,
     C.sum [x;S.multiply_expr (C.length a) (C.numeral 3)]);
   (H.folding (N.lambda2 (F.add_body y)) x a,C.sum [x;S.multiply_expr (C.length a) y]);
   (meet_fold (C.truth false) a,C.truth false);
   (meet_fold q a,meet_result q a);
   (meet_fold (C.truth true) a,meet_result (C.truth true) a)]
let needle = Rep.text [97]
let prefix_source = Eq.pref Rep.s (Rep.repl Rep.s needle Rep.s)
let prefix_target = B.junction false [Replacement.logical_not (Rep.contains Rep.s needle);Eq.pref needle Rep.s]
let contains_source = Rep.contains Rep.s (Rep.text [97;98])
let contains_target = M.connective false [M.member Rep.s (R.surrounded (Rep.text [97;98]))]
let at_source = M.to_re (Rep.at Rep.s x)
let at_target = R.at_result Rep.s x
let hoist_source = S.at_expr H.sequence_sort (Ite.choose p a b) x
let hoist_target = Ite.choose p (S.at_expr H.sequence_sort a x) (S.at_expr H.sequence_sort b x)
let bridge_examples =
  [(contains_source,contains_target);
   (Rep.contains Rep.s (Rep.text []),M.connective false [M.member Rep.s (R.surrounded (Rep.text []))]);
   (at_source,at_target);
   (M.to_re (Rep.at Rep.s minus),R.at_result Rep.s minus);
   (hoist_source,hoist_target);
   (prefix_source,prefix_target)]
let gain_originals = L.append fold_examples bridge_examples
let gain_positive = L.append gain_originals (L.map (fun (e,out) -> out,e) gain_originals)
let gain_negative =
  L.append
    [(append_fold increment b a,join [b;H.mapping N.identity a]);
     (F.folding H.sequence_sort
        (F.lambda H.sequence_sort (join [H.unit N.element;Var 1 H.sequence_sort])) b a,join [b;a]);
     (append_fold (Var 1 S.int_sort) b a,join [b;a]);
     (append_fold (Var 2 S.int_sort) b a,join [b;a]);
     (H.folding (N.lambda2 (C.sum [N.first;N.first])) x a,
        C.sum [x;S.multiply_expr (C.length a) (C.numeral 3)]);
     (F.folding bool_sort
        (F.lambda bool_sort (B.junction false [Var 1 bool_sort;p])) q a,meet_result q a);
     (contains_source,M.connective false [M.member Rep.s (R.surrounded (Rep.text [98;97]))]);
     (at_source,M.to_re (R.unit (Element.nth Element.Interpreted Rep.s x)));
     (hoist_source,Ite.choose p (S.at_expr H.sequence_sort b x) (S.at_expr H.sequence_sort a x));
     (prefix_source,Replacement.logical_not (Rep.contains Rep.s needle));
     (Eq.pref Rep.s (Rep.repl Rep.s (Rep.text [97;98]) Rep.s),
        B.junction false [Replacement.logical_not (Rep.contains Rep.s (Rep.text [97;98]));
          Eq.pref (Rep.text [97;98]) Rep.s]);
     (append_fold N.element b (Var 0 H.sequence_sort),join [b;Var 0 H.sequence_sort]);
     (append_fold N.element b (large_sequence 260),join [b;large_sequence 260])]
    (L.append (bad (append_fold N.element b a) (join [b;a]))
      (L.append (bad contains_source contains_target)
        (L.append (bad at_source at_target) (bad prefix_source prefix_target))))
let gain_cases = L.append gain_positive gain_negative
let gain_cases_length () : Lemma (L.length gain_cases==61) =
  assert_norm (L.length gain_cases==61)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index>=47000 && I.v index<47020) {
    summary_cases_length ();
    let e,out=L.index summary_cases (I.v index-47000);
    ArenaReplay.check (Rewrite e out) e out
  } else if (I.v index>=47020 && I.v index<47027) {
    boundary_cases_length ();
    let e,out=L.index boundary_cases (I.v index-47020);
    ArenaReplay.check (Rewrite e out) e out
  } else if (I.v index>=43200 && I.v index<43261) {
    gain_cases_length ();
    let e,out=L.index gain_cases (I.v index-43200);
    ArenaReplay.check (Rewrite e out) e out
  } else if (I.v index=43280) {
    ArenaReplay.check (Rewrite at_source at_target) at_source (M.to_re (Rep.text [97]))
  } else if (I.v index=43281) {
    ArenaReplay.check (Trans (Rewrite at_source at_target) (Refl (M.to_re (Rep.text [97]))))
      at_source (M.to_re (Rep.text [97]))
  } else if (I.v index=43282) {
    let e=append_fold increment b a;
    let pr=Rewrite e b;
    ArenaReplay.check (Trans pr (Sym pr)) e e
  } else if (I.v index>=43100 && I.v index<43127) {
    extract_cases_length ();
    let e,out=L.index extract_cases (I.v index-43100);
    ArenaReplay.check (Rewrite e out) e out
  } else if (I.v index=43130) {
    ArenaReplay.check (Rewrite extract_source extract_target) extract_source b
  } else if (I.v index=43131) {
    ArenaReplay.check (Trans (Rewrite extract_source extract_target) (Refl b))
      extract_source b
  } else if (I.v index=43132) {
    let p=Rewrite extract_source b;
    ArenaReplay.check (Trans p (Sym p)) extract_source extract_source
  } else if (I.v index>=43000 && I.v index<43072) {
    cases_length ();
    let e,out=L.index cases (I.v index-43000);
    ArenaReplay.check (Rewrite e out) e out
  } else if (I.v index=43080) {
    let e,out=L.index first 0;
    ArenaReplay.check (Rewrite e out) e b
  } else if (I.v index=43081) {
    let e,out=L.index first 0;
    ArenaReplay.check (Trans (Rewrite e out) (Refl b)) e b
  } else if (I.v index=43082) {
    let e=H.mapping f a;
    let p=Rewrite e a;
    ArenaReplay.check (Trans p (Sym p)) e e
  } else {
    ArenaSequenceReplaceAllTests.run index
  }
}
