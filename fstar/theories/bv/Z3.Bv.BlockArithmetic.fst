module Z3.Bv.BlockArithmetic

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open Z3.Bv.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module M = FStar.Math.Lemmas
module Slice = Z3.Bv.Slice
module V = Z3.Datatype.Value

private let lemma_matches_width (a b:expr)
  : Lemma (requires matches a b)
          (ensures (match get_sort a with
                   | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096 /\ get_sort b == B.bv_sort w
                   | _ -> False))
  =
  match classify a with
  | Some p ->
    (match a with
     | App f [x; y] ->
       (match B.operation f [x; y] with
        | Some (w, _) ->
          V.lemma_sort_eq (get_sort x) (B.bv_sort w);
          V.lemma_sort_eq (get_sort y) (B.bv_sort w);
          assert (get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w);
          assert (get_sort (formula p) == B.bv_sort w)
        | None -> ())
     | _ -> ())
  | None -> ()

let lemma_width a b =
  if matches a b then lemma_matches_width a b else lemma_matches_width b a

private let lemma_blocks (number:expr -> GTot int) (truth:expr -> GTot bool)
                        (a b:expr) (p:B.concatenation)
  : Lemma (requires BV.word_model number truth /\ D.scoped [] a /\ D.scoped [] b /\
                    blocks a b == Some p)
          (ensures D.scoped [] (formula p) /\ get_sort a == get_sort (formula p) /\
                   get_sort b == get_sort (formula p) /\
                   number a + number b == number (formula p))
  =
  match B.concat_parts a, B.concat_parts b with
  | Some x, Some y ->
    BV.lemma_concat_parts number truth a x;
    BV.lemma_concat_parts number truth b y;
    BV.lemma_numeral_parts number truth x.right x.right_width 0;
    BV.lemma_numeral_parts number truth y.left y.left_width 0;
    BV.lemma_concat_value number truth x.left_width x.right_width x.left y.right
  | _, _ -> ()

let lemma_rewrite number truth e result =
  match e with
  | App f [a; b] ->
    (match B.operation f [a; b] with
     | Some (w, _) ->
       BV.lemma_add_application number f [a; b] w;
       (match blocks a b with
        | Some p -> lemma_blocks number truth a b p
        | None ->
          (match blocks b a with
           | Some p -> lemma_blocks number truth b a p
           | None -> ()));
       assert (BV.value_sum number [] == 0);
       assert (BV.value_sum number [b] == number b);
       assert (BV.value_sum number [a; b] == number a + number b);
       assert (get_sort result == B.bv_sort w /\ D.scoped [] result);
       assert (BV.range_model number);
       assert (0 <= number result /\ number result < pow2 w);
       M.small_mod (number result) (pow2 w)
     | None -> ())
  | _ -> ()

private let lemma_matches (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires BV.word_model number truth /\ Slice.model number /\
                    BV.choice_model number truth /\ Slice.guard_model number truth /\
                    D.scoped [] a /\ matches a b)
          (ensures get_sort a == get_sort b /\ number a == number b)
  =
  match rewrite a with
  | Some result ->
    lemma_rewrite number truth a result;
    if result <> b then Slice.lemma_check number truth result b
  | None -> ()

let lemma_check number truth a b =
  if matches a b then lemma_matches number truth a b
  else lemma_matches number truth b a
