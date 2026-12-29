module Z3.Bv.PowerOfTwo

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module Linear = Z3.Bv.Linear
module M = FStar.Math.Lemmas
module V = Z3.Datatype.Value
module Slice = Z3.Bv.Slice

private let lemma_matches_width (a b:expr)
  : Lemma (requires matches a b)
          (ensures (match get_sort a with
                   | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096 /\ get_sort b == B.bv_sort w
                   | _ -> False))
  =
  match classify a with
  | Some p -> (match a with App _ _ -> () | _ -> ())
  | None -> ()

let lemma_width a b =
  if matches a b then lemma_matches_width a b else lemma_matches_width b a

private let lemma_exponent (number:expr -> GTot int) (truth:expr -> GTot bool)
                          (width:pos) (e:expr) (k:pos{k < width})
  : Lemma (requires BV.word_model number truth /\ D.scoped [] e /\ exponent width e == Some k)
          (ensures get_sort e == B.bv_sort width /\ number e == pow2 k)
  =
  match B.numeral e with
  | Some (w, n) -> BV.lemma_numeral_parts number truth e w n
  | None -> ()

private let lemma_product (number:expr -> GTot int) (f:func_decl) (a b:expr) (w:pos)
  : Lemma (requires Linear.model number /\ D.scoped [] (App f [a; b]) /\
                    B.operation f [a; b] == Some (w, B.op_mul))
          (ensures number (App f [a; b]) == (number a * number b) % pow2 w)
  =
  assert (Linear.classify f [a; b] == Some (w, Linear.Mul));
  Linear.lemma_application number f [a; b] w Linear.Mul;
  assert (Linear.numbers [] number == []);
  assert (Linear.numbers [b] number == [number b]);
  assert (Linear.numbers [a; b] number == [number a; number b]);
  assert (Linear.iproduct [] == 1);
  assert (Linear.iproduct [number b] == number b);
  assert (Linear.iproduct [number a; number b] == number a * number b)

private let lemma_classify (number:expr -> GTot int) (truth:expr -> GTot bool)
                          (e:expr) (p:reduction)
  : Lemma (requires model number truth /\ D.scoped [] e /\ classify e == Some p)
          (ensures p.width <= 4096 /\ D.scoped [] p.operand /\
                   get_sort e == B.bv_sort p.width /\ get_sort p.operand == B.bv_sort p.width /\
                   0 <= number p.operand /\ number p.operand < pow2 p.width /\
                   number e == value p (number p.operand))
  =
  match e with
  | App f [a; b] ->
    (match B.operation f [a; b] with
     | Some (w, op) ->
       assert (w <= 4096 /\ D.scoped [] a /\ D.scoped [] b);
       V.lemma_sort_eq (get_sort a) (B.bv_sort w);
       V.lemma_sort_eq (get_sort b) (B.bv_sort w);
       assert (get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w);
       assert (BV.range_model number);
       if op = B.op_udiv || op = B.op_urem then
         (match exponent w b with
          | Some k ->
            lemma_exponent number truth w b k;
            if op = B.op_udiv then
              assert (number (App f [a; b]) == number a / number b)
            else
              assert (number (App f [a; b]) == number a % number b)
          | None -> ())
       else if op = B.op_mul then (
         lemma_product number f a b w;
         match exponent w a with
         | Some k -> lemma_exponent number truth w a k
         | None ->
           (match exponent w b with
            | Some k -> lemma_exponent number truth w b k
            | None -> ()))
       else ()
     | None -> ())
  | _ -> ()

private let lemma_formula (number:expr -> GTot int) (truth:expr -> GTot bool) (p:reduction)
  : Lemma (requires BV.word_model number truth /\ p.width <= 4096 /\
                    D.scoped [] p.operand /\ get_sort p.operand == B.bv_sort p.width)
          (ensures D.scoped [] (formula p) /\ get_sort (formula p) == B.bv_sort p.width /\
                   number (formula p) == value p (number p.operand))
  =
  let w = p.width in
  let k = p.shift in
  let x = p.operand in
  let zero = B.literal k 0 in
  assert (BV.range_model number);
  assert (0 <= number x /\ number x < pow2 w);
  BV.lemma_literal number truth k 0;
  match p.kind with
  | Multiply ->
    let low = B.order_slice w (w - k - 1) 0 x in
    BV.lemma_slice_shape w (w - k - 1) 0 x;
    BV.lemma_low_slice number truth w (w - k) x;
    BV.lemma_concat_value number truth (w - k) k low zero;
    M.pow2_plus k (w - k);
    M.modulo_scale_lemma (number x) (pow2 k) (pow2 (w - k))
  | Divide ->
    let high = B.order_slice w (w - 1) k x in
    BV.lemma_slice_shape w (w - 1) k x;
    BV.lemma_extract_parts number truth high
      {B.source_width = w; B.high = w - 1; B.low = k; B.operand = x};
    BV.lemma_div_bound (w - k) k (number x);
    M.small_mod (number x / pow2 k) (pow2 (w - k));
    BV.lemma_concat_value number truth k (w - k) zero high
  | Remainder ->
    let low = B.order_slice w (k - 1) 0 x in
    let upper_zero = B.literal (w - k) 0 in
    BV.lemma_slice_shape w (k - 1) 0 x;
    BV.lemma_low_slice number truth w k x;
    BV.lemma_literal number truth (w - k) 0;
    BV.lemma_concat_value number truth (w - k) k upper_zero low

let lemma_rewrite number truth e result =
  match classify e with
  | Some p ->
    lemma_classify number truth e p;
    lemma_formula number truth p
  | None -> ()

private let lemma_matches (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number truth /\ Slice.model number /\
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
