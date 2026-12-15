module Z3.Bv.LegacyDiv0Tests

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module W = Z3.Bv.LegacyDiv0
module B = Z3.Bv.Syntax
module R = Z3.Proof.Clause
module L = FStar.List.Tot

let x = App { decl_name = "legacy-x"; domain = []; range = W.sort8;
              interp = None; int_params = [] } []
let regular = W.application 109 x x
let expanded = W.choice (R.mk_eq_expr x (W.literal 0))
  (W.zero_application 109 x) (W.application 159 x x)
let decrement = W.application 104 (W.literal 255) x
let remainder = W.application 110 decrement x
let remainder_result = W.choice (R.mk_eq_expr x (W.literal 0))
  (W.zero_application 110 (W.literal 255)) decrement
let smod = App { decl_name = "bvsmod"; domain = [W.sort8; W.sort8];
                 range = W.sort8; interp = Some 137; int_params = [8] }
  [W.literal 0; x]

let cases : list (expr & expr) = [
  (W.application 109 x (W.literal 0), W.zero_application 109 x);
  (regular, expanded);
  (W.application 160 (W.literal 0) x, W.literal 0);
  (remainder, remainder_result);
  (expanded, regular);
  (remainder_result, remainder);
  (W.application 110 x (W.literal 0), W.zero_application 110 x);
  (W.application 109 x (W.literal 0), W.literal 255);
  (W.application 110 x (W.literal 0), x);
  (regular, W.choice (R.mk_eq_expr x (W.literal 0))
    (W.zero_application 110 x) (W.application 159 x x));
  (regular, W.choice (R.mk_eq_expr x (W.literal 0))
    (W.application 159 x x) (W.zero_application 109 x));
  (remainder, W.choice (R.mk_eq_expr x (W.literal 0))
    (W.zero_application 110 (W.literal 0)) decrement);
  (smod, W.application 110 (W.literal 0) x);
  (App { (W.zero_decl 109) with interp = None } [x], W.zero_application 109 x);
  (W.application 159 x (W.literal 0), W.zero_application 109 x);
  (App { (W.binary_decl 109) with int_params = [16] } [x; W.literal 0],
    W.zero_application 109 x)
]

let cases_length () : Lemma (L.length cases == 16) = assert_norm (L.length cases == 16)
let expected (i:int) = i < 7
let cases_checked () : Lemma
  (L.mapi (fun i (a, b) -> W.check a b) cases ==
   L.mapi (fun i _ -> expected i) cases) =
  assert_norm (L.mapi (fun i (a, b) -> W.check a b) cases ==
    L.mapi (fun i _ -> expected i) cases)

let independent (op:int) (_:int) : GTot W.word = if op = 110 then 1 else 0
let nonvacuous () : Lemma
  (W.model (W.number independent) (W.truth independent) independent /\
   W.number independent (W.zero_application 109 (W.literal 0)) == 0 /\
   W.number independent (W.zero_application 110 (W.literal 0)) == 1) =
  W.lemma_model independent;
  assert_norm (B.numeral (W.literal 0) == Some (8, 0));
  assert (W.number independent (W.literal 0) == 0);
  assert_norm (W.unary (W.zero_application 109 (W.literal 0)) == Some (109, W.literal 0));
  assert_norm (W.unary (W.zero_application 110 (W.literal 0)) == Some (110, W.literal 0))
