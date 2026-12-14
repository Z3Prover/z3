module Z3.Bv.RemainderBound

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open Z3.Bv.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module G = Z3.Bv.Division
module L = Z3.Bv.Linear
module M = FStar.Math.Lemmas
module S = Z3.Bv.Signed
module U = FStar.UInt

private let trunc_rem (n:int) (d:pos) : int =
  if n < 0 then -((-n) % d) else n % d

#push-options "--fuel 0 --ifuel 0"
private let lemma_round (n:int) (d c:pos)
  : Lemma (requires c % d = 0)
          (ensures (n - trunc_rem n d <= c) == (n <= c + d - 1) /\
                   (if n < 0 then n <= n - trunc_rem n d /\ n - trunc_rem n d <= 0
                    else 0 <= n - trunc_rem n d /\ n - trunc_rem n d <= n)) =
  assert_norm (trunc_rem n d == (if n < 0 then -((-n) % d) else n % d));
  if n < 0 then (
    M.euclidean_division_definition (-n) d;
    M.nat_over_pos_is_nat (-n) d;
    M.modulo_range_lemma (-n) d;
    M.lemma_mult_le_right d 0 ((-n) / d))
  else (
    M.euclidean_division_definition n d;
    M.euclidean_division_definition c d;
    M.nat_over_pos_is_nat n d;
    M.modulo_range_lemma n d;
    if n / d <= c / d then M.lemma_mult_le_right d (n / d) (c / d)
    else M.lemma_mult_le_right d (c / d + 1) (n / d))

private let lemma_mod_difference (m:pos) (x y:int)
  : Lemma ((x - y % m) % m == (x - y) % m) =
  M.euclidean_division_definition y m;
  M.lemma_mod_plus (x - y % m) (-(y / m)) m

private let lemma_negative_product (m:pos) (r:int)
  : Lemma (((m - 1) * r) % m == (-r) % m) =
  assert ((m - 1) * r == -r + r * m);
  M.lemma_mod_plus (-r) r m
#pop-options

private let lemma_encoding (w:pos) (x:int)
  : Lemma (requires -pow2 (w - 1) <= x /\ x < pow2 (w - 1))
          (ensures S.signed w (x % pow2 w) == x) =
  M.pow2_double_mult (w - 1);
  if x < 0 then (
    M.small_mod (-x) (pow2 w);
    M.lemma_mod_sub_1 (-x) (pow2 w))
  else M.small_mod x (pow2 w)

private let lemma_value (w:pos) (x:U.uint_t w) (d c:pos)
  : Lemma (requires d < pow2 (w - 1) /\ c % d = 0 /\ c + d - 1 < pow2 (w - 1))
          (ensures
            (S.signed w ((x - S.division w B.op_srem x (U.to_uint_t w d)) % pow2 w) <= c) ==
            (S.signed w x <= c + d - 1)) =
  S.lemma_signed_bounds w x;
  let n = S.signed w x in
  lemma_round n d c;
  assert_norm (S.signed w x == (if x >= pow2 (w - 1) then x - pow2 w else x));
  assert_norm (S.magnitude w x == (if x >= pow2 (w - 1) then pow2 w - x else x));
  M.pow2_double_mult (w - 1);
  M.small_mod d (pow2 w);
  assert_norm (U.to_uint_t w d == d % pow2 w);
  assert (S.division w B.op_srem x (U.to_uint_t w d) == trunc_rem n d % pow2 w)
    by (FStar.Tactics.V2.smt_sync' 2 0);
  lemma_mod_difference (pow2 w) x (trunc_rem n d);
  if x >= pow2 (w - 1) then
    M.lemma_mod_plus (n - trunc_rem n d) 1 (pow2 w);
  lemma_encoding w (n - trunc_rem n d)

private let lemma_internal_value (number:expr -> GTot int) (e:expr) (c:B.unsigned_comparison)
  : Lemma (requires G.model number /\ D.scoped [] e /\ G.binary e == Some c /\ G.internal c.relation)
          (ensures number e == G.value c.width c.relation (number c.lhs) (number c.rhs)) =
  ()

private let lemma_comparison_value (number:expr -> GTot int) (truth:expr -> GTot bool)
                                   (e:expr) (c:B.unsigned_comparison)
  : Lemma (requires S.model number truth /\ D.scoped [] e /\ S.comparison e == Some c)
          (ensures truth e ==
                   S.relation c.relation (S.signed c.width (number c.lhs))
                                         (S.signed c.width (number c.rhs))) =
  ()

private let lemma_product_value (number:expr -> GTot int) (w:pos) (f:func_decl) (x y:expr)
  : Lemma (requires L.model number /\ D.scoped [] (App f [x; y]) /\
                    L.classify f [x; y] == Some (w, L.Mul) /\ number x == pow2 w - 1)
          (ensures number (App f [x; y]) == (-(number y)) % pow2 w) =
  L.lemma_application number f [x; y] w L.Mul;
  assert_norm (L.calculate L.Mul (L.numbers [x; y] number) == number x * number y);
  lemma_negative_product (pow2 w) (number y)

private let lemma_sum_value (number:expr -> GTot int) (w:pos) (f:func_decl) (x y:expr)
  : Lemma (requires L.model number /\ D.scoped [] (App f [x; y]) /\
                    L.classify f [x; y] == Some (w, L.Add))
          (ensures number (App f [x; y]) == (number x + number y) % pow2 w) =
  L.lemma_application number f [x; y] w L.Add;
  assert_norm (L.calculate L.Add (L.numbers [x; y] number) == number x + number y)

#push-options "--fuel 3"
private let lemma_word_bounds (number:expr -> GTot int) (truth:expr -> GTot bool) (w:pos) (e:expr)
  : Lemma (requires BV.word_model number truth /\ D.scoped [] e /\ get_sort e == B.bv_sort w)
          (ensures 0 <= number e /\ number e < pow2 w) =
  ()
#pop-options

#push-options "--fuel 5 --ifuel 1 --using_facts_from '* -Z3.Bv.Division.model -Z3.Bv.Signed.model -Z3.Bv.Conversion.model -Z3.Bv.Soundness.word_model -Z3.Bv.Soundness.boolean_model -Z3.Bv.Linear.model'"
private let lemma_parts (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires G.context number truth /\ L.model number /\
                    D.scoped [] a /\ D.scoped [] b /\ Some? (parts a b))
          (ensures get_sort a == bool_sort /\ get_sort b == bool_sort /\ truth a == truth b) =
  let p = Some?.v (parts a b) in
  let c:B.unsigned_comparison = Some?.v (S.comparison a) in
  let target:B.unsigned_comparison = Some?.v (S.comparison b) in
  let w = p.word_width in
  assert (get_sort a == bool_sort /\ get_sort b == bool_sort);
  match c.lhs with
  | App add [x; product] ->
    (match product with
    | App mul [minus; r] ->
    let rem:B.unsigned_comparison = Some?.v (G.binary r) in
    assert (w == c.width /\ w == target.width /\ rem.width == w /\
            rem.relation == B.op_srem_i /\ rem.lhs == x /\ target.lhs == x);
    assert (D.scoped [] x /\ D.scoped [] rem.rhs /\ D.scoped [] r /\
            D.scoped [] product /\ D.scoped [] c.lhs /\
            D.scoped [] c.rhs /\ D.scoped [] target.rhs /\ D.scoped [] minus);
    BV.lemma_numeral_parts number truth minus w (pow2 w - 1);
    BV.lemma_numeral_parts number truth rem.rhs w p.divisor;
    BV.lemma_numeral_parts number truth c.rhs w p.cutoff;
    BV.lemma_numeral_parts number truth target.rhs w (p.divisor + p.cutoff - 1);
    assert (get_sort x == B.bv_sort w /\ get_sort r == B.bv_sort w);
    lemma_word_bounds number truth w x;
    lemma_word_bounds number truth w r;
    lemma_internal_value number r rem;
    M.small_mod (number x) (pow2 w);
    assert_norm (U.to_uint_t w (number x) == number x % pow2 w);
    assert (number r == S.division w B.op_srem (U.to_uint_t w (number x))
                                                   (U.to_uint_t w p.divisor));
    lemma_product_value number w mul minus r;
    lemma_sum_value number w add x product;
    M.lemma_mod_twice (-(number r)) (pow2 w);
    BV.lemma_add_residues (pow2 w) (number x) (number product) (number x) (-(number r));
    assert (number c.lhs == (number x - number r) % pow2 w)
      by (FStar.Tactics.V2.smt_sync' 0 0);
    lemma_comparison_value number truth a c;
    lemma_comparison_value number truth b target;
    lemma_value w (number x) p.divisor p.cutoff;
    assert (S.signed w p.cutoff == p.cutoff /\
            S.signed w (p.divisor + p.cutoff - 1) == p.divisor + p.cutoff - 1)
      by (FStar.Tactics.V2.smt_sync' 1 0);
    assert (truth a == truth b) by (FStar.Tactics.V2.smt_sync' 1 0)
    | _ -> ())
  | _ -> ()
#pop-options

let lemma_check number truth a b =
  if Some? (parts a b) then lemma_parts number truth a b
  else lemma_parts number truth b a
