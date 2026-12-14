module Z3.Bv.OffsetOrder

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Bv.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module P = Z3.Bv.Linear
module R = Z3.Proof.Clause
module M = FStar.Math.Lemmas
module O = Z3.Bv.ModularOrder

#push-options "--fuel 0 --ifuel 0"
private let lemma_singleton_sum (number:expr -> GTot int) (x:expr)
  : Lemma (P.isum (P.numbers [x] number) == number x) =
  assert_norm (P.numbers [x] number == [number x]);
  assert_norm (P.isum [number x] == number x + P.isum []);
  assert_norm (P.isum [] == 0)

private let lemma_offset_modulo (modulus:pos) (amount sum value:int)
  : Lemma (requires value == (amount + sum) % modulus)
          (ensures value == (sum % modulus + amount) % modulus) =
  M.lemma_mod_add_distr amount sum modulus
#pop-options

private let lemma_offset (number:expr -> GTot int) (truth:expr -> GTot bool)
                         (e:expr) (p:offset)
  : Lemma (requires model number truth /\ D.scoped [] e /\ offset_sum e == Some p)
          (ensures p.bits <= 4096 /\ p.amount < pow2 p.bits /\
                   number e == (p.amount + P.isum (P.numbers p.tail number)) % pow2 p.bits)
  =
  match e with
  | App f (head :: tail) ->
    (match P.classify f (head :: tail), B.numeral head with
     | Some (w, P.Add), Some (q, n) ->
       P.lemma_application number f (head :: tail) w P.Add;
       BV.lemma_numeral_parts number truth head q n;
       assert (P.numbers (head :: tail) number == number head :: P.numbers tail number);
       assert (P.isum (number head :: P.numbers tail number) ==
               number head + P.isum (P.numbers tail number))
     | _, _ -> ())
  | _ -> ()

private let lemma_tail (number:expr -> GTot int) (truth:expr -> GTot bool)
                       (w:pos) (tail:list expr) (e:expr)
  : Lemma (requires model number truth /\ w <= 4096 /\ D.scoped [] e /\
                    get_sort e == B.bv_sort w /\ is_tail w tail e)
          (ensures number e == P.isum (P.numbers tail number) % pow2 w)
  =
  match tail with
  | [x] ->
    assert (BV.range_model number);
    assert (0 <= number x /\ number x < pow2 w);
    lemma_singleton_sum number x;
    M.small_mod (number x) (pow2 w)
  | _ ->
    (match e with
     | App f args -> P.lemma_application number f args w P.Add
     | _ -> ())

private let lemma_pair (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires BV.boolean_model truth /\
                    D.scoped [] (App (R.and_decl [a; b]) [a; b]))
          (ensures D.scoped [] a /\ D.scoped [] b /\
                   truth (App (R.and_decl [a; b]) [a; b]) == (truth a && truth b))
  =
  assert (D.scoped [] a /\ D.scoped [] b);
  assert (get_sort a == bool_sort /\ get_sort b == bool_sort);
  BV.lemma_boolean_junction truth [a; b];
  assert (BV.truth_all truth [] == true);
  assert (BV.truth_all truth [b] == truth b);
  assert (BV.truth_all truth [a; b] == (truth a && truth b))

private let lemma_bound (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number truth /\ D.scoped [] a /\ D.scoped [] b /\ bound a b)
          (ensures get_sort a == bool_sort /\ get_sort b == bool_sort /\ truth a == truth b)
  =
  match B.unsigned_parts a, B.unsigned_parts b with
  | Some c, Some d ->
    BV.lemma_unsigned_parts number truth a c;
    BV.lemma_unsigned_parts number truth b d;
    (match B.numeral c.lhs, offset_sum c.rhs with
     | Some (w, n), Some p ->
       lemma_offset number truth c.rhs p;
       BV.lemma_numeral_parts number truth c.lhs w n;
       BV.lemma_numeral_parts number truth d.rhs w (pow2 w - 1 - n);
       (match p.tail with
        | [x] ->
          lemma_singleton_sum number x;
          O.lemma_add (pow2 w) n (number x)
        | _ -> ())
     | _, _ -> ())
  | _, _ -> ()

private let lemma_difference (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number truth /\ D.scoped [] a /\ D.scoped [] b /\ difference a b)
          (ensures get_sort a == bool_sort /\ get_sort b == bool_sort /\ truth a == truth b)
  =
  match B.unsigned_parts a, B.unsigned_parts b with
  | Some c, Some d ->
    BV.lemma_unsigned_parts number truth a c;
    BV.lemma_unsigned_parts number truth b d;
    (match offset_sum c.lhs, offset_sum c.rhs with
     | Some p, Some q ->
       lemma_offset number truth c.lhs p;
       lemma_offset number truth c.rhs q;
       BV.lemma_numeral_parts number truth d.lhs c.width (q.amount - p.amount);
       assert (p.bits == c.width /\ q.bits == c.width /\ p.tail == q.tail);
       assert (p.amount <= q.amount /\ d.rhs == c.rhs);
       assert (c.relation == B.op_ule /\ d.relation == B.op_ule);
       assert (truth a == (number c.lhs <= number c.rhs));
       assert (truth b == (q.amount - p.amount <= number c.rhs));
       let sum = P.isum (P.numbers p.tail number) in
       O.lemma_difference (pow2 c.width) sum p.amount q.amount;
       assert (number c.lhs == (sum + p.amount) % pow2 c.width)
         by (FStar.Tactics.V2.smt_sync' 0 0);
       assert (number c.rhs == (sum + q.amount) % pow2 c.width)
         by (FStar.Tactics.V2.smt_sync' 0 0);
       assert (truth a == truth b) by (FStar.Tactics.V2.smt_sync' 0 0)
     | _, _ -> ())
  | _, _ -> ()

private let lemma_interval (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number truth /\ D.scoped [] a /\ D.scoped [] b /\ interval a b)
          (ensures get_sort a == bool_sort /\ get_sort b == bool_sort /\ truth a == truth b)
  =
  match B.unsigned_parts a, b with
  | Some c, App f [lower; upper] ->
    BV.lemma_unsigned_parts number truth a c;
    lemma_pair truth lower upper;
    (match offset_sum c.lhs, offset_sum c.rhs,
           B.unsigned_parts lower, B.unsigned_parts upper with
     | Some p, Some q, Some lo, Some hi ->
       lemma_offset number truth c.lhs p;
       lemma_offset number truth c.rhs q;
       BV.lemma_unsigned_parts number truth lower lo;
       BV.lemma_unsigned_parts number truth upper hi;
       BV.lemma_numeral_parts number truth lo.lhs c.width (pow2 c.width - p.amount);
       BV.lemma_numeral_parts number truth hi.rhs c.width (pow2 c.width - q.amount - 1);
       lemma_tail number truth c.width p.tail lo.rhs;
       let sum = P.isum (P.numbers p.tail number) in
       let modulus = pow2 c.width in
       assert (p.amount > q.amount /\ p.bits == c.width /\ q.bits == c.width /\ p.tail == q.tail);
       assert (P.isum (P.numbers q.tail number) == sum)
         by (FStar.Tactics.V2.smt_sync' 0 0);
       assert (c.relation == B.op_ule /\ lo.relation == B.op_ule /\ hi.relation == B.op_ule);
       assert (truth a == (number c.lhs <= number c.rhs));
       assert (truth lower == (modulus - p.amount <= number lo.rhs));
       assert (truth upper == (number lo.rhs <= modulus - q.amount - 1));
       assert (truth b == (truth lower && truth upper));
       M.lemma_mod_lt sum modulus;
       lemma_offset_modulo modulus p.amount sum (number c.lhs);
       lemma_offset_modulo modulus q.amount sum (number c.rhs);
       O.lemma_offsets modulus (sum % modulus) p.amount q.amount;
       assert (number c.lhs == (sum % modulus + p.amount) % modulus)
         by (FStar.Tactics.V2.smt_sync' 0 0);
       assert (number c.rhs == (sum % modulus + q.amount) % modulus)
         by (FStar.Tactics.V2.smt_sync' 0 0);
       assert (truth a == truth b) by (FStar.Tactics.V2.smt_sync' 0 0)
     | _, _, _, _ -> ())
  | _, _ -> ()

private let lemma_forward number truth a b
  : Lemma (requires model number truth /\ D.scoped [] a /\ D.scoped [] b /\ forward a b)
          (ensures get_sort a == bool_sort /\ get_sort b == bool_sort /\ truth a == truth b)
  =
  if bound a b then lemma_bound number truth a b
  else if difference a b then lemma_difference number truth a b
  else lemma_interval number truth a b

let lemma_check number truth a b =
  if forward a b then lemma_forward number truth a b else lemma_forward number truth b a
