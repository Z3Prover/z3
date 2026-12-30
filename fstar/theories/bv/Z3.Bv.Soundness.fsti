module Z3.Bv.Soundness

#set-options "--smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open FStar.List.Tot
module B = Z3.Bv.Syntax
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot
module M = FStar.Math.Lemmas
module U = FStar.UInt
module R = Z3.Proof.Clause
module BS = Z3.Bool.Syntax
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module BR = Z3.Bool.Soundness
module C = Z3.Ast.Operators

(* Primitive SMT-LIB total division semantics, including zero divisors. *)
let division_model (number:expr -> GTot int) : prop =
  forall (f:func_decl) (x y:expr) (w:pos) (op:decl_kind).
    D.scoped [] (App f [x; y]) /\ B.operation f [x; y] == Some (w, op) /\
    (op = B.op_udiv \/ op = B.op_urem) ==>
    number (App f [x; y]) ==
      (if op = B.op_udiv then
         (if number y = 0 then U.ones w else number x / number y)
       else if number y = 0 then number x else number x % number y)

let rec bit_values (truth:expr -> GTot bool) (args:list expr)
  : GTot (list bool) (decreases args) =
  match args with [] -> [] | e :: rest -> truth e :: bit_values truth rest

(* Expression valuation is unconstrained off well-scoped terms.  The following
   laws specify only the numeral, range, and addition operations; they do not
   mention the normalizer or its acceptance predicate. *)
let rec value_sum (number:expr -> GTot int) (es:list expr) : GTot int (decreases es) =
  match es with
  | [] -> 0
  | e :: rest -> number e + value_sum number rest

let range_model (number:expr -> GTot int) : prop =
  forall (w:pos) (e:expr).
    D.scoped [] e /\ get_sort e == B.bv_sort w ==>
    0 <= number e /\ number e < pow2 w

let add_model (number:expr -> GTot int) : prop =
  range_model number /\
  (forall (e:expr) (w:pos) (n:int).
    D.scoped [] e /\ B.numeral e == Some (w, n) ==> number e == n) /\
  (forall (f:func_decl) (args:list expr) (w:pos).
    D.scoped [] (App f args) /\ B.add_width f args == Some w ==>
    number (App f args) == value_sum number args % pow2 w)

val lemma_add_application (number:expr -> GTot int) (f:func_decl) (args:list expr) (w:pos)
  : Lemma (requires add_model number /\ D.scoped [] (App f args) /\ B.add_width f args == Some w)
          (ensures number (App f args) == value_sum number args % pow2 w)

let word_model (number:expr -> GTot int) (truth:expr -> GTot bool) : prop =
  add_model number /\
  truth R.true_expr /\ not (truth R.false_expr) /\
  (forall (e:expr) (d:B.word_definition).
    D.scoped [] e /\ B.word_definition_parts e == Some d ==>
    number e == B.word_definition_value number d) /\
  (forall (e:expr) (w:pos) (args:list expr).
    D.scoped [] e /\ B.word_parts e == Some (w, args) ==>
    number e == B.bits_number (bit_values truth args)) /\
  (forall (e:expr) (s:B.extraction).
    D.scoped [] e /\ B.extract_parts e == Some s ==>
    number e == (number s.operand / pow2 s.low) % pow2 (s.high - s.low + 1)) /\
  (forall (e:expr) (c:B.concatenation).
    D.scoped [] e /\ B.concat_parts e == Some c ==>
    number e == number c.left * pow2 c.right_width + number c.right) /\
  (forall (e:expr) (c:B.concatenation3).
    D.scoped [] e /\ B.concat3_parts e == Some c ==>
    number e == number c.first * pow2 (c.width2 + c.width3) +
                number c.second * pow2 c.width3 + number c.third)

(* Primitive Boolean operator laws; none mentions a checker or a rewrite. *)
let rec truth_all (truth:expr -> GTot bool) (args:list expr) : GTot bool (decreases args) =
  match args with [] -> true | e :: rest -> truth e && truth_all truth rest

let rec truth_any (truth:expr -> GTot bool) (args:list expr) : GTot bool (decreases args) =
  match args with [] -> false | e :: rest -> truth e || truth_any truth rest

let boolean_model (truth:expr -> GTot bool) : prop =
  truth R.true_expr /\ not (truth R.false_expr) /\
  (forall (e:expr) (d:B.boolean_definition).
    D.scoped [] e /\ B.boolean_definition_parts e == Some d ==>
    truth e == B.boolean_definition_value truth d) /\
  (forall (a:expr).
    D.scoped [] a /\ get_sort a == bool_sort ==>
    truth (R.mk_not_expr a) == not (truth a)) /\
  (forall (a b:expr).
    D.scoped [] a /\ D.scoped [] b /\ get_sort a == bool_sort /\ get_sort b == bool_sort ==>
    truth (R.mk_eq_expr a b) == (truth a = truth b) /\
    truth (App BS.boolean_xor_decl [a; b]) == (truth a <> truth b) /\
    truth (App BS.boolean_implies_decl [a; b]) == (not (truth a) || truth b)) /\
  (forall (c a b:expr).
    D.scoped [] c /\ D.scoped [] a /\ D.scoped [] b /\
    get_sort c == bool_sort /\ get_sort a == bool_sort /\ get_sort b == bool_sort ==>
    truth (App BS.boolean_ite_decl [c; a; b]) == (if truth c then truth a else truth b)) /\
  (forall (args:list expr).
    D.scoped_args [] args /\ L.for_all (fun e -> get_sort e = bool_sort) args ==>
    truth (App (R.and_decl args) args) == truth_all truth args /\
    truth (App (R.or_decl args) args) == truth_any truth args)

let order_model (number:expr -> GTot int) (truth:expr -> GTot bool) : prop =
  word_model number truth /\ boolean_model truth /\
  (forall (e:expr) (c:B.unsigned_comparison).
    D.scoped [] e /\ B.unsigned_parts e == Some c ==>
    truth e == B.unsigned_value c.relation (number c.lhs) (number c.rhs)) /\
  (forall (w:pos) (a b:expr).
    D.scoped [] a /\ D.scoped [] b /\ get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w ==>
    truth (R.mk_eq_expr a b) == (number a = number b)) /\
  (forall (a b:expr).
    D.scoped [] a /\ D.scoped [] b /\ get_sort a == bool_sort /\ get_sort b == bool_sort ==>
    truth (App (R.or_decl [a; b]) [a; b]) == (truth a || truth b))

let choice_model (number:expr -> GTot int) (truth:expr -> GTot bool) : prop =
  forall (w:pos) (c t u:expr).
    D.scoped [] c /\ D.scoped [] t /\ D.scoped [] u /\
    get_sort c == bool_sort /\ get_sort t == B.bv_sort w /\ get_sort u == B.bv_sort w ==>
    number (App (B.term_ite_decl (get_sort t)) [c; t; u]) ==
      (if truth c then number t else number u)

let complement_model (number:expr -> GTot int) : prop =
  forall (f:func_decl) (x:expr) (w:pos).
    D.scoped [] (App f [x]) /\ B.operation f [x] == Some (w, B.op_not) ==>
    number (App f [x]) == U.lognot (U.to_uint_t w (number x))

val lemma_total_append (number:expr -> GTot int) (xs ys:list expr)
  : Lemma (ensures value_sum number (L.append xs ys) == value_sum number xs + value_sum number ys)


val lemma_add_residues (p:pos) (a b x y:int)
  : Lemma (requires a % p == x % p /\ b % p == y % p)
          (ensures (a + b) % p == (x + y) % p)

let rec word_sum (w:pos) (xs:list (U.uint_t w)) : Tot int (decreases xs) =
  match xs with [] -> 0 | x :: rest -> x + word_sum w rest

val lemma_calculate_nary_add (w:pos) (xs:list (U.uint_t w))
  : Lemma (requires Cons? xs)
          (ensures B.calculate_nary w B.op_add xs == word_sum w xs % pow2 w)


val lemma_calculate_add (w:pos) (x y:U.uint_t w)
  : Lemma (B.calculate w B.op_add [x; y] == word_sum w [x; y] % pow2 w)

let rec expression_words (number:expr -> GTot int) (w:pos) (args:list expr)
  : GTot (list (U.uint_t w)) (decreases args) =
  match args with
  | [] -> []
  | e :: rest -> U.to_uint_t w (number e) :: expression_words number w rest

val lemma_expression_words (number:expr -> GTot int) (w:pos) (args:list expr)
  : Lemma (requires range_model number /\ D.scoped_args [] args /\
                    L.for_all (fun e -> get_sort e = B.bv_sort w) args)
          (ensures word_sum w (expression_words number w args) == value_sum number args)


val lemma_summands (number:expr -> GTot int) (w:pos) (e:expr) (n:int) (atoms:list expr)
  : Lemma (requires add_model number /\ D.scoped [] e /\ B.summands w e == Some (n, atoms))
          (ensures get_sort e == B.bv_sort w /\
                   number e == (n + value_sum number atoms) % pow2 w)


val lemma_summands_args (number:expr -> GTot int) (w:pos) (args:list expr)
                        (n:int) (atoms:list expr)
  : Lemma (requires add_model number /\ D.scoped_args [] args /\
                    B.summands_args w args == Some (n, atoms))
          (ensures value_sum number args % pow2 w == (n + value_sum number atoms) % pow2 w)


val lemma_remove_atom (number:expr -> GTot int) (x:expr) (ys tail:list expr)
  : Lemma (requires B.remove_atom x ys == Some tail)
          (ensures value_sum number ys == number x + value_sum number tail)


val lemma_same_atoms (number:expr -> GTot int) (xs ys:list expr)
  : Lemma (requires B.same_atoms xs ys)
          (ensures value_sum number xs == value_sum number ys)


val lemma_equivalent (number:expr -> GTot int) (a b:expr)
  : Lemma (requires add_model number /\ B.equivalent a b)
          (ensures number a == number b)

let typed_number (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                 (rho:V.environment base sigma [])
                 (project:(s:sort -> V.value base sigma s -> GTot int)) (e:expr)
  : GTot int =
  if D.scoped [] e then project (get_sort e) (V.evaluate sigma i [] rho e) else 0

val lemma_equivalent_typed (#base:sort -> Type0) (sigma:V.signature)
                           (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                           (project:(s:sort -> V.value base sigma s -> GTot int))
                           (a b:expr)
  : Lemma (requires B.equivalent a b /\ add_model (typed_number sigma i rho project) /\
                    (forall (w:pos) (x y:expr).
                      D.scoped [] x /\ D.scoped [] y /\
                      get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w /\
                      project (get_sort x) (V.evaluate sigma i [] rho x) ==
                      project (get_sort y) (V.evaluate sigma i [] rho y) ==>
                      V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y))
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b)

val lemma_bit_values_length (truth:expr -> GTot bool) (args:list expr)
  : Lemma (ensures L.length (bit_values truth args) == L.length args)

val lemma_number_bounds (bs:list bool)
  : Lemma (B.bits_number bs < pow2 (L.length bs))

val lemma_number_equal (xs ys:list bool)
  : Lemma (requires L.length xs == L.length ys)
          (ensures (B.bits_number xs == B.bits_number ys) <==> xs == ys)


val lemma_numeral_bits (truth:expr -> GTot bool) (width:nat) (n:nat)
  : Lemma (requires truth R.true_expr /\ not (truth R.false_expr) /\ n < pow2 width)
          (ensures L.length (B.numeral_bits width n) == width /\
                   D.scoped_args [] (B.numeral_bits width n) /\
                   L.for_all (fun e -> get_sort e = bool_sort) (B.numeral_bits width n) /\
                   B.bits_number (bit_values truth (B.numeral_bits width n)) == n)


val lemma_parts (number:expr -> GTot int) (truth:expr -> GTot bool)
                (e:expr) (width:pos) (args:list expr)
  : Lemma (requires word_model number truth /\ D.scoped [] e /\ B.parts e == Some (width, args))
          (ensures width <= 4096 /\ L.length args == width /\
                   D.scoped_args [] args /\
                   L.for_all (fun a -> get_sort a = bool_sort) args /\
                   get_sort e == B.bv_sort width /\
                   number e == B.bits_number (bit_values truth args))

val lemma_constant_bits (truth:expr -> GTot bool) (args:list expr) (bs:list bool)
  : Lemma (requires truth R.true_expr /\ not (truth R.false_expr) /\ B.constant_bits args == Some bs)
          (ensures bit_values truth args == bs)


val lemma_literal_equivalent (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires word_model number truth /\ D.scoped [] a /\ D.scoped [] b /\
                    B.literal_equivalent a b)
          (ensures get_sort a == get_sort b /\ number a == number b)

val lemma_boolean_args (args:list expr)
  : Lemma (requires L.for_all (fun a -> get_sort a = bool_sort) args)
          (ensures sorts_match args (L.map (fun _ -> bool_sort) args))


val lemma_word_shape (args:list expr)
  : Lemma (requires L.length args > 0 /\ L.length args <= 4096 /\
                    D.scoped_args [] args /\ L.for_all (fun a -> get_sort a = bool_sort) args)
          (ensures D.scoped [] (B.word args) /\
                   B.word_parts (B.word args) == Some (L.length args, args) /\
                   get_sort (B.word args) == B.bv_sort (L.length args))

val lemma_split_shape (n:nat) (args:list expr)
  : Lemma (requires n <= L.length args /\ D.scoped_args [] args /\
                    L.for_all (fun a -> get_sort a = bool_sort) args)
          (ensures (let a, b = L.splitAt n args in
                    L.length a == n /\ L.length b == L.length args - n /\
                    D.scoped_args [] a /\ D.scoped_args [] b /\
                    L.for_all (fun e -> get_sort e = bool_sort) a /\
                    L.for_all (fun e -> get_sort e = bool_sort) b))


val lemma_split_values (truth:expr -> GTot bool) (n:nat) (args:list expr)
  : Lemma (requires n <= L.length args)
          (ensures (let a, b = L.splitAt n args in
                    L.splitAt n (bit_values truth args) ==
                      (bit_values truth a, bit_values truth b)))


val lemma_split_number (n:nat) (bs:list bool)
  : Lemma (requires n <= L.length bs)
          (ensures (let a, b = L.splitAt n bs in
                    B.bits_number bs == B.bits_number a + pow2 n * B.bits_number b))


val lemma_split_divmod (n:nat) (bs:list bool)
  : Lemma (requires n <= L.length bs)
          (ensures (let a, b = L.splitAt n bs in
                    B.bits_number bs / pow2 n == B.bits_number b /\
                    B.bits_number bs % pow2 n == B.bits_number a))

val lemma_extract_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool)
                          (e result:expr)
  : Lemma (requires word_model number truth /\ D.scoped [] e /\
                    B.extract_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\ number e == number result)

val lemma_append_number (xs ys:list bool)
  : Lemma (B.bits_number (xs @ ys) ==
           B.bits_number xs + pow2 (L.length xs) * B.bits_number ys)


val lemma_append_args (truth:expr -> GTot bool) (xs ys:list expr)
  : Lemma (requires D.scoped_args [] xs /\ D.scoped_args [] ys /\
                    L.for_all (fun a -> get_sort a = bool_sort) xs /\
                    L.for_all (fun a -> get_sort a = bool_sort) ys)
          (ensures D.scoped_args [] (xs @ ys) /\
                   L.for_all (fun a -> get_sort a = bool_sort) (xs @ ys) /\
                   bit_values truth (xs @ ys) == bit_values truth xs @ bit_values truth ys)


val lemma_concat_parts (number:expr -> GTot int) (truth:expr -> GTot bool)
                       (e:expr) (c:B.concatenation)
  : Lemma (requires word_model number truth /\ D.scoped [] e /\ B.concat_parts e == Some c)
          (ensures D.scoped [] c.left /\ D.scoped [] c.right /\
                   get_sort e == B.bv_sort (c.left_width + c.right_width) /\
                   number e == number c.left * pow2 c.right_width + number c.right)

val lemma_concat_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool)
                         (e result:expr)
  : Lemma (requires word_model number truth /\ D.scoped [] e /\
                    B.concat_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\ number e == number result)

#push-options "--fuel 4 --ifuel 2"
val lemma_boolean_app (f:func_decl) (args:list expr)
  : Lemma (requires D.scoped_args [] args /\
                    L.for_all (fun a -> get_sort a = bool_sort) args /\
                    f.domain == L.map (fun _ -> bool_sort) args /\ f.range == bool_sort)
          (ensures D.scoped [] (App f args) /\ get_sort (App f args) == bool_sort)

val lemma_equality_shape (x y:expr)
  : Lemma (requires D.scoped [] x /\ D.scoped [] y /\ get_sort x == get_sort y)
          (ensures D.scoped [] (R.mk_eq_expr x y) /\ get_sort (R.mk_eq_expr x y) == bool_sort)

val lemma_full_adder_shape (a b carry:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ D.scoped [] carry /\
                    get_sort a == bool_sort /\ get_sort b == bool_sort /\ get_sort carry == bool_sort)
          (ensures D.scoped [] (B.sum_bit a b carry) /\ D.scoped [] (B.carry_bit a b carry) /\
                   get_sort (B.sum_bit a b carry) == bool_sort /\
                   get_sort (B.carry_bit a b carry) == bool_sort)

val lemma_full_adder (truth:expr -> GTot bool) (a b carry:expr)
  : Lemma (requires boolean_model truth /\ D.scoped [] a /\ D.scoped [] b /\ D.scoped [] carry /\
                    get_sort a == bool_sort /\ get_sort b == bool_sort /\ get_sort carry == bool_sort)
          (ensures truth (B.sum_bit a b carry) == ((truth a <> truth b) <> truth carry) /\
                   truth (B.carry_bit a b carry) ==
                     (if truth a = truth b then truth a else truth carry))

#pop-options

val lemma_carry_arithmetic (n:nat) (a b c s d:nat) (k:nat{k <= 1}) (x y z:nat)
  : Lemma (requires s + 2 * d == a + b + c /\ z + pow2 n * k == x + y + d)
          (ensures s + 2 * z + pow2 (n + 1) * k == a + 2 * x + b + 2 * y + c)

val lemma_add_values (carry:bool) (xs ys:list bool)
  : Lemma (requires L.length xs == L.length ys)
          (ensures (let sums, overflow = B.add_values carry xs ys in
                    L.length sums == L.length xs /\
                    B.bits_number sums + pow2 (L.length xs) * B.bit_number overflow ==
                      B.bits_number xs + B.bits_number ys + B.bit_number carry))


val lemma_boolean_cons (head:expr) (tail:list expr)
  : Lemma (requires get_sort head == bool_sort /\
                    L.for_all (fun x -> get_sort x = bool_sort) tail)
          (ensures L.for_all (fun x -> get_sort x = bool_sort) (head :: tail))

val lemma_add_values_cons (carry a b:bool) (xs ys:list bool)
  : Lemma (ensures B.add_values carry (a :: xs) (b :: ys) ==
             (let sums, overflow = B.add_values (if a = b then a else carry) xs ys in
              ((a <> b) <> carry) :: sums, overflow))

val lemma_add_bits (truth:expr -> GTot bool) (carry:expr) (xs ys:list expr)
  : Lemma (requires boolean_model truth /\
                    D.scoped [] carry /\ get_sort carry == bool_sort /\
                    D.scoped_args [] xs /\ D.scoped_args [] ys /\
                    L.length xs == L.length ys /\
                    L.for_all (fun a -> get_sort a = bool_sort) xs /\
                    L.for_all (fun a -> get_sort a = bool_sort) ys)
          (ensures (let sums, overflow = B.add_bits carry xs ys in
                    L.length sums == L.length xs /\ D.scoped_args [] sums /\
                    L.for_all (fun a -> get_sort a = bool_sort) sums /\
                    D.scoped [] overflow /\ get_sort overflow == bool_sort /\
                    (bit_values truth sums, truth overflow) ==
                      B.add_values (truth carry) (bit_values truth xs) (bit_values truth ys)))


val lemma_add_number (width:nat) (xs ys sums:list bool) (overflow:bool) (pa pb:int)
  : Lemma (requires L.length xs == width /\ L.length ys == width /\
                    (sums, overflow) == B.add_values false xs ys /\
                    pa == B.bits_number xs /\ pb == B.bits_number ys)
          (ensures pa + pb == B.bits_number sums + pow2 width * B.bit_number overflow)

val lemma_addition_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool)
                           (e result:expr)
  : Lemma (requires word_model number truth /\ boolean_model truth /\ D.scoped [] e /\
                    B.addition_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\ number e == number result)

val lemma_concat_shape (m n:pos) (x y:expr)
  : Lemma (requires m + n <= 4096 /\ D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == B.bv_sort m /\ get_sort y == B.bv_sort n)
          (ensures D.scoped [] (B.concat m n x y) /\ get_sort (B.concat m n x y) == B.bv_sort (m + n) /\
                   B.concat_parts (B.concat m n x y) ==
                     Some { B.left_width = m; B.right_width = n; B.left = x; B.right = y })

val lemma_concat_value (number:expr -> GTot int) (truth:expr -> GTot bool)
                       (m n:pos) (x y:expr)
  : Lemma (requires word_model number truth /\ m + n <= 4096 /\
                    D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == B.bv_sort m /\ get_sort y == B.bv_sort n)
          (ensures D.scoped [] (B.concat m n x y) /\ get_sort (B.concat m n x y) == B.bv_sort (m + n) /\
                   number (B.concat m n x y) == number x * pow2 n + number y)

#push-options "--fuel 0 --ifuel 0 --using_facts_from 'Prims FStar.Math.Lemmas'"
val lemma_concat_association_numbers (m n:nat) (x y z:int)
  : Lemma ((x * pow2 m + y) * pow2 n + z ==
           x * pow2 (m + n) + (y * pow2 n + z))

#pop-options

val lemma_concat3_parts (number:expr -> GTot int) (truth:expr -> GTot bool)
                        (e:expr) (c:B.concatenation3)
  : Lemma (requires word_model number truth /\ D.scoped [] e /\ B.concat3_parts e == Some c)
          (ensures D.scoped [] c.first /\ D.scoped [] c.second /\ D.scoped [] c.third /\
                   get_sort c.first == B.bv_sort c.width1 /\ get_sort c.second == B.bv_sort c.width2 /\
                   get_sort c.third == B.bv_sort c.width3 /\ c.width1 + c.width2 + c.width3 <= 4096 /\
                   get_sort e == B.bv_sort (c.width1 + c.width2 + c.width3) /\
                   number e == number c.first * pow2 (c.width2 + c.width3) +
                               number c.second * pow2 c.width3 + number c.third)

val lemma_concat_association_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool)
                                    (e result:expr)
  : Lemma (requires word_model number truth /\ D.scoped [] e /\
                    B.concat_association_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\ number e == number result)

val lemma_concat3_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool)
                          (e result:expr)
  : Lemma (requires word_model number truth /\ D.scoped [] e /\
                    B.concat3_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\ number e == number result)

#push-options "--fuel 4 --ifuel 2"
val lemma_unsigned_shape (width:pos) (op:decl_kind) (a b:expr)
  : Lemma (requires width <= 4096 /\ (op = B.op_ult \/ op = B.op_ule \/ op = B.op_uge) /\
                    D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == B.bv_sort width /\ get_sort b == B.bv_sort width)
          (ensures D.scoped [] (B.unsigned width op a b) /\
                   B.unsigned_parts (B.unsigned width op a b) ==
                     Some { B.width = width; B.relation = op; B.lhs = a; B.rhs = b })

val lemma_compare_step_shape (a b lower:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ D.scoped [] lower /\
                    get_sort a == bool_sort /\ get_sort b == bool_sort /\ get_sort lower == bool_sort)
          (ensures D.scoped [] (B.compare_step a b lower) /\ get_sort (B.compare_step a b lower) == bool_sort)

val lemma_compare_step (truth:expr -> GTot bool) (a b lower:expr)
  : Lemma (requires boolean_model truth /\ D.scoped [] a /\ D.scoped [] b /\ D.scoped [] lower /\
                    get_sort a == bool_sort /\ get_sort b == bool_sort /\ get_sort lower == bool_sort)
          (ensures truth (B.compare_step a b lower) ==
                     (if truth a = truth b then truth lower else not (truth a)))

#pop-options

val lemma_unsigned_parts (number:expr -> GTot int) (truth:expr -> GTot bool)
                         (e:expr) (c:B.unsigned_comparison)
  : Lemma (requires order_model number truth /\ D.scoped [] e /\ B.unsigned_parts e == Some c)
          (ensures c.width <= 4096 /\ D.scoped [] c.lhs /\ D.scoped [] c.rhs /\
                   get_sort c.lhs == B.bv_sort c.width /\ get_sort c.rhs == B.bv_sort c.width /\
                   get_sort e == bool_sort /\
                   (c.relation = B.op_ult \/ c.relation = B.op_ule \/ c.relation = B.op_uge) /\
                   truth e == B.unsigned_value c.relation (number c.lhs) (number c.rhs))

val lemma_le_values (lower:bool) (xs ys:list bool)
  : Lemma (requires L.length xs == L.length ys)
          (ensures B.le_values lower xs ys ==
                     (B.bits_number xs < B.bits_number ys ||
                       (B.bits_number xs = B.bits_number ys && lower)))


val lemma_le_bits (truth:expr -> GTot bool) (lower:expr) (xs ys:list expr)
  : Lemma (requires boolean_model truth /\ D.scoped [] lower /\ get_sort lower == bool_sort /\
                    D.scoped_args [] xs /\ D.scoped_args [] ys /\ L.length xs == L.length ys /\
                    L.for_all (fun e -> get_sort e = bool_sort) xs /\
                    L.for_all (fun e -> get_sort e = bool_sort) ys)
          (ensures D.scoped [] (B.le_bits lower xs ys) /\ get_sort (B.le_bits lower xs ys) == bool_sort /\
                   truth (B.le_bits lower xs ys) ==
                     B.le_values (truth lower) (bit_values truth xs) (bit_values truth ys))


val lemma_extract_parts (number:expr -> GTot int) (truth:expr -> GTot bool)
                        (e:expr) (s:B.extraction)
  : Lemma (requires word_model number truth /\ D.scoped [] e /\ B.extract_parts e == Some s)
          (ensures D.scoped [] s.operand /\ get_sort s.operand == B.bv_sort s.source_width /\
                   get_sort e == B.bv_sort (s.high - s.low + 1) /\
                   number e == (number s.operand / pow2 s.low) % pow2 (s.high - s.low + 1))

val lemma_slice_shape (width:pos) (high low:nat) (x:expr)
  : Lemma (requires width <= 4096 /\ low <= high /\ high < width /\
                    D.scoped [] x /\ get_sort x == B.bv_sort width)
          (ensures D.scoped [] (B.order_slice width high low x) /\
                   B.extract_parts (B.order_slice width high low x) ==
                     Some { B.source_width = width; B.high = high; B.low = low; B.operand = x } /\
                   get_sort (B.order_slice width high low x) == B.bv_sort (high - low + 1))

val lemma_literal (number:expr -> GTot int) (truth:expr -> GTot bool) (w:pos) (n:int)
  : Lemma (requires word_model number truth /\ w <= 4096 /\ 0 <= n /\ n < pow2 w)
          (ensures D.scoped [] (B.literal w n) /\ get_sort (B.literal w n) == B.bv_sort w /\
                   number (B.literal w n) == n)

val lemma_low_slice (number:expr -> GTot int) (truth:expr -> GTot bool)
                    (width:pos) (m:pos{m < width}) (x:expr)
  : Lemma (requires word_model number truth /\ width <= 4096 /\
                    D.scoped [] x /\ get_sort x == B.bv_sort width)
          (ensures number (B.order_slice width (m - 1) 0 x) == number x % pow2 m)

val lemma_split_compare (width:pos) (m:pos{m < width}) (n:nat{n < pow2 m})
                        (x:nat{x < pow2 width})
  : Lemma ((n <= x) ==
            ((x / pow2 m) % pow2 (width - m) <> 0 || n <= x % pow2 m))

#push-options "--fuel 4 --ifuel 2"
val lemma_alternative (number:expr -> GTot int) (truth:expr -> GTot bool)
                      (w:pos) (upper zero lower:expr)
  : Lemma (requires order_model number truth /\ D.scoped [] upper /\ D.scoped [] zero /\
                    D.scoped [] lower /\ get_sort upper == B.bv_sort w /\
                    get_sort zero == B.bv_sort w /\ get_sort lower == bool_sort)
          (ensures D.scoped [] (B.alternative upper zero lower) /\
                   get_sort (B.alternative upper zero lower) == bool_sort /\
                   truth (B.alternative upper zero lower) ==
                     (number upper <> number zero || truth lower))

#pop-options

val lemma_split_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires order_model number truth /\ D.scoped [] e /\ B.split_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort result == bool_sort /\ truth e == truth result)

val lemma_division_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires word_model number truth /\ division_model number /\
                    D.scoped [] e /\ B.division_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\
                   (exists (w:pos). get_sort e == B.bv_sort w) /\ number e == number result)

val lemma_order_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires order_model number truth /\ D.scoped [] e /\ B.order_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort result == bool_sort /\ truth e == truth result)

let typed_truth (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                (rho:V.environment base sigma [])
                (project:(s:sort -> V.value base sigma s -> GTot bool)) (e:expr)
  : GTot bool =
  if D.scoped [] e then project (get_sort e) (V.evaluate sigma i [] rho e) else false

let word_reflection (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                    (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int)) : prop =
  forall (w:pos) (x y:expr).
    D.scoped [] x /\ D.scoped [] y /\
    get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w /\
    project (get_sort x) (V.evaluate sigma i [] rho x) ==
    project (get_sort y) (V.evaluate sigma i [] rho y) ==>
    V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y

let boolean_reflection (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                       (rho:V.environment base sigma [])
                       (project:(s:sort -> V.value base sigma s -> GTot bool)) : prop =
  forall (x y:expr).
    D.scoped [] x /\ D.scoped [] y /\ get_sort x == bool_sort /\ get_sort y == bool_sort /\
    project (get_sort x) (V.evaluate sigma i [] rho x) ==
    project (get_sort y) (V.evaluate sigma i [] rho y) ==>
    V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y

val lemma_literal_equivalent_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ B.literal_equivalent a b /\
                    word_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    word_reflection sigma i rho project)
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b)

val lemma_extract_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.extract_rewrite e == Some result /\
                    word_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    word_reflection sigma i rho project)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result)

val lemma_concat_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.concat_rewrite e == Some result /\
                    word_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    word_reflection sigma i rho project)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result)

val lemma_addition_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.addition_rewrite e == Some result /\
                    word_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    boolean_model (typed_truth sigma i rho bproject) /\ word_reflection sigma i rho project)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result)

val lemma_concat_association_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.concat_association_rewrite e == Some result /\
                    word_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    word_reflection sigma i rho project)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result)

val lemma_order_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.order_rewrite e == Some result /\
                    order_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    boolean_reflection sigma i rho bproject)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result)

val lemma_bit_equalities (truth:expr -> GTot bool) (xs ys:list expr)
  : Lemma (requires boolean_model truth /\ D.scoped_args [] xs /\ D.scoped_args [] ys /\
                    L.length xs == L.length ys /\
                    L.for_all (fun x -> get_sort x = bool_sort) xs /\
                    L.for_all (fun x -> get_sort x = bool_sort) ys)
          (ensures D.scoped_args [] (B.bit_equalities xs ys) /\
                   L.for_all (fun x -> get_sort x = bool_sort) (B.bit_equalities xs ys) /\
                   (truth_all truth (B.bit_equalities xs ys) <==>
                    bit_values truth xs == bit_values truth ys))


val lemma_boolean_domain_map (args:list expr)
  : Lemma (R.boolean_domain args == L.map (fun _ -> bool_sort) args)

val lemma_equality_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool)
                           (e result:expr)
  : Lemma (requires order_model number truth /\ D.scoped [] e /\
                    B.equality_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == bool_sort /\ get_sort result == bool_sort /\
                   truth e == truth result)

val lemma_equality_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.equality_rewrite e == Some result /\
                    order_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    boolean_reflection sigma i rho bproject)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result)

val lemma_split_numeral (x y n p:int)
  : Lemma (requires p > 0 /\ 0 <= y /\ y < p)
          (ensures (x * p + y == n) <==> (x == n / p /\ y == n % p))

val lemma_numeral_parts (number:expr -> GTot int) (truth:expr -> GTot bool)
                        (e:expr) (w:pos) (n:int)
  : Lemma (requires word_model number truth /\ D.scoped [] e /\ B.numeral e == Some (w,n))
          (ensures w <= 4096 /\ 0 <= n /\ n < pow2 w /\ get_sort e == B.bv_sort w /\ number e == n)

#push-options "--fuel 0 --ifuel 0 --using_facts_from 'Prims FStar.Math.Lemmas'"
val lemma_div_bound (m n:pos) (x:nat{x < pow2 (m + n)})
  : Lemma (0 <= x / pow2 n /\ x / pow2 n < pow2 m)

val lemma_concat_numeric_result (v n x y p:int)
  : Lemma (requires p > 0 /\ 0 <= y /\ y < p /\ v == x * p + y)
          (ensures ((v == n) <==> (x == n / p /\ y == n % p)) /\
                   ((v = n) == ((y = n % p) && (x = n / p))))

#pop-options

#push-options "--fuel 4 --ifuel 2 --z3rlimit 40"
val lemma_concat_numeral_equality (number:expr -> GTot int) (truth:expr -> GTot bool)
                                  (a b result:expr)
  : Lemma (requires order_model number truth /\ D.scoped [] a /\ D.scoped [] b /\
                    B.concat_numeral_equality a b == Some result)
          (ensures D.scoped [] result /\ get_sort result == bool_sort /\
                   truth result == (number a = number b))

#pop-options

val lemma_concat_equality_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool)
                                  (e result:expr)
  : Lemma (requires order_model number truth /\ D.scoped [] e /\
                    B.concat_equality_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == bool_sort /\ get_sort result == bool_sort /\
                   truth e == truth result)

val lemma_concat_equality_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.concat_equality_rewrite e == Some result /\
                    order_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    boolean_reflection sigma i rho bproject)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result)

val lemma_ite_parts (source c t u:expr)
  : Lemma (requires D.scoped [] source /\ B.ite_parts source == Some (c, t, u))
          (ensures source == App (B.term_ite_decl (get_sort t)) [c; t; u] /\
                   D.scoped [] c /\ D.scoped [] t /\ D.scoped [] u /\
                   get_sort c == bool_sort /\ get_sort t == get_sort u /\
                   get_sort source == get_sort t)

val lemma_boolean_junction (truth:expr -> GTot bool) (args:list expr)
  : Lemma (requires boolean_model truth /\ D.scoped_args [] args /\
                    L.for_all (fun e -> get_sort e = bool_sort) args)
          (ensures D.scoped [] (App (R.and_decl args) args) /\
                   D.scoped [] (App (R.or_decl args) args) /\
                   get_sort (App (R.and_decl args) args) == bool_sort /\
                   get_sort (App (R.or_decl args) args) == bool_sort /\
                   truth (App (R.and_decl args) args) == truth_all truth args /\
                   truth (App (R.or_decl args) args) == truth_any truth args)

val lemma_one_bit_choice (number:expr -> GTot int) (truth:expr -> GTot bool) (c:expr)
  : Lemma (requires word_model number truth /\ choice_model number truth /\
                    D.scoped [] c /\ get_sort c == bool_sort)
          (ensures (
            let e = App (B.term_ite_decl (B.bv_sort 1)) [c; B.literal 1 1; B.literal 1 0] in
            D.scoped [] e /\ get_sort e == B.bv_sort 1 /\
            number e == (if truth c then 1 else 0)))

val lemma_word_definition_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires order_model number truth /\ choice_model number truth /\
                   D.scoped [] e /\ B.word_definition_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == B.bv_sort 1 /\
                   get_sort result == B.bv_sort 1 /\ number e == number result)

val lemma_boolean_definition_expansion (truth:expr -> GTot bool) (d:B.boolean_definition)
  : Lemma (requires boolean_model truth /\
                    D.scoped [] d.B.first /\ D.scoped [] d.B.second /\ D.scoped [] d.B.third /\
                    get_sort d.B.first == bool_sort /\ get_sort d.B.second == bool_sort /\
                    get_sort d.B.third == bool_sort)
          (ensures D.scoped [] (B.boolean_definition_expansion d) /\
                   get_sort (B.boolean_definition_expansion d) == bool_sort /\
                   truth (B.boolean_definition_expansion d) == B.boolean_definition_value truth d)

val lemma_boolean_definition_rewrite (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires boolean_model truth /\ D.scoped [] e /\
                   B.boolean_definition_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == bool_sort /\
                   get_sort result == bool_sort /\ truth e == truth result)

val lemma_definition_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                   (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                   (project:(s:sort -> V.value base sigma s -> GTot int))
                   (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.definition_rewrite e == Some result /\
                   order_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                   choice_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                   word_reflection sigma i rho project /\ boolean_reflection sigma i rho bproject)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result)

#push-options "--fuel 4 --ifuel 2"
val lemma_ite_identity (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires order_model number truth /\ choice_model number truth /\
                    D.scoped [] e /\ B.ite_identity e == Some result)
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\
                   (exists (w:pos). get_sort e == B.bv_sort w) /\ number e == number result)

val lemma_numeral_branch (number:expr -> GTot int) (truth:expr -> GTot bool)
                         (w:pos) (guard other target:expr) (equal:bool)
  : Lemma (requires order_model number truth /\ D.scoped [] guard /\ D.scoped [] other /\
                    D.scoped [] target /\ get_sort guard == bool_sort /\
                    get_sort other == B.bv_sort w /\ get_sort target == B.bv_sort w)
          (ensures D.scoped [] (B.numeral_branch guard other target equal) /\
                   get_sort (B.numeral_branch guard other target equal) == bool_sort /\
                   truth (B.numeral_branch guard other target equal) ==
                     (if equal then truth guard || number other = number target
                      else truth guard && number other = number target))

val lemma_mixed_comparison (number:expr -> GTot int) (truth:expr -> GTot bool)
                           (source target result:expr)
  : Lemma (requires order_model number truth /\ choice_model number truth /\
                    D.scoped [] source /\ D.scoped [] target /\
                    B.mixed_comparison source target == Some result)
          (ensures D.scoped [] result /\ get_sort result == bool_sort /\
                   get_sort source == get_sort target /\
                   truth result == (number source = number target))

#pop-options

val lemma_mixed_equality (number:expr -> GTot int) (truth:expr -> GTot bool)
                         (e result:expr)
  : Lemma (requires order_model number truth /\ choice_model number truth /\ D.scoped [] e /\
                    B.mixed_equality e == Some result)
          (ensures D.scoped [] result /\ get_sort e == bool_sort /\ get_sort result == bool_sort /\
                   truth e == truth result)

val lemma_value_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires order_model number truth /\ D.scoped [] e /\
                    B.value_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == bool_sort /\
                   get_sort result == bool_sort /\ truth e == truth result)

val lemma_prefix_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires order_model number truth /\ D.scoped [] e /\ B.prefix_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == bool_sort /\
                   get_sort result == bool_sort /\ truth e == truth result)

val lemma_order_rewrite_all (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires order_model number truth /\ choice_model number truth /\
                    B.order_rewrite_all e == Some result)
          (ensures D.scoped [] e /\ D.scoped [] result /\ get_sort e == bool_sort /\
                   get_sort result == bool_sort /\ truth e == truth result)

val lemma_order_rewrite_all_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.order_rewrite_all e == Some result /\
                    order_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    choice_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    boolean_reflection sigma i rho bproject)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result)

val lemma_complement_value (number:expr -> GTot int) (truth:expr -> GTot bool)
                           (width:pos) (x:expr)
  : Lemma (requires word_model number truth /\ complement_model number /\ width <= 4096 /\
                    D.scoped [] x /\ get_sort x == B.bv_sort width)
          (ensures D.scoped [] (B.complement width x) /\ get_sort (B.complement width x) == B.bv_sort width /\
                   number (B.complement width x) == U.lognot (U.to_uint_t width (number x)))

val lemma_not_number (width:pos) (x:U.uint_t width)
  : Lemma (U.lognot x == pow2 width - 1 - x)

val lemma_not_concat_numbers (m n:pos) (x:U.uint_t m) (y:U.uint_t n) (z:U.uint_t (m + n))
  : Lemma (requires z == x * pow2 n + y)
          (ensures U.lognot z == U.lognot x * pow2 n + U.lognot y)

val lemma_not_operation (number:expr -> GTot int) (f:func_decl) (x:expr) (w:pos)
  : Lemma (requires complement_model number /\ D.scoped [] (App f [x]) /\
                    B.operation f [x] == Some (w, B.op_not))
          (ensures number (App f [x]) == U.lognot (U.to_uint_t w (number x)))

val lemma_complement_concat_value (number:expr -> GTot int) (truth:expr -> GTot bool)
                                 (m n:pos) (x y:expr)
  : Lemma (requires word_model number truth /\ complement_model number /\ m + n <= 4096 /\
                    D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == B.bv_sort m /\ get_sort y == B.bv_sort n)
          (ensures (let result = B.concat m n (B.complement m x) (B.complement n y) in
                    D.scoped [] result /\ get_sort result == B.bv_sort (m + n) /\
                    number result == U.lognot (U.to_uint_t m (number x)) * pow2 n +
                                     U.lognot (U.to_uint_t n (number y))))

val lemma_not_concat_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires word_model number truth /\ complement_model number /\ D.scoped [] e /\
                    B.not_concat_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\ number e == number result)

val lemma_not_concat_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.not_concat_rewrite e == Some result /\
                    word_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    complement_model (typed_number sigma i rho project) /\ word_reflection sigma i rho project)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result)

val lemma_word_rewrite_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e result:expr)
  : Lemma (requires D.scoped [] e /\ B.word_rewrite e == Some result /\
                    order_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    complement_model (typed_number sigma i rho project) /\
                    word_reflection sigma i rho project /\ boolean_reflection sigma i rho bproject)
          (ensures D.scoped [] result /\ V.evaluate sigma i [] rho e == V.evaluate sigma i [] rho result)

#push-options "--fuel 4 --ifuel 2 --z3rlimit 100"
val lemma_projection (number:expr -> GTot int) (truth:expr -> GTot bool)
                     (width:pos) (source:expr) (bit:nat)
  : Lemma (requires order_model number truth /\ width <= 4096 /\ bit < width /\
                    D.scoped [] source /\ get_sort source == B.bv_sort width)
          (ensures D.scoped [] (B.projection width source bit) /\
                   get_sort (B.projection width source bit) == bool_sort /\
                   truth (B.projection width source bit) ==
                     ((number source / pow2 bit) % 2 <> 0))

#pop-options

val lemma_projection_step (n:nat) (start:nat) (b:bool) (tail:nat)
  : Lemma (requires b == ((n / pow2 start) % 2 <> 0) /\ tail == n / pow2 (start + 1))
          (ensures (if b then 1 else 0) + 2 * tail == n / pow2 start)

val lemma_bits_cons (b:bool) (bs:list bool)
  : Lemma (B.bits_number (b :: bs) == (if b then 1 else 0) + 2 * B.bits_number bs)

#push-options "--fuel 1 --ifuel 1 --z3rlimit 40"
val lemma_projection_bits (number:expr -> GTot int) (truth:expr -> GTot bool)
                              (width:pos) (source:expr) (start count:nat)
  : Lemma (requires order_model number truth /\ width <= 4096 /\ start + count == width /\
                    D.scoped [] source /\ get_sort source == B.bv_sort width)
          (ensures L.length (B.projection_bits width source start count) == count /\
                   D.scoped_args [] (B.projection_bits width source start count) /\
                   L.for_all (fun e -> get_sort e = bool_sort) (B.projection_bits width source start count) /\
                   B.bits_number (bit_values truth (B.projection_bits width source start count)) ==
                     number source / pow2 start)


#pop-options

val lemma_matching_projections (width:pos) (source:expr) (start count:nat) (args:list expr)
  : Lemma (requires B.matching_projections width source start count args)
          (ensures args == B.projection_bits width source start count)


val lemma_div_one (n:int) : Lemma (n / 1 == n)

#push-options "--fuel 1 --ifuel 1 --z3rlimit 40"
val lemma_projection_equivalent (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires order_model number truth /\ D.scoped [] a /\ D.scoped [] b /\
                    B.projection_equivalent a b)
          (ensures get_sort a == get_sort b /\ number a == number b)

#pop-options

val lemma_projection_equivalent_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ B.projection_equivalent a b /\
                    order_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    word_reflection sigma i rho project)
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b)

val lemma_bits_equivalent_typed (#base:sort -> Type0) (s:S.checked_schema)
                   (bc:S.boolean_carrier base) (model:T.scalar_model base)
                   (other:V.interpretation base (S.signature s))
                   (rho:V.environment base (S.signature s) []) (xs ys:list expr)
  : Lemma (requires D.scoped_args [] xs /\ D.scoped_args [] ys /\
                    B.bits_equivalent xs ys)
          (ensures bit_values (T.truth_at s bc model other [] rho) xs ==
                   bit_values (T.truth_at s bc model other [] rho) ys)


val lemma_word_equivalent_sorted (#base:sort -> Type0) (s:S.checked_schema)
                   (bc:S.boolean_carrier base) (model:T.scalar_model base)
                   (other:V.interpretation base (S.signature s))
                   (rho:V.environment base (S.signature s) [])
                   (project:(t:sort -> V.value base (S.signature s) t -> GTot int))
                   (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ B.word_equivalent a b /\
                    word_model (typed_number (S.signature s) (T.interpretation s bc model other) rho project)
                               (T.truth_at s bc model other [] rho) /\
                    word_reflection (S.signature s) (T.interpretation s bc model other) rho project)
          (ensures V.evaluate (S.signature s) (T.interpretation s bc model other) [] rho a ==
                   V.evaluate (S.signature s) (T.interpretation s bc model other) [] rho b)

val lemma_word_equivalent_all_typed (#base:sort -> Type0) (s:S.checked_schema)
                   (bc:S.boolean_carrier base) (model:T.scalar_model base)
                   (other:V.interpretation base (S.signature s))
                   (rho:V.environment base (S.signature s) [])
                   (project:(t:sort -> V.value base (S.signature s) t -> GTot int))
                   (a b:expr)
  : Lemma (requires B.word_equivalent_all a b /\
                    order_model (typed_number (S.signature s) (T.interpretation s bc model other) rho project)
                                (T.truth_at s bc model other [] rho) /\
                    word_reflection (S.signature s) (T.interpretation s bc model other) rho project)
          (ensures V.evaluate (S.signature s) (T.interpretation s bc model other) [] rho a ==
                   V.evaluate (S.signature s) (T.interpretation s bc model other) [] rho b)

let arith_model (number:expr -> GTot int) : prop =
  forall (f:func_decl) (args:list expr) (w:pos) (op:decl_kind).
    D.scoped [] (App f args) /\ B.arith f args == Some (w, op) ==>
    number (App f args) == B.calculate_nary w op (expression_words number w args)

val lemma_extract_extract (z:nat) (tl w:nat) (h l:nat)
  : Lemma (requires l <= h /\ h < w)
          (ensures ((((z / pow2 tl) % pow2 w) / pow2 l) % pow2 (h - l + 1) ==
                    (z / pow2 (l + tl)) % pow2 (h - l + 1)))

#push-options "--fuel 3 --ifuel 2 --z3rlimit 60"
val lemma_extract_slice (number:expr -> GTot int) (truth:expr -> GTot bool)
                        (w:pos) (h l:nat) (x y:expr)
  : Lemma (requires word_model number truth /\ D.scoped [] x /\ D.scoped [] y /\ B.slice w h l x y)
          (ensures h < w /\ l <= h /\
                   get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort (h - l + 1) /\
                   number y == (number x / pow2 l) % pow2 (h - l + 1))

#pop-options

let rec low_words (k:pos) (w:pos{k <= w}) (xs:list (U.uint_t w)) (ys:list (U.uint_t k))
  : Tot bool (decreases xs) =
  match xs, ys with
  | [], [] -> true
  | x :: xs', y :: ys' -> y = x % pow2 k && low_words k w xs' ys'
  | _, _ -> false

#push-options "--fuel 2 --ifuel 1 --z3rlimit 60"
val lemma_low_words (k:pos) (w:pos{k <= w}) (op:decl_kind)
                        (xs:list (U.uint_t w)) (ys:list (U.uint_t k))
  : Lemma (requires (op = B.op_add \/ op = B.op_mul) /\ low_words k w xs ys)
          (ensures B.calculate_nary w op xs % pow2 k == B.calculate_nary k op ys)


#pop-options

#push-options "--fuel 2 --ifuel 1 --z3rlimit 60"
val lemma_extract_slices (number:expr -> GTot int) (truth:expr -> GTot bool)
                     (w:pos) (h:nat) (xs ys:list expr)
  : Lemma (requires word_model number truth /\ h < w /\
                    D.scoped_args [] xs /\ D.scoped_args [] ys /\ B.slices w h xs ys)
          (ensures low_words (h + 1) w (expression_words number w xs)
                                       (expression_words number (h + 1) ys))


#pop-options

#push-options "--fuel 3 --ifuel 2 --z3rlimit 80"
val lemma_extract_distribute (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires word_model number truth /\ arith_model number /\
                    D.scoped [] a /\ D.scoped [] b /\ B.distribute a b)
          (ensures get_sort a == get_sort b /\ number a == number b)

#pop-options

#push-options "--fuel 3 --ifuel 2 --z3rlimit 60"
val lemma_extract_conditional (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires word_model number truth /\ choice_model number truth /\
                    D.scoped [] a /\ D.scoped [] b /\ B.conditional a b)
          (ensures get_sort a == get_sort b /\ number a == number b)

#pop-options

val lemma_extract_concat_low (n:pos) (x y:nat) (h l:nat)
  : Lemma (requires l <= h /\ h < n)
          (ensures ((x * pow2 n + y) / pow2 l) % pow2 (h - l + 1) ==
                   (y / pow2 l) % pow2 (h - l + 1))

val lemma_extract_concat_high (n:pos) (x y:nat) (h l:nat)
  : Lemma (requires y < pow2 n /\ n <= l /\ l <= h)
          (ensures ((x * pow2 n + y) / pow2 l) % pow2 (h - l + 1) ==
                   (x / pow2 (l - n)) % pow2 (h - l + 1))

val lemma_extract_shift_concat (j l:nat) (x y:nat)
  : Lemma (ensures (x * pow2 (j + l) + y) / pow2 l == x * pow2 j + y / pow2 l)

val lemma_extract_low_concat (wx wy:pos) (x q:nat)
  : Lemma (requires q < pow2 wy)
          (ensures (x * pow2 wy + q) % pow2 (wx + wy) == (x % pow2 wx) * pow2 wy + q)

val lemma_extract_concat_across (n:pos) (wx wy:pos) (x y:nat) (h l:nat)
  : Lemma (requires y < pow2 n /\ l < n /\ n <= h /\ wx = h - n + 1 /\ wy = n - l)
          (ensures ((x * pow2 n + y) / pow2 l) % pow2 (wx + wy) ==
                   ((x / pow2 0) % pow2 wx) * pow2 wy + (y / pow2 l) % pow2 wy)

#push-options "--fuel 3 --ifuel 2 --z3rlimit 60"
val lemma_extract_piece (number:expr -> GTot int) (truth:expr -> GTot bool)
                        (w k:pos) (h l:nat) (x y:expr)
  : Lemma (requires word_model number truth /\ D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == B.bv_sort w /\ k = h - l + 1 /\ B.piece w h l x y)
          (ensures h < w /\ get_sort y == B.bv_sort k /\
                   number y == (number x / pow2 l) % pow2 k)

#pop-options

#push-options "--fuel 3 --ifuel 2 --z3rlimit 100"
val lemma_extract_concatenated (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires word_model number truth /\ D.scoped [] a /\ D.scoped [] b /\ B.concatenated a b)
          (ensures get_sort a == get_sort b /\ number a == number b)

#pop-options

val lemma_extract_check_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (a b:expr)
  : Lemma (requires B.extract_check a b /\
                    word_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    arith_model (typed_number sigma i rho project) /\
                    choice_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject) /\
                    word_reflection sigma i rho project)
          (ensures V.evaluate sigma i [] rho a == V.evaluate sigma i [] rho b)

let exhaustive_model (number:expr -> GTot int) (truth:expr -> GTot bool) : prop =
  word_model number truth /\
  (forall (e:expr) (z:B.zero_extension).
    D.scoped [] e /\ B.zero_extend_parts e == Some z ==> number e == number z.argument) /\
  (forall (f:func_decl). C.canonical_true f ==> truth (App f [])) /\
  (forall (f:func_decl). C.canonical_false f ==> not (truth (App f []))) /\
  (forall (f:func_decl) (a:expr).
    D.scoped [] (App f [a]) /\ C.canonical_not f ==> truth (App f [a]) == not (truth a)) /\
  (forall (f:func_decl) (args:list expr).
    D.scoped [] (App f args) /\ C.canonical_and f ==> truth (App f args) == truth_all truth args) /\
  (forall (f:func_decl) (args:list expr).
    D.scoped [] (App f args) /\ C.canonical_or f ==> truth (App f args) == truth_any truth args) /\
  (forall (f:func_decl) (a b:expr).
    D.scoped [] (App f [a; b]) /\ C.canonical_eq f /\ get_sort a == bool_sort ==>
    truth (App f [a; b]) == (truth a = truth b)) /\
  (forall (f:func_decl) (a b:expr) (w:pos).
    D.scoped [] (App f [a; b]) /\ C.canonical_eq f /\
    get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w ==>
    truth (App f [a; b]) == (number a = number b)) /\
  (forall (e:expr) (c:B.unsigned_comparison).
    D.scoped [] e /\ B.unsigned_parts e == Some c ==>
    truth e == B.unsigned_value c.relation (number c.lhs) (number c.rhs))

let rec exhaustive_total_bits (tbl:B.leaf_table) : Tot nat (decreases tbl) =
  match tbl with [] -> 0 | (_, w) :: rest -> w + exhaustive_total_bits rest

val lemma_exhaustive_within_bits (tbl:B.leaf_table) (acc:nat)
  : Lemma (requires B.within_bits tbl acc)
          (ensures acc + exhaustive_total_bits tbl <= B.max_leaf_bits)


val lemma_exhaustive_index (x:expr & pos) (tbl:B.leaf_table) (k:nat)
  : Lemma (requires B.index_of x tbl == Some k)
          (ensures k < L.length tbl /\ L.index tbl k == x)


let rec exhaustive_in_range (ws:list pos) (r:list int) : Tot bool (decreases ws) =
  match ws, r with
  | [], [] -> true
  | w :: ws', x :: r' -> 0 <= x && x < pow2 w && exhaustive_in_range ws' r'
  | _, _ -> false

val lemma_exhaustive_vectors (ws:list pos) (f:list int -> bool) (r:list int)
  : Lemma (requires B.for_all_vectors ws f /\ exhaustive_in_range ws r)
          (ensures f r)


val lemma_exhaustive_heads (rest:list pos) (k:nat) (f:list int -> bool) (x:int) (r':list int)
  : Lemma (requires B.for_all_heads rest k f /\ 0 <= x /\ x < k /\ exhaustive_in_range rest r')
          (ensures f (x :: r'))


let exhaustive_agrees (number:expr -> GTot int) (tbl:B.leaf_table) (v:nat -> int) : prop =
  forall (k:nat). k < L.length tbl ==> v k == number (fst (L.index tbl k))

val lemma_exhaustive_leaf (number:expr -> GTot int) (tbl:B.leaf_table)
                          (v:nat -> int) (w:pos) (e:expr)
  : Lemma (requires exhaustive_agrees number tbl v /\ Some? (B.leaf tbl v w e))
          (ensures get_sort e == B.bv_sort w /\ number e == Some?.v (B.leaf tbl v w e))

val lemma_exhaustive_bv_add_shape (tbl:B.leaf_table) (v:nat -> int)
                                 (w:pos) (f:func_decl) (x y:expr)
  : Lemma (requires None? (B.numeral (App f [x; y])) /\ None? (B.concat_parts (App f [x; y])) /\
                    B.operation f [x; y] == Some (w, B.op_add) /\ Some? (B.eval_bv tbl v w (App f [x; y])))
          (ensures Some? (B.eval_bv tbl v w x) /\ Some? (B.eval_bv tbl v w y) /\
                   Some?.v (B.eval_bv tbl v w (App f [x; y])) ==
                     (Some?.v (B.eval_bv tbl v w x) + Some?.v (B.eval_bv tbl v w y)) % pow2 w)

val lemma_exhaustive_bv_concat_shape (tbl:B.leaf_table) (v:nat -> int) (w:pos)
                                    (f:func_decl) (x y:expr) (c:B.concatenation)
  : Lemma (requires None? (B.numeral (App f [x; y])) /\ B.concat_parts (App f [x; y]) == Some c /\
                    Some? (B.eval_bv tbl v w (App f [x; y])))
          (ensures c.left == x /\ c.right == y /\ c.left_width + c.right_width == w /\
                   Some? (B.eval_bv tbl v c.left_width x) /\ Some? (B.eval_bv tbl v c.right_width y) /\
                   Some?.v (B.eval_bv tbl v w (App f [x; y])) ==
                   Some?.v (B.eval_bv tbl v c.left_width x) * pow2 c.right_width +
                   Some?.v (B.eval_bv tbl v c.right_width y))

val lemma_exhaustive_bv_other_shape (tbl:B.leaf_table) (v:nat -> int) (w:pos) (e:expr)
  : Lemma (requires None? (B.numeral e) /\ (match e with App _ [_] | App _ [_; _] -> False | _ -> True))
          (ensures B.eval_bv tbl v w e == B.leaf tbl v w e)

#push-options "--fuel 3 --ifuel 2 --z3rlimit 60"
val lemma_exhaustive_eval_bv (number:expr -> GTot int) (truth:expr -> GTot bool)
                      (tbl:B.leaf_table) (v:nat -> int) (w:pos) (e:expr)
  : Lemma (requires exhaustive_model number truth /\ D.scoped [] e /\
                    exhaustive_agrees number tbl v /\ Some? (B.eval_bv tbl v w e))
          (ensures get_sort e == B.bv_sort w /\ number e == Some?.v (B.eval_bv tbl v w e))


#pop-options

#push-options "--fuel 3 --ifuel 2 --z3rlimit 80"
val lemma_exhaustive_eval_bool (number:expr -> GTot int) (truth:expr -> GTot bool)
                        (tbl:B.leaf_table) (v:nat -> int) (e:expr)
  : Lemma (requires exhaustive_model number truth /\ D.scoped [] e /\
                    exhaustive_agrees number tbl v /\ Some? (B.eval_bool tbl v e))
          (ensures get_sort e == bool_sort /\ truth e == Some?.v (B.eval_bool tbl v e))


val lemma_exhaustive_eval_or (number:expr -> GTot int) (truth:expr -> GTot bool)
                  (tbl:B.leaf_table) (v:nat -> int) (args:list expr)
  : Lemma (requires exhaustive_model number truth /\ D.scoped_args [] args /\
                    exhaustive_agrees number tbl v /\ Some? (B.eval_or tbl v args))
          (ensures truth_any truth args == Some?.v (B.eval_or tbl v args))


val lemma_exhaustive_eval_and (number:expr -> GTot int) (truth:expr -> GTot bool)
                   (tbl:B.leaf_table) (v:nat -> int) (args:list expr)
  : Lemma (requires exhaustive_model number truth /\ D.scoped_args [] args /\
                    exhaustive_agrees number tbl v /\ Some? (B.eval_and tbl v args))
          (ensures truth_all truth args == Some?.v (B.eval_and tbl v args))


#pop-options

let rec exhaustive_actual (number:expr -> GTot int) (tbl:B.leaf_table)
  : GTot (list int) (decreases tbl) =
  match tbl with [] -> [] | (e, _) :: rest -> number e :: exhaustive_actual number rest

val lemma_exhaustive_actual_length (number:expr -> GTot int) (tbl:B.leaf_table)
  : Lemma (ensures L.length (exhaustive_actual number tbl) == L.length tbl)

val lemma_exhaustive_actual_index (number:expr -> GTot int) (tbl:B.leaf_table) (k:nat)
  : Lemma (requires k < L.length tbl)
          (ensures L.length (exhaustive_actual number tbl) == L.length tbl /\
                   L.index (exhaustive_actual number tbl) k == number (fst (L.index tbl k)))


val lemma_exhaustive_actual_range (number:expr -> GTot int) (tbl:B.leaf_table)
  : Lemma (requires range_model number /\ L.for_all B.closed_leaf tbl)
          (ensures exhaustive_in_range (B.widths tbl) (exhaustive_actual number tbl))


val lemma_exhaustive_actual_agrees (number:expr -> GTot int) (tbl:B.leaf_table)
  : Lemma (exhaustive_agrees number tbl (B.vector_value (exhaustive_actual number tbl)))

val lemma_exhaustive_valid (number:expr -> GTot int) (truth:expr -> GTot bool) (e:expr)
  : Lemma (requires exhaustive_model number truth /\ B.exhaustive_valid e)
          (ensures D.scoped [] e /\ get_sort e == bool_sort /\ truth e)

val lemma_exhaustive_valid_typed (#base:sort -> Type0) (sigma:V.signature)
                    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                    (project:(s:sort -> V.value base sigma s -> GTot int))
                    (bproject:(s:sort -> V.value base sigma s -> GTot bool)) (e:expr)
  : Lemma (requires B.exhaustive_valid e /\
                    exhaustive_model (typed_number sigma i rho project) (typed_truth sigma i rho bproject))
          (ensures D.scoped [] e /\ get_sort e == bool_sort /\
                   bproject (get_sort e) (V.evaluate sigma i [] rho e))

val lemma_exhaustive_valid_sorted (#base:sort -> Type0) (s:S.checked_schema)
                   (bc:S.boolean_carrier base) (model:T.scalar_model base)
                   (other:V.interpretation base (S.signature s))
                   (rho:V.environment base (S.signature s) [])
                   (project:(t:sort -> V.value base (S.signature s) t -> GTot int)) (e:expr)
  : Lemma (requires B.exhaustive_valid e /\
                    exhaustive_model
                      (typed_number (S.signature s) (T.interpretation s bc model other) rho project)
                      (T.truth_at s bc model other [] rho))
          (ensures D.scoped [] e /\ get_sort e == bool_sort /\
                   V.evaluate (S.signature s) (T.interpretation s bc model other) [] rho e ==
                   T.boolean s bc true)

val lemma_exhaustive_equivalent_typed (#base:sort -> Type0) (s:S.checked_schema)
                   (bc:S.boolean_carrier base) (model:T.scalar_model base)
                   (other:V.interpretation base (S.signature s))
                   (rho:V.environment base (S.signature s) [])
                   (project:(t:sort -> V.value base (S.signature s) t -> GTot int))
                   (a b:expr)
  : Lemma (requires B.exhaustive_equivalent a b /\
                    exhaustive_model
                      (typed_number (S.signature s) (T.interpretation s bc model other) rho project)
                      (T.truth_at s bc model other [] rho))
          (ensures D.scoped [] a /\ D.scoped [] b /\ get_sort a == get_sort b /\
                   V.evaluate (S.signature s) (T.interpretation s bc model other) [] rho a ==
                   V.evaluate (S.signature s) (T.interpretation s bc model other) [] rho b)
