module Z3.Bv.ShiftArithmetic

#set-options "--fuel 0 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

module K = Z3.Bv.Bitwise
open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module S = Z3.Bv.Slice

val lemma_left_bit (width:pos) (x amount:nat) (k:nat{k < width})
  : Lemma (K.bit ((x * pow2 amount) % pow2 width) k ==
           (if k < amount then false else K.bit x (k - amount)))

val lemma_product (modulus:pos) (x y:int) (amount:nat)
  : Lemma (((x * pow2 amount) % modulus * y) % modulus ==
           ((y * x) % modulus * pow2 amount) % modulus)

val lemma_compose (width:pos) (x:int)
                  (a:nat{a < pow2 width}) (b:nat{b < pow2 width})
  : Lemma (((x * pow2 a) % pow2 width * pow2 b) % pow2 width ==
           (if a <= (a + b) % pow2 width
            then (x * pow2 ((a + b) % pow2 width)) % pow2 width else 0))

val lemma_left_value (number:expr -> GTot int) (e amount x:expr) (width:pos)
  : Lemma (requires S.model number /\ D.scoped [] e /\ 0 <= number amount /\
                    S.classify e == Some (width, S.VariableShift S.Left width amount x))
          (ensures number e == (number x * pow2 (number amount)) % pow2 width)
