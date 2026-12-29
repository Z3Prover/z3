module Z3.Complex.Semantics

open Z3.Ast.Syntax
open FStar.Real
module C = Z3.Complex
module X = Z3.Complex.Syntax

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10"

noeq type interpretation = {
  real_atom: expr -> GTot real;
  complex_atom: expr -> GTot C.number;
  boolean_atom: expr -> GTot bool;
  quotient: C.quotient;
}

val default_interpretation : unit -> GTot interpretation
val real_value (m:interpretation) (e:expr) : GTot real
val complex_value (m:interpretation) (e:expr) : GTot C.number
val truth (m:interpretation) (e:expr) : GTot bool

let equivalent (m:interpretation) (a b:expr) : prop =
  get_sort a == get_sort b /\
  (if get_sort a = X.real_s then real_value m a == real_value m b
   else if get_sort a = X.complex_s then complex_value m a == complex_value m b
   else if get_sort a = bool_sort then truth m a == truth m b
   else False)

val lemma_make (m:interpretation) (a b:expr)
  : Lemma (requires get_sort a == X.real_s /\ get_sort b == X.real_s)
          (ensures complex_value m (X.make a b) == { C.re = real_value m a; im = real_value m b })
val lemma_projection (m:interpretation) (imaginary:bool) (e:expr)
  : Lemma (requires get_sort e == X.complex_s)
          (ensures real_value m (X.project imaginary e) ==
             (if imaginary then (complex_value m e).C.im else (complex_value m e).C.re))
val lemma_part (m:interpretation) (imaginary:bool) (e:expr)
  : Lemma (requires X.operand_sort (get_sort e))
          (ensures get_sort (X.part imaginary e) == X.real_s /\
                   real_value m (X.part imaginary e) ==
                   (if imaginary then (complex_value m e).C.im else (complex_value m e).C.re))
val lemma_real_binary (m:interpretation) (o:X.operation) (a b:expr)
  : Lemma (requires get_sort a == X.real_s /\ get_sort b == X.real_s)
          (ensures real_value m (X.real_binary o a b) ==
             (match o with
              | X.Add -> real_value m a +. real_value m b
              | X.Subtract -> real_value m a -. real_value m b
              | X.Multiply -> real_value m a *. real_value m b
              | X.Divide -> m.quotient.apply (real_value m a) (real_value m b)))
val lemma_real_negative (m:interpretation) (a:expr)
  : Lemma (requires get_sort a == X.real_s)
          (ensures real_value m (X.real_negative a) == 0.0R -. real_value m a)
val lemma_binary (m:interpretation) (e a b:expr) (o:X.operation)
  : Lemma (requires X.binary_parts e == Some (o, a, b))
          (ensures complex_value m e ==
             (match o with
              | X.Add -> C.add (complex_value m a) (complex_value m b)
              | X.Subtract -> C.subtract (complex_value m a) (complex_value m b)
              | X.Multiply -> C.multiply (complex_value m a) (complex_value m b)
              | X.Divide -> C.divide m.quotient (complex_value m a) (complex_value m b)))
val lemma_negative (m:interpretation) (e:expr)
  : Lemma (requires get_sort e == X.complex_s)
          (ensures complex_value m (App X.negative_decl [e]) == C.negate (complex_value m e))
val lemma_real_equality (m:interpretation) (a b:expr)
  : Lemma (requires get_sort a == X.real_s /\ get_sort b == X.real_s)
          (ensures truth m (App (Z3.Proof.Clause.eq_decl X.real_s) [a; b]) <==>
                   real_value m a == real_value m b)
val lemma_complex_equality (m:interpretation) (a b:expr)
  : Lemma (requires get_sort a == X.complex_s /\ get_sort b == X.complex_s)
          (ensures truth m (App (Z3.Proof.Clause.eq_decl X.complex_s) [a; b]) <==>
                   complex_value m a == complex_value m b)
val lemma_conjunction (m:interpretation) (a b:expr)
  : Lemma (truth m (App (Z3.Proof.Clause.and_decl [a; b]) [a; b]) ==
           (truth m a && truth m b))
