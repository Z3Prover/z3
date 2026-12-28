module Z3.Arena.Complex.Rewriter

open FStar.Real
module U = FStar.UInt32
module C = Z3.Complex
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

let lemma_parts (m:interpretation) (n:node)
  : Lemma (requires faithful m n)
          (ensures (value m n).C.re == part m n false /\ (value m n).C.im == part m n true) =
  if n.kind = 1ul then () else if constructor n then () else ()

let lemma_binary (m:interpretation) (p:request) (r:U.t) =
  lemma_parts m p.a;
  lemma_parts m p.b;
  if r = 1ul || r = 2ul then ()
  else if r = 3ul then C.lemma_multiply_components (value m p.a) (value m p.b)
  else C.lemma_divide_components m.quotient (value m p.a) (value m p.b)

let lemma_negative (m:interpretation) (p:request) = lemma_parts m p.a
let lemma_projection (m:interpretation) (p:request) (imaginary:bool) = lemma_parts m p.a
let lemma_equality (m:interpretation) (p:request) =
  if ID.strong_excluded_middle
    ((m.complex_value p.a.id).C.re == (m.complex_value p.b.id).C.re /\
     (m.complex_value p.a.id).C.im == (m.complex_value p.b.id).C.im)
  then C.lemma_extensional (m.complex_value p.a.id) (m.complex_value p.b.id)
  else ()
