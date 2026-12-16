module Z3.Arena.Complex.Rewriter

open FStar.Real
module U = FStar.UInt32
module C = Z3.Complex

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

type node = {
  id:U.t; kind:U.t; sort:U.t; op:U.t; arity:U.t;
  arg0:U.t; arg1:U.t; signature:bool;
}
type request = { source:node; a:node; b:node }
let valid (n:node) = U.lt n.id 3758096384ul
let operand (n:node) = valid n && (n.kind = 1ul || n.kind = 2ul)
let constructor (n:node) =
  valid n && n.kind = 2ul && n.op = 1ul && n.arity = 2ul && n.signature &&
  U.lt n.arg0 3758096384ul && U.lt n.arg1 3758096384ul
let binary_input (p:request) =
  valid p.source && p.source.signature && p.source.kind = 2ul &&
  p.source.arity = 2ul && operand p.a && operand p.b &&
  (p.a.kind = 2ul || p.b.kind = 2ul) &&
  p.source.arg0 = p.a.id && p.source.arg1 = p.b.id
let unary_input (p:request) =
  valid p.source && p.source.signature && p.source.arity = 1ul &&
  operand p.a && p.a.kind = 2ul && p.source.arg0 = p.a.id
let applicable (p:request) (r:U.t) =
  if r = 1ul then binary_input p && p.source.op = 4ul
  else if r = 2ul then binary_input p && p.source.op = 5ul
  else if r = 3ul then binary_input p && p.source.op = 6ul
  else if r = 4ul then binary_input p && p.source.op = 7ul
  else if r = 5ul then unary_input p && p.source.kind = 2ul && p.source.op = 9ul
  else if r = 6ul || r = 7ul then
    unary_input p && p.source.kind = 1ul && constructor p.a &&
    p.source.op = (if r = 6ul then 2ul else 3ul)
  else if r = 8ul then
    valid p.source && p.source.signature && p.source.kind = 0ul &&
    p.source.op = 8ul && p.source.arity = 2ul &&
    operand p.a && operand p.b && p.a.kind = 2ul && p.b.kind = 2ul &&
    p.a.sort = p.b.sort && p.source.arg0 = p.a.id && p.source.arg1 = p.b.id
  else false
let classify (p:request) : r:U.t{r = 0ul \/ applicable p r} =
  if applicable p 1ul then 1ul else if applicable p 2ul then 2ul
  else if applicable p 3ul then 3ul else if applicable p 4ul then 4ul
  else if applicable p 5ul then 5ul else if applicable p 6ul then 6ul
  else if applicable p 7ul then 7ul else if applicable p 8ul then 8ul else 0ul

noeq type interpretation = {
  real_value:U.t -> GTot real;
  complex_value:U.t -> GTot C.number;
  quotient:C.quotient;
}
let faithful (m:interpretation) (n:node) : GTot prop =
  constructor n ==> m.complex_value n.id ==
    { C.re = m.real_value n.arg0; C.im = m.real_value n.arg1 }
let value (m:interpretation) (n:node) : GTot C.number =
  if n.kind = 1ul then C.embed (m.real_value n.id) else m.complex_value n.id
let part (m:interpretation) (n:node) (imaginary:bool) : GTot real =
  if n.kind = 1ul then (if imaginary then 0.0R else m.real_value n.id)
  else if constructor n then m.real_value (if imaginary then n.arg1 else n.arg0)
  else if imaginary then (m.complex_value n.id).C.im else (m.complex_value n.id).C.re
let operation (m:interpretation) (r:U.t) (a b:C.number) : GTot C.number =
  if r = 1ul then C.add a b else if r = 2ul then C.subtract a b
  else if r = 3ul then C.multiply a b else C.divide m.quotient a b
let lowered (m:interpretation) (p:request) (r:U.t) : GTot C.number =
  let a = part m p.a false in
  let b = part m p.a true in
  let c = part m p.b false in
  let d = part m p.b true in
  if r = 1ul then { C.re = a +. c; C.im = b +. d }
  else if r = 2ul then { C.re = a -. c; C.im = b -. d }
  else if r = 3ul then { C.re = a *. c -. b *. d; C.im = a *. d +. b *. c }
  else let den = c *. c +. d *. d in
    { C.re = m.quotient.apply (a *. c +. b *. d) den;
      C.im = m.quotient.apply (b *. c -. a *. d) den }
val lemma_binary (m:interpretation) (p:request) (r:U.t)
  : Lemma (requires applicable p r /\ (r = 1ul \/ r = 2ul \/ r = 3ul \/ r = 4ul) /\
                    faithful m p.a /\ faithful m p.b)
          (ensures operation m r (value m p.a) (value m p.b) == lowered m p r)
val lemma_negative (m:interpretation) (p:request)
  : Lemma (requires applicable p 5ul /\ faithful m p.a)
          (ensures C.negate (value m p.a) ==
            { C.re = 0.0R -. part m p.a false; C.im = 0.0R -. part m p.a true })
val lemma_projection (m:interpretation) (p:request) (imaginary:bool)
  : Lemma (requires applicable p (if imaginary then 7ul else 6ul) /\ faithful m p.a)
          (ensures (if imaginary then (value m p.a).C.im else (value m p.a).C.re) ==
            m.real_value (if imaginary then p.a.arg1 else p.a.arg0))
val lemma_equality (m:interpretation) (p:request)
  : Lemma (requires applicable p 8ul)
          (ensures (value m p.a == value m p.b) <==>
            ((m.complex_value p.a.id).C.re == (m.complex_value p.b.id).C.re /\
             (m.complex_value p.a.id).C.im == (m.complex_value p.b.id).C.im))
