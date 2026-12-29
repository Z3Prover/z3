module Z3.Arena.FloatingPoint.Rewriter

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

module U = FStar.UInt32
module V = Z3.FloatingPoint.Value

type node = {
  id: U.t; sort: U.t; kind: U.t; ebits: U.t; sbits: U.t;
  op: U.t; arity: U.t; parameters: U.t; arg0: U.t; arg1: U.t;
  domain: U.t; domain_kind: U.t; mode: U.t;
}
type request = { source: node; a: node; b: node; inner: node; target: node }

let valid (n:node) = U.lt n.id 3758096384ul
let floating (n:node) =
  valid n && n.kind = 1ul && U.gte n.ebits 2ul && U.lte n.ebits 16ul &&
  U.gte n.sbits 2ul && U.lte n.sbits 128ul
let same_float (a b:node) =
  floating a && floating b && a.sort = b.sort && a.ebits = b.ebits && a.sbits = b.sbits
let special (n:node) : U.t =
  if floating n && n.arity = 0ul && n.parameters = 0ul then
    if n.op = 900ul then 1ul else if n.op = 901ul then 2ul
    else if n.op = 902ul then 3ul else if n.op = 903ul then 4ul
    else if n.op = 904ul then 5ul else 0ul
  else 0ul
let boolean (n:node) (value:bool) =
  valid n && n.kind = 3ul && n.arity = 0ul && n.parameters = 0ul &&
  n.op = (if value then 8ul else 9ul)
let rounding (n:node) =
  valid n && n.kind = 2ul && n.op = 921ul && n.arity = 0ul &&
  n.parameters = 0ul && U.lte n.mode 4ul
let unary (n a:node) =
  valid n && valid a && n.arity = 1ul && n.parameters = 0ul &&
  n.arg0 = a.id && n.domain = a.sort && n.domain_kind = a.kind
let binary (n a b:node) =
  valid n && valid a && valid b && n.arity = 2ul && n.parameters = 0ul &&
  n.arg0 = a.id && n.arg1 = b.id && n.domain = a.sort &&
  n.domain_kind = a.kind && a.sort = b.sort && a.kind = b.kind
let negative (a:U.t) : U.t =
  if a = 2ul then 3ul else if a = 3ul then 2ul
  else if a = 4ul then 5ul else if a = 5ul then 4ul else a
let absolute (a:U.t) : U.t =
  if a = 3ul then 2ul else if a = 5ul then 4ul else a
let less (a b:U.t) =
  a <> 1ul && b <> 1ul &&
  ((a = 3ul && b <> 3ul) || (b = 2ul && a <> 2ul))
let ieee_equal (a b:U.t) =
  a <> 1ul && b <> 1ul &&
  (a = b || ((a = 4ul || a = 5ul) && (b = 4ul || b = 5ul)))
let comparison (op a b:U.t) =
  if op = 907ul then less a b
  else if op = 908ul then less a b || ieee_equal a b
  else if op = 909ul then less b a
  else if op = 910ul then less b a || ieee_equal b a
  else op = 911ul && ieee_equal a b
let predicate (op a:U.t) =
  if op = 912ul then a = 1ul
  else if op = 913ul then a = 2ul || a = 3ul
  else if op = 914ul then a = 4ul || a = 5ul
  else if op = 917ul then a = 3ul || a = 5ul
  else if op = 918ul then a = 2ul || a = 4ul
  else false
let applicable (p:request) (rule:U.t) =
  let s, a, b, i, t = p.source, p.a, p.b, p.inner, p.target in
  valid t && s.sort = t.sort && s.kind = t.kind &&
  (if rule = 1ul || rule = 2ul then
     unary s a && same_float s a && special a <> 0ul &&
     s.op = (if rule = 1ul then 905ul else 906ul) &&
     special t = (if rule = 1ul then negative (special a) else absolute (special a))
   else if rule = 3ul then
     unary s a && unary a i && same_float s a && same_float a i &&
     s.op = 905ul && a.op = 905ul && t.id = i.id
   else if rule = 4ul then
     unary s a && unary a i && same_float s a && same_float a i &&
     s.op = 906ul && a.op = 906ul && t.id = a.id
   else if rule = 5ul then
     binary s a b && s.kind = 3ul && same_float a b &&
     U.gte s.op 907ul && U.lte s.op 911ul && special a <> 0ul && special b <> 0ul &&
     boolean t (comparison s.op (special a) (special b))
   else if rule = 6ul || rule = 7ul then
     binary s a b && s.kind = 3ul && same_float a b &&
     (if rule = 6ul then U.gte s.op 907ul && U.lte s.op 910ul else s.op = 911ul) &&
     (special a = 1ul || special b = 1ul) && boolean t false
   else if rule = 8ul then
     binary s a b && s.kind = 3ul && same_float a b &&
     (s.op = 907ul || s.op = 909ul) && a.id = b.id && boolean t false
   else if rule = 9ul then
     unary s a && s.kind = 3ul && floating a &&
     U.gte s.op 912ul && U.lte s.op 918ul && special a <> 0ul &&
     boolean t (predicate s.op (special a))
   else if rule = 10ul then
     binary s a b && s.kind = 3ul && s.op = 7ul && same_float a b &&
     special a <> 0ul && special b <> 0ul && boolean t (special a = special b)
   else if rule = 11ul then
     binary s a b && s.kind = 3ul && s.op = 7ul &&
     rounding a && rounding b && boolean t (a.mode = b.mode)
   else if rule = 12ul then
     binary s a b && same_float s a && same_float a b &&
     (s.op = 919ul || s.op = 920ul) &&
     ((special a = 1ul && t.id = b.id) || (special b = 1ul && t.id = a.id))
   else if rule = 13ul then
     binary s a b && s.kind = 3ul && same_float a b &&
     (s.op = 909ul || s.op = 910ul) && t.parameters = 0ul && t.arity = 2ul &&
     t.arg0 = b.id && t.arg1 = a.id && t.domain = a.sort && t.domain_kind = 1ul &&
     ((s.op = 909ul && t.op = 907ul) || (s.op = 910ul && t.op = 908ul))
   else false)
let classify (p:request) : r:U.t{r = 0ul \/ applicable p r} =
  if applicable p 1ul then 1ul else if applicable p 2ul then 2ul
  else if applicable p 3ul then 3ul else if applicable p 4ul then 4ul
  else if applicable p 5ul then 5ul else if applicable p 6ul then 6ul
  else if applicable p 7ul then 7ul else if applicable p 8ul then 8ul
  else if applicable p 9ul then 9ul else if applicable p 10ul then 10ul
  else if applicable p 11ul then 11ul else if applicable p 12ul then 12ul
  else if applicable p 13ul then 13ul else 0ul

let decode (a:U.t) : GTot V.value =
  if a = 2ul then V.Infinity false else if a = 3ul then V.Infinity true
  else if a = 4ul then V.Zero false else if a = 5ul then V.Zero true else V.NaN
noeq type interpretation = {
  number: U.t -> GTot V.value;
  truth: U.t -> GTot bool;
  mode: U.t -> GTot int;
}
let minimum_choice (x y fallback:V.value) : GTot V.value =
  if V.is_nan x then y else if V.is_nan y then x else fallback
let faithful (m:interpretation) (n:node) : GTot prop =
  (special n <> 0ul ==> m.number n.id == decode (special n)) /\
  (boolean n true ==> m.truth n.id == true) /\
  (boolean n false ==> m.truth n.id == false) /\
  (rounding n ==> m.mode n.id == U.v n.mode) /\
  (n.op = 905ul ==> m.number n.id == V.neg (m.number n.arg0)) /\
  (n.op = 906ul ==> m.number n.id == V.absolute (m.number n.arg0)) /\
  (907 <= U.v n.op /\ U.v n.op <= 911 ==>
    m.truth n.id == V.comparison (U.v n.op) (m.number n.arg0) (m.number n.arg1)) /\
  (912 <= U.v n.op /\ U.v n.op <= 918 ==>
    m.truth n.id == V.predicate (U.v n.op) (m.number n.arg0)) /\
  (n.op = 7ul /\ n.domain_kind = 1ul ==>
    m.truth n.id == (m.number n.arg0 = m.number n.arg1)) /\
  (n.op = 7ul /\ n.domain_kind = 2ul ==>
    m.truth n.id == (m.mode n.arg0 = m.mode n.arg1)) /\
  ((n.op = 919ul \/ n.op = 920ul) ==>
    m.number n.id == minimum_choice (m.number n.arg0) (m.number n.arg1) (m.number n.id))
let equivalent (m:interpretation) (p:request) : GTot prop =
  if p.source.kind = 1ul then m.number p.source.id == m.number p.target.id
  else m.truth p.source.id == m.truth p.target.id
let faithful_packet (m:interpretation) (p:request) : GTot prop =
  faithful m p.source /\ faithful m p.a /\ faithful m p.b /\
  faithful m p.inner /\ faithful m p.target
val lemma_applicable (m:interpretation) (p:request) (rule:U.t)
  : Lemma (requires applicable p rule /\ faithful_packet m p)
          (ensures equivalent m p)
