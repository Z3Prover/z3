module Z3.Arena.FloatingPoint.Arithmetic

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

module U = FStar.UInt32
module V = Z3.FloatingPoint.Value

type node = {
  id:U.t; sort:U.t; kind:U.t; ebits:U.t; sbits:U.t; op:U.t;
  arity:U.t; parameters:U.t; arg0:U.t; arg1:U.t; arg2:U.t; arg3:U.t; mode:U.t;
}
type request = { source:node; rm:node; a:node; b:node; c:node; target:node; negative:node }
let valid (n:node) = U.lt n.id 3758096384ul
let floating (n:node) =
  valid n && n.kind=1ul && U.gte n.ebits 2ul && U.lte n.ebits 16ul &&
  U.gte n.sbits 2ul && U.lte n.sbits 128ul
let same_float (a b:node) =
  floating a && floating b && a.sort=b.sort && a.ebits=b.ebits && a.sbits=b.sbits
let special (n:node) : U.t =
  if floating n && n.arity=0ul && n.parameters=0ul then
    if n.op=900ul then 1ul else if n.op=901ul then 2ul
    else if n.op=902ul then 3ul else if n.op=903ul then 4ul
    else if n.op=904ul then 5ul else 0ul
  else 0ul
let mode_literal (n:node) =
  valid n && n.kind=2ul && n.op=921ul && n.arity=0ul &&
  n.parameters=0ul && U.lte n.mode 4ul
let negative (a:U.t) : U.t =
  if a=2ul then 3ul else if a=3ul then 2ul
  else if a=4ul then 5ul else if a=5ul then 4ul else a
let sign (a:U.t) = a=3ul || a=5ul
let infinity (a:U.t) = a=2ul || a=3ul
let zero (a:U.t) = a=4ul || a=5ul
let add_code (rm a b:U.t) : U.t =
  if a=1ul || b=1ul then 1ul
  else if infinity a && infinity b then (if a=b then a else 1ul)
  else if infinity a then a else if infinity b then b
  else if a=b then a else if rm=3ul then 5ul else 4ul
let mul_code (a b:U.t) : U.t =
  if a=1ul || b=1ul || (infinity a && zero b) || (zero a && infinity b) then 1ul
  else if infinity a || infinity b then (if sign a <> sign b then 3ul else 2ul)
  else if sign a <> sign b then 5ul else 4ul
let div_code (a b:U.t) : U.t =
  if a=1ul || b=1ul || (infinity a && infinity b) || (zero a && zero b) then 1ul
  else if infinity a then (if sign a <> sign b then 3ul else 2ul)
  else if sign a <> sign b then 5ul else 4ul
let rem_code (a b:U.t) : U.t =
  if a=1ul || b=1ul || infinity a || zero b then 1ul else a
let unary_code (op a:U.t) : U.t =
  if op=927ul && a=3ul then 1ul else a
let result_code (p:request) : U.t =
  let op, rm, a, b, c = p.source.op, p.rm.mode, special p.a, special p.b, special p.c in
  if op=922ul then add_code rm a b
  else if op=923ul then add_code rm a (negative b)
  else if op=924ul then mul_code a b
  else if op=925ul then div_code a b
  else if op=926ul then add_code rm (mul_code a b) c
  else if op=929ul then rem_code a b
  else unary_code op a
let shape (p:request) =
  let s = p.source in
  same_float s p.target && same_float s p.a && s.parameters=0ul &&
  U.gte s.op 922ul && U.lte s.op 929ul &&
  (if s.op=929ul then
     s.arity=2ul && s.arg0=p.a.id && s.arg1=p.b.id && same_float s p.b
   else valid p.rm && p.rm.kind=2ul && s.arg0=p.rm.id && s.arg1=p.a.id &&
     (if s.op=927ul || s.op=928ul then s.arity=2ul
      else same_float s p.b && s.arg2=p.b.id &&
        (if s.op=926ul then s.arity=4ul && s.arg3=p.c.id && same_float s p.c
         else s.arity=3ul)))
let constants (p:request) =
  (p.source.op=929ul || mode_literal p.rm) && special p.a<>0ul &&
  ((p.source.op=927ul || p.source.op=928ul) || special p.b<>0ul) &&
  (p.source.op<>926ul || special p.c<>0ul) &&
  special p.target<>0ul && special p.target=result_code p
let subtraction (p:request) =
  p.source.op=923ul && p.target.op=922ul && p.target.parameters=0ul &&
  p.target.arity=3ul && p.target.arg0=p.rm.id && p.target.arg1=p.a.id &&
  p.target.arg2=p.negative.id && same_float p.source p.negative &&
  p.negative.op=905ul && p.negative.parameters=0ul &&
  p.negative.arity=1ul && p.negative.arg0=p.b.id
let nan_fma (p:request) =
  p.source.op=926ul && special p.target=1ul &&
  (special p.a=1ul || special p.b=1ul || special p.c=1ul)
let applicable (p:request) (rule:U.t) =
  shape p && ((rule=p.source.op && constants p) ||
              (rule=930ul && subtraction p) || (rule=931ul && nan_fma p))
let classify (p:request) : r:U.t{r=0ul \/ applicable p r} =
  if not (shape p) then 0ul
  else if constants p then p.source.op
  else if subtraction p then 930ul
  else if nan_fma p then 931ul else 0ul

let decode (a:U.t) : GTot V.value =
  if a=2ul then V.Infinity false else if a=3ul then V.Infinity true
  else if a=4ul then V.Zero false else if a=5ul then V.Zero true else V.NaN
let add_value (fallback:V.value) (rm:int) (x y:V.value) : GTot V.value =
  match x, y with
  | V.NaN, _ | _, V.NaN -> V.NaN
  | V.Infinity a, V.Infinity b -> if a=b then V.Infinity a else V.NaN
  | V.Infinity a, _ | _, V.Infinity a -> V.Infinity a
  | V.Zero a, V.Zero b -> V.Zero (if a=b then a else rm=3)
  | _, _ -> fallback
let mul_value (fallback:V.value) (x y:V.value) : GTot V.value =
  match x, y with
  | V.NaN, _ | _, V.NaN -> V.NaN
  | V.Infinity _, V.Zero _ | V.Zero _, V.Infinity _ -> V.NaN
  | V.Infinity a, _ -> V.Infinity (a <> V.sign y)
  | _, V.Infinity b -> V.Infinity (V.sign x <> b)
  | V.Zero a, _ -> V.Zero (a <> V.sign y)
  | _, V.Zero b -> V.Zero (V.sign x <> b)
  | _, _ -> fallback
let div_value (fallback:V.value) (x y:V.value) : GTot V.value =
  match x, y with
  | V.NaN, _ | _, V.NaN -> V.NaN
  | V.Infinity _, V.Infinity _ | V.Zero _, V.Zero _ -> V.NaN
  | V.Infinity a, _ -> V.Infinity (a <> V.sign y)
  | _, V.Infinity b -> V.Zero (V.sign x <> b)
  | _, V.Zero b -> V.Infinity (V.sign x <> b)
  | V.Zero a, _ -> V.Zero (a <> V.sign y)
  | _, _ -> fallback
let rem_value (fallback:V.value) (x y:V.value) : GTot V.value =
  match x, y with
  | V.NaN, _ | _, V.NaN | V.Infinity _, _ | _, V.Zero _ -> V.NaN
  | _, V.Infinity _ -> x
  | V.Zero a, _ -> V.Zero a
  | _, _ -> fallback
let unary_value (fallback:V.value) (op:U.t) (x:V.value) : GTot V.value =
  if op=928ul then (match x with V.Finite _ _ _ -> fallback | _ -> x)
  else match x with
  | V.NaN -> V.NaN
  | V.Infinity true | V.Finite true _ _ -> V.NaN
  | V.Infinity false -> V.Infinity false
  | V.Zero a -> V.Zero a
  | _ -> fallback
noeq type interpretation = {
  number:U.t -> GTot V.value;
  mode:U.t -> GTot int;
  finite_binary:U.t -> U.t -> int -> V.value -> V.value -> GTot V.value;
  finite_fma:U.t -> int -> V.value -> V.value -> V.value -> GTot V.value;
  finite_unary:U.t -> U.t -> int -> V.value -> GTot V.value;
}
let binary_value (m:interpretation) (op sort:U.t) (rm:int) (x y:V.value) : GTot V.value =
  let y = if op=923ul then V.neg y else y in
  let op = if op=923ul then 922ul else op in
  let fallback = m.finite_binary op sort rm x y in
  if op=922ul then add_value fallback rm x y
  else if op=924ul then mul_value fallback x y
  else if op=925ul then div_value fallback x y
  else rem_value fallback x y
let fma_value (m:interpretation) (sort:U.t) (rm:int) (x y z:V.value) : GTot V.value =
  if V.is_nan x || V.is_nan y || V.is_nan z then V.NaN
  else
    let fallback = m.finite_fma sort rm x y z in
    match x, y with
    | V.Finite _ _ _, V.Finite _ _ _ -> fallback
    | _, _ -> add_value fallback rm (mul_value fallback x y) z
let operation (m:interpretation) (n:node) : GTot V.value =
  if n.op=927ul || n.op=928ul then
    unary_value (m.finite_unary n.op n.sort (m.mode n.arg0) (m.number n.arg1))
                n.op (m.number n.arg1)
  else if n.op=929ul then binary_value m n.op n.sort 0 (m.number n.arg0) (m.number n.arg1)
  else if n.op=926ul then
    fma_value m n.sort (m.mode n.arg0) (m.number n.arg1) (m.number n.arg2) (m.number n.arg3)
  else binary_value m n.op n.sort (m.mode n.arg0) (m.number n.arg1) (m.number n.arg2)
let faithful (m:interpretation) (n:node) : GTot prop =
  (special n<>0ul ==> m.number n.id == decode (special n)) /\
  (mode_literal n ==> m.mode n.id == U.v n.mode) /\
  (n.op=905ul ==> m.number n.id == V.neg (m.number n.arg0)) /\
  (922 <= U.v n.op /\ U.v n.op <= 929 ==> m.number n.id == operation m n)
let faithful_packet (m:interpretation) (p:request) : GTot prop =
  faithful m p.source /\ faithful m p.rm /\ faithful m p.a /\ faithful m p.b /\
  faithful m p.c /\ faithful m p.target /\ faithful m p.negative
val lemma_applicable (m:interpretation) (p:request) (rule:U.t)
  : Lemma (requires applicable p rule /\ faithful_packet m p)
          (ensures m.number p.source.id == m.number p.target.id)
