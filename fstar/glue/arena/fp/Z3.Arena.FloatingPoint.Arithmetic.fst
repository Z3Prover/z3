module Z3.Arena.FloatingPoint.Arithmetic

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --using_facts_from '* -Z3.Arena.FloatingPoint.Arithmetic.classify -Z3.Arena.FloatingPoint.Arithmetic.applicable -Z3.Arena.FloatingPoint.Arithmetic.faithful -Z3.Arena.FloatingPoint.Arithmetic.faithful_packet'"

module U = FStar.UInt32
module V = Z3.FloatingPoint.Value

let lemma_neg_code (a:U.t)
  : Lemma (requires 1 <= U.v a /\ U.v a <= 5)
          (ensures 1 <= U.v (negative a) /\ U.v (negative a) <= 5 /\
                   decode (negative a) == V.neg (decode a)) =
  if a=1ul then () else if a=2ul then () else if a=3ul then () else if a=4ul then () else ()

let lemma_add_code (fallback:V.value) (rm a b:U.t)
  : Lemma (requires 1 <= U.v a /\ U.v a <= 5 /\ 1 <= U.v b /\ U.v b <= 5)
          (ensures 1 <= U.v (add_code rm a b) /\ U.v (add_code rm a b) <= 5 /\
                   add_value fallback (U.v rm) (decode a) (decode b) == decode (add_code rm a b)) =
  if a=1ul then (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())
  else if a=2ul then (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())
  else if a=3ul then (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())
  else if a=4ul then (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())
  else (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())

let lemma_mul_code (fallback:V.value) (a b:U.t)
  : Lemma (requires 1 <= U.v a /\ U.v a <= 5 /\ 1 <= U.v b /\ U.v b <= 5)
          (ensures 1 <= U.v (mul_code a b) /\ U.v (mul_code a b) <= 5 /\
                   mul_value fallback (decode a) (decode b) == decode (mul_code a b)) =
  if a=1ul then (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())
  else if a=2ul then (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())
  else if a=3ul then (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())
  else if a=4ul then (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())
  else (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())

let lemma_div_code (fallback:V.value) (a b:U.t)
  : Lemma (requires 1 <= U.v a /\ U.v a <= 5 /\ 1 <= U.v b /\ U.v b <= 5)
          (ensures div_value fallback (decode a) (decode b) == decode (div_code a b)) =
  if a=1ul then (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())
  else if a=2ul then (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())
  else if a=3ul then (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())
  else if a=4ul then (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())
  else (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())

let lemma_rem_code (fallback:V.value) (a b:U.t)
  : Lemma (requires 1 <= U.v a /\ U.v a <= 5 /\ 1 <= U.v b /\ U.v b <= 5)
          (ensures rem_value fallback (decode a) (decode b) == decode (rem_code a b)) =
  if a=1ul then (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())
  else if a=2ul then (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())
  else if a=3ul then (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())
  else if a=4ul then (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())
  else (if b=1ul then () else if b=2ul then () else if b=3ul then () else if b=4ul then () else ())

let lemma_unary_code (fallback:V.value) (op a:U.t)
  : Lemma (requires (op=927ul \/ op=928ul) /\ 1 <= U.v a /\ U.v a <= 5)
          (ensures unary_value fallback op (decode a) == decode (unary_code op a)) =
  if a=1ul then () else if a=2ul then () else if a=3ul then () else if a=4ul then () else ()

let lemma_binary_code (m:interpretation) (op sort rm a b:U.t)
  : Lemma (requires (op=922ul \/ op=923ul \/ op=924ul \/ op=925ul \/ op=929ul) /\
                    1 <= U.v a /\ U.v a <= 5 /\ 1 <= U.v b /\ U.v b <= 5)
          (ensures binary_value m op sort (U.v rm) (decode a) (decode b) ==
            decode (if op=922ul then add_code rm a b
                    else if op=923ul then add_code rm a (negative b)
                    else if op=924ul then mul_code a b
                    else if op=925ul then div_code a b else rem_code a b)) =
  let op' = if op=923ul then 922ul else op in
  let b' = if op=923ul then negative b else b in
  if op=923ul then lemma_neg_code b else ();
  let fallback = m.finite_binary op' sort (U.v rm) (decode a) (decode b') in
  if op=922ul || op=923ul then lemma_add_code fallback rm a b'
  else if op=924ul then lemma_mul_code fallback a b
  else if op=925ul then lemma_div_code fallback a b
  else lemma_rem_code fallback a b

let lemma_fma_code (m:interpretation) (sort rm a b c:U.t)
  : Lemma (requires 1 <= U.v a /\ U.v a <= 5 /\ 1 <= U.v b /\ U.v b <= 5 /\
                    1 <= U.v c /\ U.v c <= 5)
          (ensures fma_value m sort (U.v rm) (decode a) (decode b) (decode c) ==
                   decode (add_code rm (mul_code a b) c)) =
  let fallback = m.finite_fma sort (U.v rm) (decode a) (decode b) (decode c) in
  lemma_mul_code fallback a b;
  lemma_add_code fallback rm (mul_code a b) c

#push-options "--using_facts_from '* -Z3.Arena.FloatingPoint.Arithmetic.classify -Z3.Arena.FloatingPoint.Arithmetic.result_code -Z3.Arena.FloatingPoint.Arithmetic.constants -Z3.Arena.FloatingPoint.Arithmetic.subtraction -Z3.Arena.FloatingPoint.Arithmetic.nan_fma'"
let lemma_packet (m:interpretation) (p:request)
  : Lemma (requires faithful_packet m p)
          (ensures faithful m p.source /\ faithful m p.rm /\ faithful m p.a /\ faithful m p.b /\
                   faithful m p.c /\ faithful m p.target /\ faithful m p.negative) = ()
let lemma_literal (m:interpretation) (n:node)
  : Lemma (requires faithful m n /\ special n<>0ul)
          (ensures m.number n.id == decode (special n) /\
                   1 <= U.v (special n) /\ U.v (special n) <= 5) = ()
let lemma_source (m:interpretation) (p:request)
  : Lemma (requires faithful m p.source /\ shape p)
          (ensures m.number p.source.id == operation m p.source) = ()
let lemma_mode (m:interpretation) (n:node)
  : Lemma (requires faithful m n /\ mode_literal n)
          (ensures m.mode n.id == U.v n.mode) = ()
let lemma_operation (m:interpretation) (n:node)
  : Lemma (requires faithful m n /\ 922 <= U.v n.op /\ U.v n.op <= 929)
          (ensures m.number n.id == operation m n) = ()
let lemma_negated (m:interpretation) (n:node)
  : Lemma (requires faithful m n /\ n.op=905ul)
          (ensures m.number n.id == V.neg (m.number n.arg0)) = ()
let lemma_binary_subtraction (m:interpretation) (sort:U.t) (rm:int) (x y:V.value)
  : Lemma (binary_value m 923ul sort rm x y ==
           binary_value m 922ul sort rm x (V.neg y)) = ()
#pop-options

#push-options "--using_facts_from '* -Z3.Arena.FloatingPoint.Arithmetic.classify -Z3.Arena.FloatingPoint.Arithmetic.faithful -Z3.Arena.FloatingPoint.Arithmetic.faithful_packet -Z3.Arena.FloatingPoint.Arithmetic.add_value -Z3.Arena.FloatingPoint.Arithmetic.mul_value -Z3.Arena.FloatingPoint.Arithmetic.div_value -Z3.Arena.FloatingPoint.Arithmetic.rem_value -Z3.Arena.FloatingPoint.Arithmetic.unary_value -Z3.Arena.FloatingPoint.Arithmetic.fma_value'"
let lemma_constants (m:interpretation) (p:request)
  : Lemma (requires shape p /\ constants p /\ faithful_packet m p)
          (ensures m.number p.source.id == m.number p.target.id) =
  lemma_packet m p;
  lemma_source m p;
  lemma_literal m p.a;
  lemma_literal m p.target;
  if p.source.op=929ul then (
    lemma_literal m p.b;
    lemma_binary_code m p.source.op p.source.sort 0ul (special p.a) (special p.b))
  else (
    lemma_mode m p.rm;
    if p.source.op=927ul || p.source.op=928ul then
      lemma_unary_code
        (m.finite_unary p.source.op p.source.sort (m.mode p.rm.id) (m.number p.a.id))
        p.source.op (special p.a)
    else (
      lemma_literal m p.b;
      if p.source.op=926ul then (
        lemma_literal m p.c;
        lemma_fma_code m p.source.sort p.rm.mode (special p.a) (special p.b) (special p.c))
      else lemma_binary_code m p.source.op p.source.sort p.rm.mode (special p.a) (special p.b)))
#pop-options

#push-options "--using_facts_from '* -Z3.Arena.FloatingPoint.Arithmetic.classify -Z3.Arena.FloatingPoint.Arithmetic.constants -Z3.Arena.FloatingPoint.Arithmetic.result_code -Z3.Arena.FloatingPoint.Arithmetic.add_value -Z3.Arena.FloatingPoint.Arithmetic.mul_value -Z3.Arena.FloatingPoint.Arithmetic.div_value -Z3.Arena.FloatingPoint.Arithmetic.rem_value -Z3.Arena.FloatingPoint.Arithmetic.faithful -Z3.Arena.FloatingPoint.Arithmetic.faithful_packet'"
let lemma_subtraction (m:interpretation) (p:request)
  : Lemma (requires shape p /\ subtraction p /\ faithful_packet m p)
          (ensures m.number p.source.id == m.number p.target.id) =
  lemma_packet m p;
  lemma_source m p;
  lemma_operation m p.target;
  lemma_negated m p.negative;
  lemma_binary_subtraction m p.source.sort (m.mode p.rm.id)
    (m.number p.a.id) (m.number p.b.id)
let lemma_nan_fma (m:interpretation) (p:request)
  : Lemma (requires shape p /\ nan_fma p /\ faithful_packet m p)
          (ensures m.number p.source.id == m.number p.target.id) =
  lemma_packet m p;
  lemma_source m p;
  lemma_literal m p.target;
  if special p.a=1ul then lemma_literal m p.a
  else if special p.b=1ul then lemma_literal m p.b
  else lemma_literal m p.c
#pop-options

#push-options "--fuel 0 --ifuel 0 --using_facts_from '* -Z3.Arena.FloatingPoint.Arithmetic.classify -Z3.Arena.FloatingPoint.Arithmetic.constants -Z3.Arena.FloatingPoint.Arithmetic.shape -Z3.Arena.FloatingPoint.Arithmetic.faithful -Z3.Arena.FloatingPoint.Arithmetic.faithful_packet'"
let lemma_applicable m p rule =
  if rule=p.source.op && constants p then lemma_constants m p
  else if rule=930ul then lemma_subtraction m p
  else lemma_nan_fma m p
#pop-options
