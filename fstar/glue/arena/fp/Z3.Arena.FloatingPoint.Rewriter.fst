module Z3.Arena.FloatingPoint.Rewriter

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --using_facts_from '* -Z3.Arena.FloatingPoint.Rewriter.classify'"

module U = FStar.UInt32
module V = Z3.FloatingPoint.Value

let lemma_special_range (n:node)
  : Lemma (special n <> 0ul ==> 1 <= U.v (special n) /\ U.v (special n) <= 5) = ()

let lemma_unary_codes (a:U.t)
  : Lemma (requires 1 <= U.v a /\ U.v a <= 5)
          (ensures negative a<>0ul /\ absolute a<>0ul /\
            decode (negative a) == V.neg (decode a) /\
            decode (absolute a) == V.absolute (decode a)) =
  if a=1ul then () else if a=2ul then () else if a=3ul then () else if a=4ul then () else ()

let lemma_order_codes (a b:U.t)
  : Lemma (requires 1 <= U.v a /\ U.v a <= 5 /\ 1 <= U.v b /\ U.v b <= 5)
          (ensures less a b == V.less (decode a) (decode b) /\
            ieee_equal a b == V.ieee_equal (decode a) (decode b) /\
            (decode a=decode b) == (a=b)) =
  if a = 1ul then (
    if b = 1ul then () else if b = 2ul then () else if b = 3ul then ()
    else if b = 4ul then () else ())
  else if a = 2ul then (
    if b = 1ul then () else if b = 2ul then () else if b = 3ul then ()
    else if b = 4ul then () else ())
  else if a = 3ul then (
    if b = 1ul then () else if b = 2ul then () else if b = 3ul then ()
    else if b = 4ul then () else ())
  else if a = 4ul then (
    if b = 1ul then () else if b = 2ul then () else if b = 3ul then ()
    else if b = 4ul then () else ())
  else (
    if b = 1ul then () else if b = 2ul then () else if b = 3ul then ()
    else if b = 4ul then () else ())

let lemma_comparison_codes (op a b:U.t)
  : Lemma (requires 1 <= U.v a /\ U.v a <= 5 /\ 1 <= U.v b /\ U.v b <= 5 /\
                    907 <= U.v op /\ U.v op <= 911)
          (ensures comparison op a b == V.comparison (U.v op) (decode a) (decode b)) =
  lemma_order_codes a b;
  lemma_order_codes b a;
  if op=907ul then () else if op=908ul then () else if op=909ul then ()
  else if op=910ul then () else ()

let lemma_predicate_codes (op a:U.t)
  : Lemma (requires 1 <= U.v a /\ U.v a <= 5 /\ 912 <= U.v op /\ U.v op <= 918)
          (ensures predicate op a == V.predicate (U.v op) (decode a)) =
  if a=1ul then () else if a=2ul then () else if a=3ul then () else if a=4ul then () else ()

#push-options "--fuel 0 --ifuel 0 --using_facts_from '* -Z3.Arena.FloatingPoint.Rewriter.classify -Z3.Arena.FloatingPoint.Rewriter.applicable -Z3.Arena.FloatingPoint.Rewriter.faithful -Z3.Arena.FloatingPoint.Rewriter.faithful_packet'"
let lemma_codes (op a b:U.t)
  : Lemma (requires 1 <= U.v a /\ U.v a <= 5 /\ 1 <= U.v b /\ U.v b <= 5)
          (ensures negative a<>0ul /\ absolute a<>0ul /\
            decode (negative a) == V.neg (decode a) /\
            decode (absolute a) == V.absolute (decode a) /\
            (decode a=decode b) == (a=b) /\
            (907 <= U.v op /\ U.v op <= 911 ==>
              comparison op a b == V.comparison (U.v op) (decode a) (decode b)) /\
            (912 <= U.v op /\ U.v op <= 918 ==>
              predicate op a == V.predicate (U.v op) (decode a))) =
  lemma_unary_codes a;
  lemma_order_codes a b;
  if 907 <= U.v op && U.v op <= 911 then lemma_comparison_codes op a b else ();
  if 912 <= U.v op && U.v op <= 918 then lemma_predicate_codes op a else ()
#pop-options

let lemma_rule_range (p:request) (r:U.t)
  : Lemma (requires applicable p r)
          (ensures r=1ul \/ r=2ul \/ r=3ul \/ r=4ul \/ r=5ul \/ r=6ul \/ r=7ul \/
                   r=8ul \/ r=9ul \/ r=10ul \/ r=11ul \/ r=12ul \/ r=13ul) = ()

#push-options "--using_facts_from '* -Z3.Arena.FloatingPoint.Rewriter.special -Z3.Arena.FloatingPoint.Rewriter.boolean -Z3.Arena.FloatingPoint.Rewriter.comparison -Z3.Arena.FloatingPoint.Rewriter.predicate'"
let lemma_shape_neg (p:request)
  : Lemma (requires applicable p 1ul)
          (ensures p.source.arg0=p.a.id /\ p.source.kind=1ul /\ p.source.op=905ul /\
            special p.a<>0ul /\ special p.target=negative (special p.a)) = ()
let lemma_shape_abs (p:request)
  : Lemma (requires applicable p 2ul)
          (ensures p.source.arg0=p.a.id /\ p.source.kind=1ul /\ p.source.op=906ul /\
            special p.a<>0ul /\ special p.target=absolute (special p.a)) = ()
let lemma_shape_neg_twice (p:request)
  : Lemma (requires applicable p 3ul)
          (ensures p.source.arg0=p.a.id /\ p.source.kind=1ul /\ p.source.op=905ul /\
            p.a.op=905ul /\ p.a.arg0=p.inner.id /\ p.target.id=p.inner.id) = ()
let lemma_shape_abs_twice (p:request)
  : Lemma (requires applicable p 4ul)
          (ensures p.source.arg0=p.a.id /\ p.source.kind=1ul /\ p.source.op=906ul /\
            p.a.op=906ul /\ p.a.arg0=p.inner.id /\ p.target.id=p.a.id) = ()
let lemma_shape_comparison (p:request)
  : Lemma (requires applicable p 5ul)
          (ensures p.source.arg0=p.a.id /\ p.source.arg1=p.b.id /\ p.source.kind=3ul /\
            907 <= U.v p.source.op /\ U.v p.source.op <= 911 /\
            special p.a<>0ul /\ special p.b<>0ul /\
            boolean p.target (comparison p.source.op (special p.a) (special p.b))) = ()
let lemma_shape_nan_order (p:request)
  : Lemma (requires applicable p 6ul)
          (ensures p.source.arg0=p.a.id /\ p.source.arg1=p.b.id /\ p.source.kind=3ul /\
            907 <= U.v p.source.op /\ U.v p.source.op <= 911 /\
            (special p.a=1ul \/ special p.b=1ul) /\ boolean p.target false) = ()
let lemma_shape_nan_eq (p:request)
  : Lemma (requires applicable p 7ul)
          (ensures p.source.arg0=p.a.id /\ p.source.arg1=p.b.id /\ p.source.kind=3ul /\
            907 <= U.v p.source.op /\ U.v p.source.op <= 911 /\
            (special p.a=1ul \/ special p.b=1ul) /\ boolean p.target false) = ()
let lemma_shape_self (p:request)
  : Lemma (requires applicable p 8ul)
          (ensures p.source.arg0=p.a.id /\ p.source.arg1=p.b.id /\ p.source.kind=3ul /\
            907 <= U.v p.source.op /\ U.v p.source.op <= 911 /\ p.a.id=p.b.id /\
            (p.source.op=907ul \/ p.source.op=909ul) /\ boolean p.target false) = ()
let lemma_shape_predicate (p:request)
  : Lemma (requires applicable p 9ul)
          (ensures p.source.arg0=p.a.id /\ p.source.kind=3ul /\ special p.a<>0ul /\
            912 <= U.v p.source.op /\ U.v p.source.op <= 918 /\
            boolean p.target (predicate p.source.op (special p.a))) = ()
let lemma_shape_smt_eq (p:request)
  : Lemma (requires applicable p 10ul)
          (ensures p.source.arg0=p.a.id /\ p.source.arg1=p.b.id /\ p.source.kind=3ul /\
            p.source.op=7ul /\ p.source.domain_kind=1ul /\ special p.a<>0ul /\ special p.b<>0ul /\
            boolean p.target (special p.a=special p.b)) = ()
let lemma_shape_rm_eq (p:request)
  : Lemma (requires applicable p 11ul)
          (ensures p.source.arg0=p.a.id /\ p.source.arg1=p.b.id /\ p.source.kind=3ul /\
            p.source.op=7ul /\ p.source.domain_kind=2ul /\ rounding p.a /\ rounding p.b /\
            boolean p.target (p.a.mode=p.b.mode)) = ()
let lemma_shape_minmax (p:request)
  : Lemma (requires applicable p 12ul)
          (ensures p.source.arg0=p.a.id /\ p.source.arg1=p.b.id /\ p.source.kind=1ul /\
            (p.source.op=919ul \/ p.source.op=920ul) /\
            ((special p.a=1ul /\ p.target.id=p.b.id) \/ (special p.b=1ul /\ p.target.id=p.a.id))) = ()
let lemma_shape_swap (p:request)
  : Lemma (requires applicable p 13ul)
          (ensures p.source.arg0=p.a.id /\ p.source.arg1=p.b.id /\ p.source.kind=3ul /\
            p.target.arg0=p.b.id /\ p.target.arg1=p.a.id /\
            907 <= U.v p.source.op /\ U.v p.source.op <= 911 /\
            907 <= U.v p.target.op /\ U.v p.target.op <= 911 /\
            ((p.source.op=909ul /\ p.target.op=907ul) \/ (p.source.op=910ul /\ p.target.op=908ul))) = ()

#pop-options

let lemma_packet (m:interpretation) (p:request)
  : Lemma (requires faithful_packet m p)
          (ensures faithful m p.source /\ faithful m p.a /\ faithful m p.b /\
                   faithful m p.inner /\ faithful m p.target) = ()

let lemma_special_value (m:interpretation) (n:node)
  : Lemma (requires faithful m n /\ special n<>0ul)
          (ensures m.number n.id == decode (special n)) = ()

let lemma_unary_value (m:interpretation) (n:node)
  : Lemma (requires faithful m n /\ (n.op=905ul \/ n.op=906ul))
          (ensures m.number n.id ==
            (if n.op=905ul then V.neg (m.number n.arg0) else V.absolute (m.number n.arg0))) = ()

let lemma_boolean_value (m:interpretation) (n:node) (v:bool)
  : Lemma (requires faithful m n /\ boolean n v) (ensures m.truth n.id == v) =
  if v then () else ()

let lemma_comparison_value (m:interpretation) (n:node)
  : Lemma (requires faithful m n /\ 907 <= U.v n.op /\ U.v n.op <= 911)
          (ensures m.truth n.id == V.comparison (U.v n.op) (m.number n.arg0) (m.number n.arg1)) = ()

let lemma_predicate_value (m:interpretation) (n:node)
  : Lemma (requires faithful m n /\ 912 <= U.v n.op /\ U.v n.op <= 918)
          (ensures m.truth n.id == V.predicate (U.v n.op) (m.number n.arg0)) = ()

let lemma_equality_value (m:interpretation) (n:node)
  : Lemma (requires faithful m n /\ n.op=7ul /\ (n.domain_kind=1ul \/ n.domain_kind=2ul))
          (ensures m.truth n.id == (if n.domain_kind=1ul
             then m.number n.arg0=m.number n.arg1 else m.mode n.arg0=m.mode n.arg1)) = ()

let lemma_mode_value (m:interpretation) (n:node)
  : Lemma (requires faithful m n /\ rounding n) (ensures m.mode n.id == U.v n.mode) = ()

let lemma_mode_equality (a b:U.t) : Lemma ((U.v a=U.v b) == (a=b)) = ()

let lemma_minmax_value (m:interpretation) (n:node)
  : Lemma (requires faithful m n /\ (n.op=919ul \/ n.op=920ul))
          (ensures m.number n.id ==
            minimum_choice (m.number n.arg0) (m.number n.arg1) (m.number n.id)) = ()

let lemma_minmax_nan (x y fallback:V.value)
  : Lemma ((x==V.NaN ==> minimum_choice x y fallback == y) /\
           (y==V.NaN ==> minimum_choice x y fallback == x)) = ()

let lemma_nan_decode () : Lemma (decode 1ul == V.NaN) = ()

let lemma_self_comparison (op:U.t) (x:V.value)
  : Lemma (requires op=907ul \/ op=909ul)
          (ensures V.comparison (U.v op) x x == false) =
  V.lemma_less_self x

let lemma_swapped_comparison (op other:U.t) (x y:V.value)
  : Lemma (requires (op=909ul /\ other=907ul) \/ (op=910ul /\ other=908ul))
          (ensures V.comparison (U.v op) x y == V.comparison (U.v other) y x) = ()

let lemma_float_equivalent (m:interpretation) (p:request)
  : Lemma (requires p.source.kind=1ul /\ m.number p.source.id == m.number p.target.id)
          (ensures equivalent m p) = ()

let lemma_bool_equivalent (m:interpretation) (p:request)
  : Lemma (requires p.source.kind=3ul /\ m.truth p.source.id == m.truth p.target.id)
          (ensures equivalent m p) = ()

#push-options "--fuel 0 --ifuel 0 --using_facts_from '* -Z3.Arena.FloatingPoint.Rewriter.classify -Z3.Arena.FloatingPoint.Rewriter.applicable -Z3.Arena.FloatingPoint.Rewriter.faithful -Z3.Arena.FloatingPoint.Rewriter.faithful_packet'"
let lemma_applicable m p rule =
  lemma_rule_range p rule;
  lemma_packet m p;
  if rule=1ul || rule=2ul then (
    if rule=1ul then lemma_shape_neg p else lemma_shape_abs p;
    lemma_special_range p.a;
    lemma_codes p.source.op (special p.a) (special p.a);
    lemma_special_value m p.a;
    lemma_special_value m p.target;
    lemma_unary_value m p.source;
    lemma_float_equivalent m p)
  else if rule=3ul || rule=4ul then (
    if rule=3ul then lemma_shape_neg_twice p else lemma_shape_abs_twice p;
    lemma_unary_value m p.source;
    lemma_unary_value m p.a;
    if rule=3ul then V.lemma_neg_twice (m.number p.inner.id)
    else V.lemma_absolute_twice (m.number p.inner.id);
    lemma_float_equivalent m p)
  else if rule=5ul || rule=10ul then (
    if rule=5ul then lemma_shape_comparison p else lemma_shape_smt_eq p;
    lemma_special_range p.a;
    lemma_special_range p.b;
    lemma_codes p.source.op (special p.a) (special p.b);
    lemma_special_value m p.a;
    lemma_special_value m p.b;
    if rule=5ul then (
      lemma_comparison_value m p.source;
      lemma_boolean_value m p.target (comparison p.source.op (special p.a) (special p.b)))
    else (
      lemma_equality_value m p.source;
      lemma_boolean_value m p.target (special p.a=special p.b));
    lemma_bool_equivalent m p)
  else if rule=6ul || rule=7ul then (
    if rule=6ul then lemma_shape_nan_order p else lemma_shape_nan_eq p;
    lemma_comparison_value m p.source;
    lemma_boolean_value m p.target false;
    lemma_nan_decode ();
    if special p.a=1ul then (
      lemma_special_value m p.a;
      V.lemma_nan_comparison (U.v p.source.op) (m.number p.b.id))
    else (
      lemma_special_value m p.b;
      V.lemma_nan_comparison (U.v p.source.op) (m.number p.a.id));
    lemma_bool_equivalent m p)
  else if rule=8ul then (
    lemma_shape_self p;
    lemma_comparison_value m p.source;
    lemma_boolean_value m p.target false;
    lemma_self_comparison p.source.op (m.number p.a.id);
    lemma_bool_equivalent m p)
  else if rule=9ul then (
    lemma_shape_predicate p;
    lemma_special_range p.a;
    lemma_codes p.source.op (special p.a) (special p.a);
    lemma_special_value m p.a;
    lemma_predicate_value m p.source;
    lemma_boolean_value m p.target (predicate p.source.op (special p.a));
    lemma_bool_equivalent m p)
  else if rule=11ul then (
    lemma_shape_rm_eq p;
    lemma_mode_value m p.a;
    lemma_mode_value m p.b;
    lemma_mode_equality p.a.mode p.b.mode;
    lemma_equality_value m p.source;
    lemma_boolean_value m p.target (p.a.mode=p.b.mode);
    lemma_bool_equivalent m p)
  else if rule=12ul then (
    lemma_shape_minmax p;
    lemma_nan_decode ();
    lemma_minmax_value m p.source;
    if special p.a=1ul && p.target.id=p.b.id
    then lemma_special_value m p.a else lemma_special_value m p.b;
    lemma_minmax_nan (m.number p.a.id) (m.number p.b.id) (m.number p.source.id);
    lemma_float_equivalent m p)
  else (
    lemma_shape_swap p;
    lemma_comparison_value m p.source;
    lemma_comparison_value m p.target;
    lemma_swapped_comparison p.source.op p.target.op (m.number p.a.id) (m.number p.b.id);
    lemma_bool_equivalent m p)
#pop-options
