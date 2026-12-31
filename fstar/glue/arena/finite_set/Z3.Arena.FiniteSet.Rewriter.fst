module Z3.Arena.FiniteSet.Rewriter

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module F = Z3.FiniteSet.Semantics
module C = FStar.FiniteSet.Base
module I = FStar.Int32
module E = Z3.FiniteSet.EqualityDispatch

let lemma_set_sound (#a:Type0) (p:request) (r:plan) (v:U.t -> a -> GTot bool)
                    (eq:a -> a -> GTot bool) (element:U.t -> GTot a) (x:a)
  : Lemma (requires checked p r /\ p.source.sort_tag = 7ul /\ faithful p v eq element)
          (ensures source_set p v x = target_set r v x) = ()

let lemma_subset_sound (#a:Type0) (p:request) (r:plan) (v:U.t -> a -> GTot bool)
                       (eq:a -> a -> GTot bool) (element:U.t -> GTot a)
  : Lemma (requires checked p r /\ p.source.op = 125ul /\ p.source.sort_tag = 0ul /\
                    faithful p v eq element)
          (ensures (forall x. v p.left.id x ==> v p.right.id x) <==> target_subset r v) = ()

let lemma_membership_sound (#a:Type0) (p:request) (r:plan) (v:U.t -> a -> GTot bool)
                           (eq:a -> a -> GTot bool) (element:U.t -> GTot a)
  : Lemma (requires checked p r /\ p.source.op = 126ul /\ p.source.sort_tag = 0ul /\
                    faithful p v eq element)
          (ensures v p.right.id (element p.left.id) = target_membership r v eq element) = ()

let lemma_set_shape (p:extension)
  : Lemma (requires (classify_extension p = 1ul || classify_extension p = 5ul ||
                     classify_extension p = 6ul || classify_extension p = 7ul ||
                     classify_extension p = 8ul || classify_extension p = 9ul))
          (ensures set_case p (classify_extension p)) = ()

let lemma_set_case (code:U.t) (p:extension) (sets:U.t -> GTot (F.fset int))
                   (element:U.t -> GTot int) (f:int -> int) (predicate:int -> bool)
  : Lemma (requires faithful_extension p sets element /\ set_case p code)
          (ensures extension_source p sets f predicate ==
                   extension_target_for code p sets element f predicate) =
  let q = p.packet in
  if code = 1ul then
    F.lemma_intersect_ranges (element q.factor.id) (element q.atom.id)
                            (element q.right0.id) (element q.right1.id)
  else if code = 5ul then (
    if empty_set q.right then F.lemma_map_empty f
    else F.lemma_map_singleton f (element q.right0.id))
  else if code = 6ul then F.lemma_map_union f (sets q.right0.id) (sets q.right1.id)
  else if code = 7ul then F.lemma_filter_empty predicate
  else if code = 8ul then F.lemma_filter_singleton predicate (element q.right0.id)
  else if q.right.op = 122ul then F.lemma_filter_union predicate (sets q.right0.id) (sets q.right1.id)
  else if q.right.op = 123ul then F.lemma_filter_intersect predicate (sets q.right0.id) (sets q.right1.id)
  else F.lemma_filter_difference predicate (sets q.right0.id) (sets q.right1.id)

#push-options "--fuel 0 --ifuel 0"
let lemma_extension_set p sets element f predicate =
  lemma_set_shape p;
  lemma_set_case (classify_extension p) p sets element f predicate
#pop-options

let lemma_extension_member p sets element =
  let q = p.packet in
  F.lemma_in_range (element q.right0.id) (element q.right1.id) (element q.left.id)

let lemma_extension_equality p sets element =
  let q = p.packet in
  F.lemma_in_singleton (element q.factor.id) (element q.factor.id);
  F.lemma_in_singleton (element q.factor.id) (element q.right0.id)

let rec lemma_finite_range (lo:int) (count:nat)
  : Lemma (ensures C.cardinality (finite_range lo count) == count /\
                   (forall x. C.mem x (finite_range lo count) <==> lo <= x /\ x < lo + count))
          (decreases count) =
  C.all_finite_set_facts_lemma ();
  if count = 0 then ()
  else (
    lemma_finite_range (lo + 1) (count - 1);
    let rest = finite_range (lo + 1) (count - 1) in
    assert (not (C.mem lo rest));
    assert (C.cardinality (C.insert lo rest) == count);
    let point (x:int)
      : Lemma (C.mem x (finite_range lo count) <==> lo <= x /\ x < lo + count) = () in
    FStar.Classical.forall_intro point)

let lemma_extension_size p sets element =
  let q = p.packet in
  C.all_finite_set_facts_lemma ();
  if empty_set q.left then ()
  else if unary q.left 121ul then ()
  else (
    let lo, hi = element q.factor.id, element q.atom.id in
    lemma_finite_range lo (if lo <= hi then hi - lo + 1 else 0);
    let point (x:int)
      : Lemma (C.mem x (extension_size_model p element) <==> F.mem (sets q.left.id) x) =
      F.lemma_in_range lo hi x in
    FStar.Classical.forall_intro point)

let rec lemma_equality_valid_suffix (p:equality_packet) (i:U.t{U.v i <= 32})
  : Lemma (requires equality_valid_nodes p i)
          (ensures forall j. U.lte i j /\ U.lt j 32ul ==> equality_valid_node p j)
          (decreases (32 - U.v i)) =
  if i <> 32ul then lemma_equality_valid_suffix p (U.add i 1ul)

let lemma_equality_bound (p:equality_packet) (i index:U.t)
  : Lemma (requires equality_bound p i index)
          (ensures equality_integer p i == E.Bound (U.v index)) = ()

let lemma_equality_zero (p:equality_packet) (i:U.t)
  : Lemma (requires equality_valid_nodes p 0ul /\ equality_bound_zero p i)
          (ensures equality_integer p i == E.Bound 0) =
  if equality_bound p i 0ul then lemma_equality_bound p i 0ul
  else (
    lemma_equality_valid_suffix p 0ul;
    assert (equality_valid_node p i);
    lemma_equality_bound p (equality_get p i).left 0ul)

let lemma_equality_independent (p:equality_packet) (i:U.t)
  : Lemma (requires equality_independent p i)
          (ensures E.independent (equality_integer p i)) = ()

let lemma_equality_comparisons (p:equality_packet) (i:U.t)
  : Lemma (requires equality_valid_nodes p 0ul /\ U.lt i 32ul)
          (ensures
            (U.lt (equality_lower p i) 32ul ==>
              equality_formula p i == E.LessEqual (equality_integer p (equality_lower p i)) (E.Bound 0)) /\
            (U.lt (equality_upper p i) 32ul ==>
              equality_formula p i == E.LessEqual (E.Bound 0) (equality_integer p (equality_upper p i)))) =
  lemma_equality_valid_suffix p 0ul;
  let n = equality_get p i in
  if U.lt (equality_lower p i) 32ul then
    lemma_equality_zero p (if n.operation = 32ul then n.right else n.left);
  if U.lt (equality_upper p i) 32ul then
    lemma_equality_zero p (if n.operation = 32ul then n.left else n.right)

let lemma_equality_point (p:equality_packet) (i:U.t)
  : Lemma (requires equality_valid_nodes p 0ul /\ U.lt i 32ul /\
                    U.lt (equality_point p i) 32ul)
          (ensures E.point (equality_formula p i) == Some (equality_integer p (equality_point p i))) =
  lemma_equality_valid_suffix p 0ul;
  let n = equality_get p i in
  assert (equality_valid_node p i);
  if n.operation = 31ul then (
    if equality_bound_zero p n.left then (
      lemma_equality_zero p n.left;
      lemma_equality_independent p n.right;
      assert (equality_formula p i == E.IntegerEqual (E.Bound 0) (equality_integer p n.right)))
    else (
      lemma_equality_zero p n.right;
      lemma_equality_independent p n.left;
      assert (equality_formula p i == E.IntegerEqual (equality_integer p n.left) (E.Bound 0))))
  else (
    lemma_equality_comparisons p n.left;
    lemma_equality_comparisons p n.right;
    let a, b = equality_lower p n.left, equality_upper p n.right in
    if a = b && U.lt a 32ul then (
      lemma_equality_independent p a;
      assert (equality_formula p i ==
              E.And [E.LessEqual (equality_integer p a) (E.Bound 0);
                     E.LessEqual (E.Bound 0) (equality_integer p a)]))
    else (
      let c = equality_upper p n.left in
      lemma_equality_independent p c;
      assert (equality_formula p i ==
              E.And [E.LessEqual (E.Bound 0) (equality_integer p c);
                     E.LessEqual (equality_integer p c) (E.Bound 0)])))

let equality_ground_member (p:equality_packet) (r:equality_ground) (x:int) : GTot prop =
  (x == I.v p.value0 /\ r.member0) \/
  (x == I.v p.value1 /\ r.member1) \/
  (x == I.v p.value2 /\ r.member2)

let rec lemma_equality_ground (p:equality_packet) (m:E.model) (i:U.t)
  : Lemma (requires U.lt i 32ul /\ equality_distinct_values p /\
                    (equality_evaluate_ground p i).supported)
          (ensures forall x. F.mem (E.meaning_set m [] (equality_set p i)) x <==>
                             equality_ground_member p (equality_evaluate_ground p i) x)
          (decreases (U.v i)) =
  let n = equality_get p i in
  if n.operation = 12ul || n.operation = 13ul || n.operation = 14ul then (
    lemma_equality_ground p m n.left;
    lemma_equality_ground p m n.right)

let lemma_equality_classification (p:equality_packet)
  : Lemma (requires (classify_equality p).kind <> 0ul)
          (ensures U.lt p.source 32ul /\ U.lt p.target 32ul /\
                   equality_valid_nodes p 0ul /\
                   classify_equality p == equality_candidate p) = ()

let lemma_equality_ground_pair (p:equality_packet) (m:E.model)
  : Lemma (requires (classify_equality p).kind = 2ul || (classify_equality p).kind = 3ul)
          (ensures E.meaning m [] (equality_source p) <==>
                   E.meaning m [] (equality_target p (classify_equality p))) =
  lemma_equality_classification p;
  lemma_equality_ground p m p.source;
  lemma_equality_ground p m p.target;
  F.lemma_set_extensionality (E.meaning_set m [] (equality_set p p.source))
                            (E.meaning_set m [] (equality_set p p.target))

let lemma_equality_reduce_point (q:E.formula) (s:E.set_term) (x:E.integer)
  : Lemma (requires E.point q == Some x /\ s <> E.Empty)
          (ensures E.reduce (E.SetEqual (E.Filter q s) E.Empty) ==
                   Some (E.Not (E.Member x s))) =
  match q with
  | E.IntegerEqual _ _ -> ()
  | E.And _ -> ()
  | _ -> ()

let lemma_equality_set_shape (p:equality_packet) (i:U.t)
  : Lemma (requires equality_valid_nodes p 0ul /\ U.lt i 32ul /\
                    equality_set_carrier (equality_get p i).carrier)
          (ensures equality_set p i == E.Empty <==> (equality_get p i).operation = 10ul) =
  lemma_equality_valid_suffix p 0ul;
  assert (equality_valid_node p i);
  let n = equality_get p i in
  if n.operation = 15ul then assert (equality_valid_node p n.left)

let lemma_equality_filter_empty (p:equality_packet)
  : Lemma (requires (classify_equality p).kind = 6ul ||
                    (classify_equality p).kind = 7ul ||
                    (classify_equality p).kind = 8ul)
          (ensures (
            let a = equality_get p p.source in
            let body = (equality_get p a.left).left in
            U.lt body 32ul /\
            equality_source p ==
              E.SetEqual (E.Filter (equality_formula p body) (equality_set p a.right)) E.Empty /\
            (classify_equality p).domain = a.right)) =
  lemma_equality_classification p;
  lemma_equality_valid_suffix p 0ul;
  let a = equality_get p p.source in
  assert (equality_valid_node p p.source);
  assert (equality_valid_node p a.left);
  assert (equality_valid_node p p.target);
  assert (equality_set p p.target == E.Empty);
  assert (equality_set p p.source ==
          E.Filter (equality_formula p (equality_get p a.left).left) (equality_set p a.right))

let lemma_equality_point_lowering (p:equality_packet)
  : Lemma (requires (classify_equality p).kind = 6ul ||
                    (classify_equality p).kind = 7ul)
          (ensures E.reduce (equality_source p) ==
                   Some (equality_target p (classify_equality p))) =
  lemma_equality_filter_empty p;
  let a = equality_get p p.source in
  let body = (equality_get p a.left).left in
  lemma_equality_valid_suffix p 0ul;
  assert (equality_valid_node p p.source);
  lemma_equality_set_shape p a.right;
  assert ((equality_get p a.right).operation <> 10ul);
  assert ((classify_equality p).operand = equality_point p body);
  lemma_equality_point p body;
  lemma_equality_reduce_point (equality_formula p body) (equality_set p a.right)
                             (equality_integer p (equality_point p body))

let lemma_equality_maximum_lowering (p:equality_packet)
  : Lemma (requires (classify_equality p).kind = 8ul)
          (ensures E.reduce (equality_source p) ==
                   Some (equality_target p (classify_equality p))) =
  lemma_equality_filter_empty p;
  lemma_equality_valid_suffix p 0ul;
  let a = equality_get p p.source in
  let body_id = (equality_get p a.left).left in
  let body = equality_get p body_id in
  let inner = equality_get p body.left in
  let comparison_id = (equality_get p inner.left).left in
  let comparison = equality_get p comparison_id in
  assert (equality_maximum p body_id a.right);
  assert (equality_valid_node p body_id);
  assert (equality_valid_node p body.left);
  assert (equality_valid_node p inner.left);
  assert (equality_valid_node p comparison_id);
  assert (equality_valid_node p a.right);
  lemma_equality_bound p comparison.left 0ul;
  lemma_equality_bound p comparison.right 1ul;
  assert (equality_formula p comparison_id == E.LessEqual (E.Bound 0) (E.Bound 1));
  let domain = E.SetAtom (equality_key p a.right) in
  assert (equality_set p a.right == domain);
  assert (equality_set p body.left ==
          E.Filter (E.LessEqual (E.Bound 0) (E.Bound 1)) domain);
  assert (equality_formula p body_id ==
          E.SetEqual (E.Filter (E.LessEqual (E.Bound 0) (E.Bound 1)) domain) domain)

let lemma_equality_simple_lowering (p:equality_packet)
  : Lemma (requires (classify_equality p).kind <> 0ul /\
                    (classify_equality p).kind <> 2ul /\
                    (classify_equality p).kind <> 3ul /\
                    (classify_equality p).kind <> 6ul /\
                    (classify_equality p).kind <> 7ul /\
                    (classify_equality p).kind <> 8ul)
          (ensures E.reduce (equality_source p) ==
                   Some (equality_target p (classify_equality p))) =
  lemma_equality_classification p;
  lemma_equality_valid_suffix p 0ul;
  assert (equality_valid_node p p.source);
  assert (equality_valid_node p p.target);
  let r = classify_equality p in
  if r.kind = 1ul then ()
  else (
    let a = equality_get p p.source in
    assert (equality_valid_node p a.left);
    let body_id = (equality_get p a.left).left in
    assert (equality_valid_node p body_id);
    if r.kind = 4ul then ()
    else if r.kind = 5ul then ()
    else (
      assert (equality_valid_node p (equality_get p body_id).left);
      if r.kind = 9ul then () else ()))

#push-options "--fuel 0 --ifuel 0"
let lemma_equality_lowering (p:equality_packet)
  : Lemma (requires (classify_equality p).kind <> 0ul /\
                    (classify_equality p).kind <> 2ul /\
                    (classify_equality p).kind <> 3ul)
          (ensures E.reduce (equality_source p) ==
                   Some (equality_target p (classify_equality p))) =
  let r = classify_equality p in
  if r.kind = 6ul || r.kind = 7ul then lemma_equality_point_lowering p
  else if r.kind = 8ul then lemma_equality_maximum_lowering p
  else lemma_equality_simple_lowering p

let lemma_equality (p:equality_packet) (m:E.model)
  : Lemma (requires (classify_equality p).kind <> 0ul)
          (ensures E.meaning m [] (equality_source p) <==>
                   E.meaning m [] (equality_target p (classify_equality p))) =
  let r = classify_equality p in
  if r.kind = 2ul || r.kind = 3ul then (
    lemma_equality_ground_pair p m)
  else (
    lemma_equality_lowering p;
    E.lemma_reduce m [] (equality_source p) (equality_target p r))
#pop-options
