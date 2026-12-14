module Z3.Arena.FiniteSet.Rewriter

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module F = Z3.FiniteSet.Semantics
module C = FStar.FiniteSet.Base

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
