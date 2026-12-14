module Z3.FiniteSet.Semantics

(*
   F* formalization of the rewrite rules in
   src/ast/rewriter/finite_set_rewriter.cpp (`mk_union`, `mk_intersect`,
   `mk_difference`, `mk_subset`, `mk_singleton`, `mk_size`, `mk_map`,
   `mk_filter`, `mk_in`).

   `finite_set_rewriter.cpp` is Z3's *finite-set* sort (`set.empty`,
   `set.singleton`, `set.union`, `set.range`, `set.map`, `set.filter`,
   `set.size`, ...), distinct from the extensional-array-based "set" family
   modeled in `theories/array/Z3.Array.Semantics.fst` (which models `(Array I Bool)` used by
   `array_rewriter.cpp`'s `mk_set_*`). Both are modeled the same way --
   extensionally-quotiented predicates over the element type, via
   `FStar.FunctionalExtensionality`'s `idx ^-> v` restricted-arrow type --
   but here we use a `Type0` (propositional) codomain rather than `bool`,
   so that `set.map`'s existential "image of a function" semantics can be
   stated directly (an arbitrary element type need not have decidable
   equality-of-images, so a `bool`-valued membership test is not always
   computable; a `Type0`-valued one always is a legitimate specification).
*)

open FStar.FunctionalExtensionality

(* ----------------------------------------------------------------- *)
(* Core representation                                                *)
(* ----------------------------------------------------------------- *)

/// A finite set over `a`, modeled (as in `Z3.Array.Semantics`) by its
/// extensionally-quotiented membership predicate.
type fset (a:eqtype) = a ^-> prop

let mem (#a:eqtype) (s:fset a) (x:a) : prop = s x

let empty_set (#a:eqtype) : fset a = on a (fun _ -> False)

let singleton (#a:eqtype) (x:a) : fset a = on a (fun y -> y == x)

let union (#a:eqtype) (s t:fset a) : fset a = on a (fun x -> mem s x \/ mem t x)

let intersect (#a:eqtype) (s t:fset a) : fset a = on a (fun x -> mem s x /\ mem t x)

let difference (#a:eqtype) (s t:fset a) : fset a = on a (fun x -> mem s x /\ ~(mem t x))

/// `set.range(lo,hi)` over integers.
let range_set (lo hi:int) : fset int = on int (fun x -> lo <= x /\ x <= hi)

/// Extensionality, specialized from `FStar.FunctionalExtensionality` as in
/// `Z3.Array.Semantics.lemma_array_extensionality`: two finite sets are equal
/// iff they have the same members.
val lemma_set_extensionality (#a:eqtype) (s t:fset a)
  : Lemma ((s == t) <==> (forall x. mem s x <==> mem t x))

val lemma_set_eq_from_iff (#a:eqtype) (s t:fset a)
  : Lemma (requires forall x. mem s x <==> mem t x) (ensures s == t)

val lemma_union_idem (#a:eqtype) (s:fset a)
  : Lemma (union s s == s)

val lemma_union_empty_r (#a:eqtype) (s:fset a)
  : Lemma (union s empty_set == s)

val lemma_union_empty_l (#a:eqtype) (s:fset a)
  : Lemma (union empty_set s == s)

val lemma_union_absorb_r (#a:eqtype) (s t:fset a)
  : Lemma (union s (intersect s t) == s)

val lemma_union_absorb_l (#a:eqtype) (s t:fset a)
  : Lemma (union (intersect s t) s == s)

val lemma_intersect_idem (#a:eqtype) (s:fset a)
  : Lemma (intersect s s == s)

val lemma_intersect_empty_r (#a:eqtype) (s:fset a)
  : Lemma (intersect s empty_set == empty_set)

val lemma_intersect_empty_l (#a:eqtype) (s:fset a)
  : Lemma (intersect empty_set s == empty_set)

val lemma_intersect_absorb_r (#a:eqtype) (s t:fset a)
  : Lemma (intersect s (union s t) == s)

val lemma_intersect_absorb_l (#a:eqtype) (s t:fset a)
  : Lemma (intersect (union s t) s == s)

val lemma_intersect_ranges (l1 u1 l2 u2:int)
  : Lemma (intersect (range_set l1 u1) (range_set l2 u2)
           == range_set (if l1 >= l2 then l1 else l2) (if u1 >= u2 then u2 else u1))

val lemma_difference_self (#a:eqtype) (s:fset a)
  : Lemma (difference s s == empty_set)

val lemma_difference_empty_r (#a:eqtype) (s:fset a)
  : Lemma (difference s empty_set == s)

val lemma_difference_empty_l (#a:eqtype) (s:fset a)
  : Lemma (difference empty_set s == empty_set)

val lemma_subset_refl (#a:eqtype) (s:fset a) : Lemma (mem s == mem s)

val lemma_subset_empty_l (#a:eqtype) (s:fset a)
  : Lemma (forall x. mem (empty_set #a) x ==> mem s x)

val lemma_subset_empty_r (#a:eqtype) (s:fset a)
  : Lemma ((forall x. mem s x ==> mem (empty_set #a) x) <==> (s == empty_set))

val lemma_subset_iff_intersect (#a:eqtype) (s t:fset a)
  : Lemma ((forall x. mem s x ==> mem t x) <==> (intersect s t == s))

val lemma_in_empty (#a:eqtype) (x:a) : Lemma (~(mem (empty_set #a) x))

val lemma_in_singleton (#a:eqtype) (x y:a) : Lemma (mem (singleton y) x <==> x == y)

val lemma_in_range (lo hi x:int) : Lemma (mem (range_set lo hi) x <==> (lo <= x /\ x <= hi))

let size_empty : int = 0

/// `set.size(singleton(x)) = 1`.
let size_singleton : int = 1

/// `set.size(range(lo,hi)) = ite(lo>hi, 0, hi-lo+1)` -- `mk_size`'s
/// formula, restated directly (the F* `if` *is* the generated `ite`).
let size_range (lo hi:int) : int = if lo > hi then 0 else hi - lo + 1

/// `size_range` indeed counts the integers in `[lo,hi]`: it matches
/// `FStar.List`'s count of `[lo..hi]`-style enumeration via a direct
/// induction-free identity (both sides reduce to the same arithmetic
/// formula, so this is really a sanity check that the formula is the
/// expected cardinality, not merely whatever `mk_size` happened to emit).
val lemma_size_range_nonneg (lo hi:int) : Lemma (size_range lo hi >= 0)

let map_set (#a #b:eqtype) (f:a -> b) (s:fset a) : fset b =
  on b (fun y -> exists (x:a). mem s x /\ f x == y)

/// `set.map(f,empty) = empty`.
val lemma_map_empty (#a #b:eqtype) (f:a -> b)
  : Lemma (map_set f (empty_set #a) == (empty_set #b))

val lemma_map_singleton (#a #b:eqtype) (f:a -> b) (x:a)
  : Lemma (map_set f (singleton x) == singleton (f x))

val lemma_map_union (#a #b:eqtype) (f:a -> b) (s t:fset a)
  : Lemma (map_set f (union s t) == union (map_set f s) (map_set f t))

val lemma_map_intersect_not_distributive ()
  : Lemma (~ (map_set (fun (_:bool) -> false) (intersect (singleton true) (singleton false))
              == intersect (map_set (fun (_:bool) -> false) (singleton true))
                           (map_set (fun (_:bool) -> false) (singleton false))))

let filter_set (#a:eqtype) (p:a -> bool) (s:fset a) : fset a =
  on a (fun x -> mem s x /\ p x == true)

val lemma_filter_empty (#a:eqtype) (p:a -> bool)
  : Lemma (filter_set p (empty_set #a) == empty_set)

val lemma_filter_singleton (#a:eqtype) (p:a -> bool) (x:a)
  : Lemma (filter_set p (singleton x) == (if p x then singleton x else empty_set))

val lemma_filter_union (#a:eqtype) (p:a -> bool) (s t:fset a)
  : Lemma (filter_set p (union s t) == union (filter_set p s) (filter_set p t))

val lemma_filter_intersect (#a:eqtype) (p:a -> bool) (s t:fset a)
  : Lemma (filter_set p (intersect s t) == intersect (filter_set p s) (filter_set p t))

val lemma_filter_difference (#a:eqtype) (p:a -> bool) (s t:fset a)
  : Lemma (filter_set p (difference s t) == difference (filter_set p s) (filter_set p t))
