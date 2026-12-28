module Z3.Array.Semantics

(*
   F star formalization of the rewrite rules in
   src/ast/rewriter/array_rewriter.cpp (`array_rewriter::mk_app_core`,
   `mk_store_core`, `mk_select_core`, `mk_select_same_store`,
   `mk_lambda_core`, `mk_map_core`, the `mk_set_*` family, and
   `mk_eq_core`).

   Z3 models an array sort `(Array I V)` as an *extensional* function from
   index to value: `select`/`store`/`const`/`map`/array-`lambda` are its
   function-application/update/constant/pointwise-lift/abstraction
   operations, and two arrays are equal iff they agree pointwise
   (extensionality). This is precisely what
   `FStar.FunctionalExtensionality`'s restricted-arrow type `idx ^-> v`
   provides: a function type whose `==` *is* pointwise equality (the
   `extensionality` axiom), together with `on`/`on_domain` as the
   "build a function value" (array `lambda`) operation. We therefore model
   arrays directly as `idx ^-> v` rather than building a separate
   discriminated-union/finite-map datatype, so that Z3's array
   extensionality axiom is not a lemma we have to add, but the library's
   own main axiom applied to our `select`.
*)

open FStar.FunctionalExtensionality
open FStar.List.Tot

(* ----------------------------------------------------------------- *)
(* Core representation                                                *)
(* ----------------------------------------------------------------- *)

/// An array from `idx` to `v`: a restricted (extensionally-quotiented)
/// function, matching Z3's `(Array idx v)` sort.
type arr (idx:eqtype) (v:Type) = idx ^-> v

(* Semantic arrays admit arbitrary carriers, including arrays as indices.
   Equality decisions here are ghost and never become checker computations. *)
type semantic_arr (idx v:Type0) = restricted_g_t idx (fun _ -> v)

let semantic_lambda (#idx #v:Type0) (f:idx -> GTot v) : semantic_arr idx v =
  on_dom_g idx f

let semantic_select (#idx #v:Type0) (a:semantic_arr idx v) (i:idx) : GTot v = a i

let semantic_store (#idx #v:Type0) (a:semantic_arr idx v) (i:idx) (x:v)
  : semantic_arr idx v =
  semantic_lambda (fun j ->
    if FStar.IndefiniteDescription.strong_excluded_middle (j == i) then x else a j)

val lemma_semantic_store_same (#idx #v:Type0) (a:semantic_arr idx v) (i:idx) (x:v)
  : Lemma (semantic_select (semantic_store a i x) i == x)

val lemma_semantic_store_other (#idx #v:Type0) (a:semantic_arr idx v) (i j:idx) (x:v)
  : Lemma (requires ~(i == j))
          (ensures semantic_select (semantic_store a i x) j == semantic_select a j)

val lemma_semantic_extensionality (#idx #v:Type0) (a b:semantic_arr idx v)
  : Lemma ((a == b) <==> (forall (i:idx). semantic_select a i == semantic_select b i))

let select (#idx:eqtype) (#v:Type) (a:arr idx v) (i:idx) : v = a i

/// `(store a i x)` -- functional update at `i`, matching `OP_STORE`.
let store (#idx:eqtype) (#v:Type) (a:arr idx v) (i:idx) (x:v) : arr idx v =
  on idx (fun j -> if j = i then x else a j)

/// `((as const (Array idx v)) c)` -- the constant array, matching
/// `OP_CONST_ARRAY`.
let const_arr (#idx:eqtype) (#v:Type) (c:v) : arr idx v = on idx (fun _ -> c)

/// `((_ map f) a1 a2)` -- pointwise lift of a binary function, matching
/// `OP_ARRAY_MAP`; n-ary maps are compositions of this (and the unary
/// `map1` below), which suffices to justify every map identity
/// `array_rewriter.cpp` proves (store-pushing, lambda-pushing, set
/// union/intersection/complement/difference, all of which are unary or
/// binary `f`).
let map1 (#idx:eqtype) (#v1 #v2:Type) (f:v1 -> v2) (a:arr idx v1) : arr idx v2 =
  on idx (fun i -> f (a i))

let map2 (#idx:eqtype) (#v1 #v2 #v3:Type) (f:v1 -> v2 -> v3) (a1:arr idx v1) (a2:arr idx v2) : arr idx v3 =
  on idx (fun i -> f (a1 i) (a2 i))

/// Term-level `ite` lifted to arrays (`mk_select_core`'s `select(ite c a1
/// a2, J) --> ite(c, select(a1,J), select(a2,J))` rewrite acts on an array
/// whose outermost constructor is a boolean `ite`; we model that `ite`
/// directly as an F* conditional on the two array *values*, since Z3's
/// term-level `ite` between two closed array terms denotes exactly one of
/// the two arrays depending on `c`).
let arr_ite (#idx:eqtype) (#v:Type) (c:bool) (a1 a2:arr idx v) : arr idx v = if c then a1 else a2

(* ----------------------------------------------------------------- *)
(* mk_select_core / mk_select_same_store / mk_store_core               *)
(* ----------------------------------------------------------------- *)

/// `select(store(a,I,v),I) = v` -- `mk_select_same_store`'s `l_true` case.
val lemma_select_store_same (#idx:eqtype) (#v:Type) (a:arr idx v) (i:idx) (x:v)
  : Lemma (select (store a i x) i == x)

val lemma_select_store_diff (#idx:eqtype) (#v:Type) (a:arr idx v) (i j:idx) (x:v)
  : Lemma (requires j <> i) (ensures select (store a i x) j == select a j)

val lemma_select_const (#idx:eqtype) (#v:Type) (c:v) (i:idx)
  : Lemma (select (const_arr #idx c) i == c)

val lemma_select_ite (#idx:eqtype) (#v:Type) (c:bool) (a1 a2:arr idx v) (i:idx)
  : Lemma (select (arr_ite c a1 a2) i == (if c then select a1 i else select a2 i))

val lemma_store_same_twice (#idx:eqtype) (#v:Type) (a:arr idx v) (i:idx) (x y:v)
  : Lemma (store (store a i x) i y == store a i y)

val lemma_store_commute (#idx:eqtype) (#v:Type) (a:arr idx v) (i j:idx) (x y:v)
  : Lemma (requires i <> j) (ensures store (store a i x) j y == store (store a j y) i x)

let rec apply_updates (#idx:eqtype) (#v:Type) (a:arr idx v) (us:list (idx & v)) : Tot (arr idx v) (decreases us) =
  match us with
  | [] -> a
  | (i, x) :: rest -> apply_updates (store a i x) rest

/// `apply_updates a us` is itself a well-formed (restricted) array
/// value, just like its base `a` -- needed to let the extensionality
/// axiom's SMT pattern fire on `apply_updates a us1`/`...us2` below,
/// since (unlike `store`/`const_arr`, which are literally one `on`
/// unfold away from that pattern) `apply_updates` is not syntactically
/// in `on_domain` form while `us` is an abstract list. Proved by
/// induction so each recursive call re-introduces its `a` argument as
/// a *fresh* binder (which does carry its restricted-type refinement,
/// via `lemma_on_domain_refl` below -- a `let rec`'s own parameters
/// otherwise don't expose their refinement to the SMT encoding the
/// way a plain function call's do).
val lemma_on_domain_refl (#idx:eqtype) (#v:Type) (a:arr idx v)
  : Lemma (on_domain idx a == a)

val lemma_apply_updates_restricted (#idx:eqtype) (#v:Type) (a:arr idx v) (us:list (idx & v))
  : Lemma (ensures on_domain idx (apply_updates a us) == apply_updates a us)


let rec last_match (#idx:eqtype) (#v:Type) (k:idx) (us:list (idx & v)) : option v =
  match us with
  | [] -> None
  | (i, x) :: rest ->
    (match last_match k rest with
     | Some x' -> Some x'
     | None -> if i = k then Some x else None)

/// Pointwise characterization of `apply_updates`: selecting at `k`
/// after folding `us` onto `a` gives `last_match k us`'s answer (or
/// falls back to `select a k` if no entry of `us` touches `k`). Holds
/// unconditionally -- no distinctness needed, this is simply the
/// semantics of fold-left `store`.
val lemma_select_apply_updates (#idx:eqtype) (#v:Type) (a:arr idx v) (us:list (idx & v)) (k:idx)
  : Lemma (ensures select (apply_updates a us) k ==
                   (match last_match k us with Some x -> x | None -> select a k))


let key_distinct_hyp (idx:eqtype) (v:Type) (us:list (idx & v)) =
  i:idx -> x1:v -> x2:v ->
  Lemma (requires FStar.List.Tot.memP (i, x1) us /\ FStar.List.Tot.memP (i, x2) us) (ensures x1 == x2)

/// Restrict a `key_distinct_hyp` for `(i0,x0) :: us` down to `us`
/// (dropping the head only shrinks the set of pairs the hypothesis is
/// asked about, so the same witness function works unchanged).
let restrict_key_distinct_hyp (#idx:eqtype) (#v:Type) (i0:idx) (x0:v) (us:list (idx & v))
                               (distinct: key_distinct_hyp idx v ((i0, x0) :: us))
  : key_distinct_hyp idx v us
  = fun i x1 x2 -> distinct i x1 x2

/// If `last_match k us` is defined, its value really occurs as a pair
/// in `us`. Unconditional.
val lemma_last_match_mem (#idx:eqtype) (#v:Type) (k:idx) (us:list (idx & v))
  : Lemma (ensures (match last_match k us with
                     | Some x -> FStar.List.Tot.memP (k, x) us
                     | None -> True))


val lemma_mem_last_match (#idx:eqtype) (#v:Type) (us:list (idx & v))
                              (distinct: key_distinct_hyp idx v us) (k:idx) (x:v)
  : Lemma (requires FStar.List.Tot.memP (k, x) us) (ensures last_match k us == Some x)


val lemma_last_match_eq (#idx:eqtype) (#v:Type) (us1 us2:list (idx & v))
                         (same_set: (p:(idx & v) -> Lemma (FStar.List.Tot.memP p us1 <==> FStar.List.Tot.memP p us2)))
                         (distinct1: key_distinct_hyp idx v us1)
                         (distinct2: key_distinct_hyp idx v us2)
                         (k:idx)
  : Lemma (last_match k us1 == last_match k us2)

val lemma_apply_updates_set_eq (#idx:eqtype) (#v:Type) (a:arr idx v) (us1 us2:list (idx & v))
                                (same_set: (p:(idx & v) -> Lemma (FStar.List.Tot.memP p us1 <==> FStar.List.Tot.memP p us2)))
                                (distinct1: key_distinct_hyp idx v us1)
                                (distinct2: key_distinct_hyp idx v us2)
  : Lemma (apply_updates a us1 == apply_updates a us2)

val lemma_apply_updates_append (#idx:eqtype) (#v:Type) (a:arr idx v) (us:list (idx & v)) (ik:idx) (xk:v)
  : Lemma (ensures apply_updates a (us @ [(ik, xk)]) == store (apply_updates a us) ik xk)


val lemma_store_redundant (#idx:eqtype) (#v:Type) (a:arr idx v) (i:idx)
  : Lemma (store a i (select a i) == a)

val lemma_store_const_same (#idx:eqtype) (#v:Type) (c:v) (i:idx)
  : Lemma (store (const_arr #idx c) i c == const_arr c)

val lemma_select_lambda (#idx:eqtype) (#v:Type) (f:idx -> v) (i:idx)
  : Lemma (select (on idx f) i == f i)

val lemma_lambda_eta (#idx:eqtype) (#v:Type) (a:arr idx v)
  : Lemma (on idx (fun i -> select a i) == a)

val lemma_select_map2 (#idx:eqtype) (#v1 #v2 #v3:Type) (f:v1 -> v2 -> v3) (a1:arr idx v1) (a2:arr idx v2) (i:idx)
  : Lemma (select (map2 f a1 a2) i == f (select a1 i) (select a2 i))

val lemma_select_map1 (#idx:eqtype) (#v1 #v2:Type) (f:v1 -> v2) (a:arr idx v1) (i:idx)
  : Lemma (select (map1 f a) i == f (select a i))

val lemma_map2_store
    (#idx:eqtype) (#v1 #v2 #v3:Type) (f:v1 -> v2 -> v3)
    (a1:arr idx v1) (a2:arr idx v2) (j:idx) (x1:v1) (x2:v2)
  : Lemma (map2 f (store a1 j x1) (store a2 j x2) == store (map2 f a1 a2) j (f x1 x2))

val lemma_map2_const (#idx:eqtype) (#v1 #v2 #v3:Type) (f:v1 -> v2 -> v3) (c1:v1) (c2:v2)
  : Lemma (map2 f (const_arr #idx c1) (const_arr c2) == const_arr (f c1 c2))

val lemma_map2_lambda (#idx:eqtype) (#v1 #v2 #v3:Type) (f:v1 -> v2 -> v3) (g1:idx -> v1) (g2:idx -> v2)
  : Lemma (map2 f (on idx g1) (on idx g2) == on idx (fun i -> f (g1 i) (g2 i)))

val lemma_array_extensionality (#idx:eqtype) (#v:Type) (a b:arr idx v)
  : Lemma ((a == b) <==> (forall i. select a i == select b i))

let set_t (idx:eqtype) = arr idx bool

/// `union(a,b) = map_or(a,b)` -- `mk_set_union`'s definition.
let set_union (#idx:eqtype) (a b:set_t idx) : set_t idx = map2 ( || ) a b

/// `intersect(a,b) = map_and(a,b)` -- `mk_set_intersect`'s definition.
let set_intersect (#idx:eqtype) (a b:set_t idx) : set_t idx = map2 ( && ) a b

/// `complement(a) = map_not(a)` -- `mk_set_complement`'s definition.
let set_complement (#idx:eqtype) (a:set_t idx) : set_t idx = map1 ( not ) a

/// `difference(a,b) = intersect(a, complement(b))` -- `mk_set_difference`'s
/// definition.
let set_difference (#idx:eqtype) (a b:set_t idx) : set_t idx = set_intersect a (set_complement b)

/// `subset(a,b) <=> difference(a,b) = empty` -- `mk_set_subset`'s
/// definition, proved equivalent to the expected pointwise subset relation.
val set_subset_iff
    (#idx:eqtype) (a b:set_t idx)
  : Lemma ((set_difference a b == const_arr false) <==> (forall i. select a i ==> select b i))

val lemma_set_complement_select (#idx:eqtype) (a:set_t idx) (i:idx)
  : Lemma (select (set_complement a) i == not (select a i))

val lemma_set_union_select (#idx:eqtype) (a b:set_t idx) (i:idx)
  : Lemma (select (set_union a b) i == (select a i || select b i))

val lemma_set_intersect_select (#idx:eqtype) (a b:set_t idx) (i:idx)
  : Lemma (select (set_intersect a b) i == (select a i && select b i))

val lemma_eq_const_const (#idx:eqtype) (#v:Type) (i0:idx) (c1 c2:v)
  : Lemma ((const_arr #idx c1 == const_arr c2) <==> c1 == c2)

val lemma_eq_const_lambda (#idx:eqtype) (#v:Type) (c:v) (f:idx -> v)
  : Lemma ((const_arr #idx c == on idx f) <==> (forall i. f i == c))

val lemma_eq_lambda_lambda (#idx:eqtype) (#v:Type) (f g:idx -> v)
  : Lemma ((on idx f == on idx g) <==> (forall i. f i == g i))

val lemma_store_axiom2 (#idx:eqtype) (#v:Type) (a:arr idx v) (i j:idx) (x:v)
  : Lemma (i == j \/ select (store a i x) j == select a j)

val lemma_store_axiom2_coordinate (#idx #coordinate:eqtype) (#v:Type)
                                 (project:idx -> coordinate)
                                 (a:arr idx v) (i j:idx) (x:v)
  : Lemma (requires project i <> project j)
          (ensures select (store a i x) j == select a j)

val lemma_select_congruent (#idx:eqtype) (#v:Type) (a b:arr idx v) (i:idx)
  : Lemma (requires a == b) (ensures select a i == select b i)

val lemma_extensionality_witness (#idx:eqtype) (#v:Type) (a b:arr idx v)
  : Lemma (a == b \/ (exists (k:idx). ~(select a k == select b k)))

let extensionality_index (#idx:eqtype) (#v:Type) (a b:arr idx v) (k:idx) : prop =
  ~(a == b) ==> ~(select a k == select b k)

val lemma_extensionality_index_exists (#idx:eqtype) (#v:Type)
                                     (inhabitant:idx) (a b:arr idx v)
  : Lemma (exists (k:idx). extensionality_index a b k)

val lemma_extensionality_axiom (#idx:eqtype) (#v:Type) (a b:arr idx v) (k:idx)
  : Lemma (requires extensionality_index a b k)
          (ensures a == b \/ ~(select a k == select b k))

let as_array (#idx:eqtype) (#v:Type) (f:idx -> v) : arr idx v = on idx f

val lemma_select_as_array (#idx:eqtype) (#v:Type) (f:idx -> v) (i:idx)
  : Lemma (select (as_array f) i == f i)

let rec select_arrays (#idx:eqtype) (#v:Type) (arrays:list (arr idx v)) (i:idx)
  : Tot (list v) (decreases arrays) =
  match arrays with
  | [] -> []
  | a :: rest -> select a i :: select_arrays rest i

let map_n (#idx:eqtype) (#v #w:Type) (f:list v -> w) (arrays:list (arr idx v))
  : arr idx w = on idx (fun i -> f (select_arrays arrays i))

val lemma_select_map_n (#idx:eqtype) (#v #w:Type)
                       (f:list v -> w) (arrays:list (arr idx v)) (i:idx)
  : Lemma (select (map_n f arrays) i == f (select_arrays arrays i))

let array_default (#idx:eqtype) (#v:Type) (epsilon:idx) (a:arr idx v) : v =
  select a epsilon

val lemma_default_const (#idx:eqtype) (#v:Type) (epsilon:idx) (x:v)
  : Lemma (array_default epsilon (const_arr x) == x)

val lemma_default_as_array (#idx:eqtype) (#v:Type) (epsilon:idx) (f:idx -> v)
  : Lemma (array_default epsilon (as_array f) == f epsilon)

val lemma_default_lambda (#idx:eqtype) (#v:Type) (epsilon:idx) (body:idx -> v)
  : Lemma (array_default epsilon (on idx body) == body epsilon)

val lemma_default_map_n (#idx:eqtype) (#v #w:Type) (epsilon:idx)
                        (f:list v -> w) (arrays:list (arr idx v))
  : Lemma (array_default epsilon (map_n f arrays) ==
           f (select_arrays arrays epsilon))

val lemma_default_store_fresh (#idx:eqtype) (#v:Type)
                             (epsilon:idx) (a:arr idx v) (i:idx) (x:v)
  : Lemma (requires epsilon <> i)
          (ensures array_default epsilon (store a i x) == array_default epsilon a)

val lemma_default_store_singleton (#idx:eqtype) (#v:Type)
                                 (epsilon:idx) (a:arr idx v) (i:idx) (x:v)
  : Lemma (requires forall (j:idx). j == i)
          (ensures array_default epsilon (store a i x) == x)

let diagonal (#idx:eqtype) (p q i:idx) : idx = if i = p then q else p

val lemma_diagonal_fresh (#idx:eqtype) (p q i:idx)
  : Lemma (requires p <> q) (ensures diagonal p q i <> i)

val lemma_default_store_finite (#idx:eqtype) (#v:Type)
                              (epsilon p q:idx) (a:arr idx v) (i:idx) (x:v)
  : Lemma (requires p <> q)
          (ensures
            array_default epsilon (store a i x) == select (store a i x) epsilon /\
            array_default epsilon a == select a epsilon /\
            select (store a i x) (diagonal p q i) == select a (diagonal p q i))

let rec integer_epsilon (indices:list int) : Tot int (decreases indices) =
  match indices with
  | [] -> 0
  | i :: rest ->
    let bound = integer_epsilon rest in
    (if i > bound then i else bound) + 1

val lemma_integer_epsilon_fresh (indices:list int) (i:int)
  : Lemma (requires FStar.List.Tot.mem i indices)
          (ensures i < integer_epsilon indices)


val lemma_choice_witness (#idx:eqtype) (inhabitant:idx) (predicate:arr idx bool)
  : Lemma (exists (c:idx). forall (i:idx). select predicate i ==> select predicate c)

val lemma_choice_axiom (#idx:eqtype) (predicate:arr idx bool) (choice:idx) (i:idx)
  : Lemma (requires (exists (j:idx). select predicate j) ==> select predicate choice)
          (ensures select predicate i ==> select predicate choice)
