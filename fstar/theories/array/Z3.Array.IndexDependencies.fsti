module Z3.Array.IndexDependencies

open FStar.FunctionalExtensionality
open Z3.Array.Semantics
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module C = FStar.Classical

let rec deps_hold (#term:eqtype) (#idx:eqtype) (eval:term -> idx)
                 (eqs:list (term & term)) : bool =
  match eqs with
  | [] -> true
  | (t, r) :: rest -> eval t = eval r && deps_hold eval rest

let rec find_index (#term:eqtype) (same:term -> term -> bool)
                   (t:term) (reps:list term)
  : Tot (r:option term{match r with None -> True | Some r -> L.mem r reps}) =
  match reps with
  | [] -> None
  | r :: rest -> if same t r then Some r else find_index same t rest

(* Store indices are visited outermost first, along both reachability paths.
   The equality list is logically unordered; representatives retain scan order. *)
let rec collect (#term:eqtype) (same:term -> term -> bool)
                (terms reps:list term) : list term & list (term & term) =
  match terms with
  | [] -> reps, []
  | t :: rest ->
    match find_index same t reps with
    | None -> collect same rest (L.append reps [t])
    | Some r ->
      let out, eqs = collect same rest reps in
      out, (t, r) :: eqs

val lemma_map_mem (#term #idx:eqtype) (eval:term -> idx)
                      (terms:list term) (t:term)
  : Lemma (requires L.mem t terms)
          (ensures L.mem (eval t) (L.map eval terms))

val lemma_collect_covers (#term #idx:eqtype)
                            (same:term -> term -> bool) (eval:term -> idx)
                            (terms reps:list term) (t:term)
  : Lemma (requires deps_hold eval (snd (collect same terms reps)))
          (ensures (L.mem t terms \/ L.mem t reps) ==>
                   L.mem (eval t) (L.map eval (fst (collect same terms reps))))


let rec coordinate_eqs (#term:eqtype) (xs ys:list term) : list (term & term) =
  match xs, ys with
  | x :: xt, y :: yt ->
    let rest = coordinate_eqs xt yt in
    if x = y then rest else (x, y) :: rest
  | _ -> []

val lemma_coordinate_eqs (#term #idx:eqtype) (eval:term -> idx)
                             (xs ys:list term)
  : Lemma (requires L.length xs = L.length ys /\
                    deps_hold eval (coordinate_eqs xs ys))
          (ensures L.map eval xs == L.map eval ys)


val lemma_deps_append (#term #idx:eqtype) (eval:term -> idx)
                          (xs ys:list (term & term))
  : Lemma (deps_hold eval (L.append xs ys) =
           (deps_hold eval xs && deps_hold eval ys))

let rec matching_arities (#term:eqtype) (pairs:list (list term & list term)) : bool =
  match pairs with
  | [] -> true
  | (xs, ys) :: rest -> L.length xs = L.length ys && matching_arities rest

let rec coordinate_dependencies (#term:eqtype)
                                 (pairs:list (list term & list term))
  : list (term & term) =
  match pairs with
  | [] -> []
  | (xs, ys) :: rest ->
    L.append (coordinate_eqs xs ys) (coordinate_dependencies rest)

val lemma_tuple_dependencies (#term #idx:eqtype) (eval:term -> idx)
                                 (pairs:list (list term & list term))
  : Lemma (requires matching_arities pairs /\
                    deps_hold eval (coordinate_dependencies pairs))
          (ensures deps_hold (L.map eval) pairs)

let rec distinct (#idx:eqtype) (xs:list idx) : bool =
  match xs with
  | [] -> true
  | x :: rest -> not (L.mem x rest) && distinct rest

let rec remove_one (#idx:eqtype) (x:idx) (xs:list idx) : list idx =
  match xs with
  | [] -> []
  | h :: rest -> if x = h then rest else h :: remove_one x rest

val lemma_remove_length (#idx:eqtype) (x:idx) (xs:list idx)
  : Lemma (requires L.mem x xs)
          (ensures L.length (remove_one x xs) + 1 = L.length xs)

val lemma_remove_other (#idx:eqtype) (x y:idx) (xs:list idx)
  : Lemma (requires x <> y)
          (ensures L.mem y (remove_one x xs) = L.mem y xs)

val lemma_covered_size (#idx:eqtype) (domain reps:list idx)
  : Lemma (requires distinct domain /\
                    (forall k. L.mem k domain ==> L.mem k reps))
          (ensures L.length domain <= L.length reps)


val lemma_uncovered (#idx:eqtype) (domain reps:list idx)
  : Lemma (requires distinct domain /\ L.length reps < L.length domain)
          (ensures exists k. L.mem k domain /\ not (L.mem k reps))

let rec chain (#term #idx:eqtype) (#v:Type) (eval:term -> idx)
              (base:v) (updates:list (term & v)) : arr idx v =
  match updates with
  | [] -> const_arr base
  | (t, value) :: rest -> store (chain eval base rest) (eval t) value

let rec keys (#term:eqtype) (#v:Type) (updates:list (term & v)) : list term =
  match updates with
  | [] -> []
  | (t, _) :: rest -> t :: keys rest

val lemma_chain_uncovered (#term #idx:eqtype) (#v:Type)
                               (eval:term -> idx) (base:v)
                               (updates:list (term & v)) (reps:list idx) (k:idx)
  : Lemma (requires not (L.mem k reps) /\
                    (forall t. L.mem t (keys updates) ==> L.mem (eval t) reps))
          (ensures select (chain eval base updates) k == base)


val lemma_map_length (#term #idx:eqtype) (eval:term -> idx) (xs:list term)
  : Lemma (L.length (L.map eval xs) = L.length xs)

val lemma_fixed_propagation (#term #idx:eqtype) (#v:Type)
                            (same:term -> term -> bool) (eval:term -> idx)
                            (domain:list idx) (base1 base2:v)
                            (us1 us2:list (term & v))
  : Lemma
      (requires
        distinct domain /\
        L.length (fst (collect same (L.append (keys us1) (keys us2)) [])) <
          L.length domain /\
        deps_hold eval (snd (collect same (L.append (keys us1) (keys us2)) [])) /\
        chain eval base1 us1 == chain eval base2 us2)
      (ensures base1 == base2)

type d = | A | B | Cc
type term = | Ta | Tb | Tx

let eval_at (x:d) (t:term) : d =
  match t with Ta -> A | Tb -> B | Tx -> x

let branch_root (t:term) : nat = if t = Tb then 1 else 0
let same_root (t r:term) : bool = branch_root t = branch_root r
let issue_updates : list (term & bool) = [(Tx, false); (Tb, false); (Ta, false)]

(* The old explanation permits this countermodel, although it was generated
   while Tx and Ta shared an egraph root. The new explanation excludes it. *)
val lemma_old_omission_countermodel ()
  : Lemma
      (feq (chain (eval_at Cc) true issue_updates) (const_arr #d false) /\
       true <> false /\
       L.length (fst (collect same_root (keys issue_updates) [])) = 2 /\
       not (deps_hold (eval_at Cc) (snd (collect same_root (keys issue_updates) []))))

val lemma_duplicate_branch_is_conflicting (x:d)
  : Lemma (requires x = A \/ x = B)
          (ensures select (chain (eval_at x) true issue_updates) Cc == true)

val lemma_each_tuple_component_is_needed ()
  : Lemma
      (fst (A, false) = fst (A, true) /\ (A, false) <> (A, true) /\
       snd (A, false) = snd (B, false) /\ (A, false) <> (B, false))
