module Z3.FiniteSet.RewriteDispatch

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module F = Z3.FiniteSet.Semantics

let lemma_absorb (#v:eqtype) (sets:expr -> GTot (F.fset v))
                 (element:expr -> GTot v) (truth:expr -> GTot prop)
                 (union:bool) (x y:expr)
  : Lemma (requires faithful sets element truth /\ absorb union x y)
          (ensures (if union then F.union (sets x) (sets y) == sets x
                    else F.intersect (sets x) (sets y) == sets x)) =
  match view y with
  | Intersect a b ->
    if x = a then F.lemma_union_absorb_r (sets x) (sets b)
    else (
      F.lemma_set_eq_from_iff (F.intersect (sets a) (sets x))
                            (F.intersect (sets x) (sets a));
      F.lemma_union_absorb_r (sets x) (sets a))
  | Union a b ->
    if x = a then F.lemma_intersect_absorb_r (sets x) (sets b)
    else (
      F.lemma_set_eq_from_iff (F.union (sets a) (sets x))
                            (F.union (sets x) (sets a));
      F.lemma_intersect_absorb_r (sets x) (sets a))
  | _ -> ()

let lemma_rewrite #v sets element truth e r =
  match view e with
  | Union x y ->
    if x = y then F.lemma_union_idem (sets x)
    else if view y = Empty then F.lemma_union_empty_r (sets x)
    else if view x = Empty then F.lemma_union_empty_l (sets y)
    else if absorb true x y then lemma_absorb sets element truth true x y
    else (
      lemma_absorb sets element truth true y x;
      F.lemma_set_eq_from_iff (F.union (sets x) (sets y)) (F.union (sets y) (sets x)))
  | Intersect x y ->
    if view x = Empty then F.lemma_intersect_empty_l (sets y)
    else if view y = Empty then F.lemma_intersect_empty_r (sets x)
    else if x = y then F.lemma_intersect_idem (sets x)
    else if absorb false x y then lemma_absorb sets element truth false x y
    else (
      lemma_absorb sets element truth false y x;
      F.lemma_set_eq_from_iff (F.intersect (sets x) (sets y)) (F.intersect (sets y) (sets x)))
  | Difference x y ->
    if x = y then F.lemma_difference_self (sets x)
    else if view x = Empty then F.lemma_difference_empty_l (sets y)
    else F.lemma_difference_empty_r (sets x)
  | Subset x y ->
    if x = y then ()
    else if view x = Empty then F.lemma_subset_empty_l (sets y)
    else if view y = Empty then F.lemma_subset_empty_r (sets x)
    else F.lemma_subset_iff_intersect (sets x) (sets y)
  | Member x y ->
    assert (get_sort e == bool_sort);
    assert (get_sort y == SortApp FiniteSetSymbol [get_sort x]);
    (match view y with
     | Empty -> F.lemma_in_empty (element x)
     | Singleton z ->
       assert (get_sort x == get_sort z);
       assert (r == R.mk_eq_expr x z);
       assert (view r == Equal x z);
       assert (truth r <==> element x == element z);
       F.lemma_in_singleton (element x) (element z)
     | Union a b ->
       let ma, mb = member_expr x a, member_expr x b in
       assert (view ma == Member x a /\ view mb == Member x b);
       assert (view r == Disjoin ma mb);
       assert (truth ma <==> F.mem (sets a) (element x));
       assert (truth mb <==> F.mem (sets b) (element x));
       assert (truth r <==> truth ma \/ truth mb);
       assert (sets y == F.union (sets a) (sets b))
     | Intersect a b ->
       let ma, mb = member_expr x a, member_expr x b in
       assert (view ma == Member x a /\ view mb == Member x b);
       assert (view r == Conjoin ma mb);
       assert (truth ma <==> F.mem (sets a) (element x));
       assert (truth mb <==> F.mem (sets b) (element x));
       assert (truth r <==> truth ma /\ truth mb);
       assert (sets y == F.intersect (sets a) (sets b))
     | Difference a b ->
       let ma, mb = member_expr x a, member_expr x b in
       let nb = App R.not_decl [mb] in
       assert (view ma == Member x a /\ view mb == Member x b);
       assert (view nb == Negate mb);
       assert (view r == Conjoin ma nb);
       assert (truth ma <==> F.mem (sets a) (element x));
       assert (truth mb <==> F.mem (sets b) (element x));
       assert (truth nb <==> ~(truth mb));
       assert (truth r <==> truth ma /\ truth nb);
       assert (sets y == F.difference (sets a) (sets b))
     | _ -> ())
  | _ -> ()

let lemma_matches (#v:eqtype) (sets:expr -> GTot (F.fset v))
                  (element:expr -> GTot v) (truth:expr -> GTot prop) (a b:expr)
  : Lemma (requires faithful sets element truth /\ matches a b /\ get_sort a == get_sort b)
          (ensures equivalent sets truth a b) =
  if a = b then ()
  else match view a, view b with
       | Empty, Empty ->
         assert (sets a == F.empty_set /\ sets b == F.empty_set)
       | Equal _ _, Equal _ _ -> ()
       | _, _ -> ()

let lemma_check #v sets element truth a b =
  let forward = match rewrite a with Some r -> matches r b | None -> false in
  if forward then (
    let r = Some?.v (rewrite a) in
    lemma_rewrite sets element truth a r;
    lemma_matches sets element truth r b)
  else (
    let r = Some?.v (rewrite b) in
    lemma_rewrite sets element truth b r;
    lemma_matches sets element truth r a)
