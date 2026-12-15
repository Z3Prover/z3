module Z3.FiniteSet.EqualityDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 20"

open Z3.Ast.Syntax
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module I = FStar.IndefiniteDescription
module F = Z3.FiniteSet.Semantics
module C = FStar.FiniteSet.Base
module X = FStar.FunctionalExtensionality

let rec lemma_filter_members (p:int -> Tot bool) (xs:list int)
  : Lemma (ensures forall x. L.mem x (L.filter p xs) <==> L.mem x xs /\ p x)
          (decreases xs) =
  match xs with [] -> () | _ :: rest -> lemma_filter_members p rest

let rec lemma_all_members (p:int -> Tot bool) (xs:list int)
  : Lemma (ensures L.for_all p xs <==> (forall x. L.mem x xs ==> p x))
          (decreases xs) =
  match xs with [] -> () | _ :: rest -> lemma_all_members p rest

let lemma_same_ground (xs ys:list int)
  : Lemma (same_ground xs ys <==> (forall x. L.mem x xs <==> L.mem x ys)) =
  lemma_all_members (fun x -> L.mem x ys) xs;
  lemma_all_members (fun x -> L.mem x xs) ys

let rec lemma_ground (m:model) (env:list int) (s:set_term) (xs:list int)
  : Lemma (requires ground s == Some xs)
          (ensures forall x. F.mem (meaning_set m env s) x <==> L.mem x xs)
          (decreases s) =
  match s with
  | Empty -> ()
  | Singleton (Number _) -> ()
  | Union a b | Intersect a b | Difference a b ->
    (match ground a, ground b with
     | Some left, Some right ->
       lemma_ground m env a left;
       lemma_ground m env b right;
       (match s with
        | Union _ _ -> LP.append_mem_forall left right
        | Intersect _ _ -> lemma_filter_members (fun x -> L.mem x right) left
        | _ -> lemma_filter_members (fun x -> not (L.mem x right)) left)
     | _, _ -> ())
  | _ -> ()

let select (s:F.fset int) (p:int -> GTot prop) : GTot (F.fset int) =
  X.on int (fun x -> F.mem s x /\ p x)

let lemma_filter_value (m:model) (env:list int) (p:formula) (s:set_term)
  : Lemma (meaning_set m env (Filter p s) ==
           select (meaning_set m env s) (fun x -> meaning m (x :: env) p)) =
  F.lemma_set_eq_from_iff (meaning_set m env (Filter p s))
    (select (meaning_set m env s) (fun x -> meaning m (x :: env) p))

let lemma_filter_predicate (m:model) (env:list int) (p:formula) (s:set_term)
                          (q:int -> GTot prop)
  : Lemma (requires forall x. meaning m (x :: env) p <==> q x)
          (ensures meaning_set m env (Filter p s) == select (meaning_set m env s) q) =
  F.lemma_set_eq_from_iff (meaning_set m env (Filter p s)) (select (meaning_set m env s) q)

let lemma_select_equal (s:F.fset int) (p:int -> GTot prop)
  : Lemma ((select s p == s) <==> (forall x. F.mem s x ==> p x)) =
  F.lemma_set_extensionality (select s p) s

let lemma_select_empty (s:F.fset int) (p:int -> GTot prop)
  : Lemma ((select s p == F.empty_set) <==> (forall x. F.mem s x ==> ~(p x))) =
  F.lemma_set_extensionality (select s p) F.empty_set

let lemma_constant_filter (s:F.fset int) (p:prop)
  : Lemma ((select s (fun _ -> p) == s) <==> (p \/ s == F.empty_set)) =
  lemma_select_equal s (fun _ -> p);
  F.lemma_set_extensionality s F.empty_set

let lemma_implication_filter (s:F.fset int) (p:prop) (q:int -> GTot prop)
  : Lemma ((select s (fun x -> p ==> q x) == s) <==>
           (~p \/ select s q == s)) =
  lemma_select_equal s (fun x -> p ==> q x);
  lemma_select_equal s q

let lemma_disjunction_filter (s:F.fset int) (p:prop) (q:int -> GTot prop)
  : Lemma ((select s (fun x -> p \/ q x) == s) <==>
           (p \/ select s q == s)) =
  lemma_select_equal s (fun x -> p \/ q x);
  lemma_select_equal s q

let lemma_independent_value (m:model) (env:list int) (x:integer) (y:int)
  : Lemma (requires independent x)
          (ensures value m (y :: env) x == value m env x) =
  match x with Number _ | Parameter _ -> () | Bound _ -> ()

let lemma_meanings_cons (m:model) (env:list int) (conjunction:bool) (p:formula) (ps:list formula)
  : Lemma (meanings m env conjunction (p :: ps) <==>
           (if conjunction then meaning m env p /\ meanings m env conjunction ps
            else meaning m env p \/ meanings m env conjunction ps)) = ()

let lemma_meanings_pair (m:model) (env:list int) (conjunction:bool) (a b:formula)
  : Lemma (meanings m env conjunction [a; b] <==>
           (if conjunction then meaning m env a /\ meaning m env b
            else meaning m env a \/ meaning m env b)) =
  lemma_meanings_cons m env conjunction a [b];
  lemma_meanings_cons m env conjunction b []

let lemma_point (m:model) (env:list int) (p:formula) (x:integer) (y:int)
  : Lemma (requires point p == Some x)
          (ensures meaning m (y :: env) p <==> y == value m env x) =
  match p with
  | IntegerEqual a b ->
    (match a, b with
     | Bound 0, z | z, Bound 0 -> lemma_independent_value m env z y
     | _, _ -> ())
  | And [LessEqual a (Bound 0); LessEqual (Bound 0) b]
  | And [LessEqual (Bound 0) b; LessEqual a (Bound 0)] ->
    assert (a == b /\ x == a);
    lemma_independent_value m env a y;
    (match p with
     | And [left; right] -> lemma_meanings_pair m (y :: env) true left right
     | _ -> ())
  | _ -> ()

let lemma_point_filter (m:model) (env:list int) (p:formula) (x:integer) (s:set_term)
  : Lemma (requires point p == Some x)
          (ensures (meaning_set m env (Filter p s) == F.empty_set) <==>
                   ~(F.mem (meaning_set m env s) (value m env x))) =
  let aux (y:int)
    : Lemma (meaning m (y :: env) p <==> y == value m env x) =
    lemma_point m env p x y in
  FStar.Classical.forall_intro aux;
  lemma_point m env p x (value m env x);
  lemma_filter_value m env p s;
  lemma_select_empty (meaning_set m env s) (fun y -> meaning m (y :: env) p)

let rec maximum (xs:list int{xs <> []})
  : GTot (m:int{L.mem m xs /\ (forall x. L.mem x xs ==> x <= m)})
    (decreases xs) =
  match xs with
  | [x] -> x
  | x :: y :: rest ->
    let m = maximum (y :: rest) in
    if x <= m then m else x

let lemma_finite_maximum (s:C.set int)
  : Lemma ((exists x. C.mem x s) ==>
           (exists m. C.mem m s /\ (forall x. C.mem x s ==> x <= m))) =
  let xs = C.set_as_list s in
  match xs with
  | [] -> ()
  | _ :: _ ->
    let m = maximum xs in
    assert (C.mem m s /\ (forall x. C.mem x s ==> x <= m));
    assert (exists m. C.mem m s /\ (forall x. C.mem x s ==> x <= m))

let lower (s:F.fset int) (bound:int) : F.fset int =
  X.on int (fun x -> F.mem s x /\ x <= bound)

let lemma_maxima_empty (finite:C.set int)
  : Lemma ((select (finite_set finite) (fun x -> lower (finite_set finite) x == finite_set finite)
             == F.empty_set) <==> (finite_set finite == F.empty_set)) =
  let s = finite_set finite in
  let p = fun x -> lower s x == s in
  F.lemma_set_eq_from_iff
    (select (finite_set finite) (fun x -> lower (finite_set finite) x == finite_set finite))
    (select s p);
  lemma_select_empty s p;
  F.lemma_set_extensionality s F.empty_set;
  lemma_finite_maximum finite;
  if I.strong_excluded_middle (exists x. C.mem x finite) then (
    let m = I.indefinite_description_ghost int
              (fun x -> C.mem x finite /\ (forall y. C.mem y finite ==> y <= x)) in
    F.lemma_set_eq_from_iff (lower s m) s;
    assert (F.mem s m /\ p m);
    F.lemma_in_empty m;
    assert (F.mem (select s p) m);
    assert (~(select s p == F.empty_set) /\ ~(s == F.empty_set))
  ) else (
    F.lemma_set_eq_from_iff s F.empty_set;
    F.lemma_set_eq_from_iff (select s p) F.empty_set
  )

let lemma_empty_singleton (x:int)
  : Lemma (~(F.empty_set == F.singleton x)) =
  F.lemma_in_empty x;
  F.lemma_in_singleton x x

let lemma_ground_equal (m:model) (env:list int) (a b:set_term) (xs ys:list int)
  : Lemma (requires ground a == Some xs /\ ground b == Some ys)
          (ensures (meaning_set m env a == meaning_set m env b) <==> same_ground xs ys) =
  lemma_ground m env a xs;
  lemma_ground m env b ys;
  lemma_same_ground xs ys;
  F.lemma_set_extensionality (meaning_set m env a) (meaning_set m env b)

let lemma_lower_value (m:model) (env:list int) (a:expr) (bound:int)
  : Lemma (meaning_set m (bound :: env)
             (Filter (LessEqual (Bound 0) (Bound 1)) (SetAtom a)) ==
           lower (finite_set (m.finite a)) bound) =
  F.lemma_set_eq_from_iff
    (meaning_set m (bound :: env) (Filter (LessEqual (Bound 0) (Bound 1)) (SetAtom a)))
    (lower (finite_set (m.finite a)) bound)

let lemma_maximum_value (m:model) (env:list int) (a:expr)
  : Lemma (meaning_set m env
             (Filter (SetEqual (Filter (LessEqual (Bound 0) (Bound 1)) (SetAtom a)) (SetAtom a))
                     (SetAtom a)) ==
           select (finite_set (m.finite a))
             (fun x -> lower (finite_set (m.finite a)) x == finite_set (m.finite a))) =
  let aux (bound:int)
    : Lemma (meaning_set m (bound :: env)
               (Filter (LessEqual (Bound 0) (Bound 1)) (SetAtom a)) ==
             lower (finite_set (m.finite a)) bound) =
    lemma_lower_value m env a bound in
  FStar.Classical.forall_intro aux;
  lemma_filter_predicate m env
    (SetEqual (Filter (LessEqual (Bound 0) (Bound 1)) (SetAtom a)) (SetAtom a))
    (SetAtom a)
    (fun x -> lower (finite_set (m.finite a)) x == finite_set (m.finite a))

let lemma_reduce (m:model) (env:list int) (p q:formula)
  : Lemma (requires reduce p == Some q)
          (ensures meaning m env p <==> meaning m env q) =
  match p with
  | SetEqual Empty (Singleton x) | SetEqual (Singleton x) Empty ->
    lemma_empty_singleton (value m env x)
  | SetEqual (Filter _ Empty) Empty | SetEqual Empty (Filter _ Empty) ->
    (match p with
     | SetEqual (Filter predicate _) _ | SetEqual _ (Filter predicate _) ->
       F.lemma_set_eq_from_iff (meaning_set m env (Filter predicate Empty)) F.empty_set
     | _ -> ())
  | SetEqual (Filter (BooleanAtom b) s) _ ->
    lemma_filter_predicate m env (BooleanAtom b) s (fun _ -> m.booleans b);
    lemma_meanings_pair m env false (BooleanAtom b) (SetEqual s Empty);
    lemma_constant_filter (meaning_set m env s) (m.booleans b)
  | SetEqual (Filter (Implies (BooleanAtom b) predicate) s) _ ->
    lemma_filter_predicate m env (Implies (BooleanAtom b) predicate) s
      (fun x -> m.booleans b ==> meaning m (x :: env) predicate);
    lemma_filter_value m env predicate s;
    lemma_meanings_pair m env false (Not (BooleanAtom b)) (SetEqual (Filter predicate s) s);
    lemma_implication_filter (meaning_set m env s) (m.booleans b)
      (fun x -> meaning m (x :: env) predicate)
  | SetEqual (Filter (Or [BooleanAtom b; predicate]) s) _ ->
    let aux (x:int)
      : Lemma (meaning m (x :: env) (Or [BooleanAtom b; predicate]) <==>
               (m.booleans b \/ meaning m (x :: env) predicate)) =
      lemma_meanings_pair m (x :: env) false (BooleanAtom b) predicate in
    FStar.Classical.forall_intro aux;
    lemma_filter_predicate m env (Or [BooleanAtom b; predicate]) s
      (fun x -> m.booleans b \/ meaning m (x :: env) predicate);
    lemma_filter_value m env predicate s;
    lemma_meanings_pair m env false (BooleanAtom b) (SetEqual (Filter predicate s) s);
    lemma_disjunction_filter (meaning_set m env s) (m.booleans b)
      (fun x -> meaning m (x :: env) predicate)
  | SetEqual (Filter (SetEqual (Filter (LessEqual (Bound 0) (Bound 1)) (SetAtom a)) (SetAtom b)) (SetAtom c)) Empty ->
    assert (a == b /\ b == c);
    lemma_maximum_value m env a;
    lemma_maxima_empty (m.finite a)
  | SetEqual (Filter predicate s) Empty ->
    (match point predicate with Some x -> lemma_point_filter m env predicate x s | _ -> ())
  | SetEqual a b ->
    (match ground a, ground b with
     | Some xs, Some ys -> lemma_ground_equal m env a b xs ys
     | _, _ -> ())
  | _ -> ()

#push-options "--fuel 1 --ifuel 0"
let lemma_check (m:model) (a b:expr) =
  match parse_formula a, parse_formula b with
  | Some p, Some q ->
    if reduce p = Some q then lemma_reduce m [] p q
    else lemma_reduce m [] q p
  | _, _ -> ()
#pop-options
