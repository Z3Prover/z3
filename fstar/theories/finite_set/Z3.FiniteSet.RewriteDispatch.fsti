module Z3.FiniteSet.RewriteDispatch

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module F = Z3.FiniteSet.Semantics

type operation =
  | Empty
  | Singleton : x:expr -> operation
  | Union : x:expr -> y:expr -> operation
  | Intersect : x:expr -> y:expr -> operation
  | Difference : x:expr -> y:expr -> operation
  | Subset : x:expr -> y:expr -> operation
  | Member : x:expr -> y:expr -> operation
  | Equal : x:expr -> y:expr -> operation
  | Negate : x:expr -> operation
  | Conjoin : x:expr -> y:expr -> operation
  | Disjoin : x:expr -> y:expr -> operation
  | TrueValue
  | FalseValue
  | Other

let set_sort (s:sort) = match s with SortApp FiniteSetSymbol [_] -> true | _ -> false

let view (e:expr) : operation =
  match e with
  | App f [] ->
    if f.interp = Some 400 && f.domain = [] && f.int_params = [] && set_sort f.range
    then Empty else if e = R.true_expr then TrueValue
    else if e = R.false_expr then FalseValue else Other
  | App f [x] ->
    if f.domain = [get_sort x] && f.int_params = [] &&
       f.interp = Some 401 && f.range = SortApp FiniteSetSymbol [get_sort x]
    then Singleton x else if f = R.not_decl then Negate x else Other
  | App f [x; y] ->
    if f.domain <> [get_sort x; get_sort y] || f.int_params <> [] then Other
    else if get_sort x = get_sort y && set_sort (get_sort x) then
      if f.range = get_sort x then
        if f.interp = Some 402 then Union x y
        else if f.interp = Some 403 then Intersect x y
        else if f.interp = Some 404 then Difference x y else Other
      else if f.range = bool_sort && f.interp = Some 405 then Subset x y
      else if f = R.eq_decl (get_sort x) then Equal x y else Other
    else if f.range = bool_sort && f.interp = Some 406 &&
            get_sort y = SortApp FiniteSetSymbol [get_sort x] then Member x y
    else if get_sort x = get_sort y && f = R.eq_decl (get_sort x) then Equal x y
    else if f = R.and_decl [x; y] then Conjoin x y
    else if f = R.or_decl [x; y] then Disjoin x y else Other
  | _ -> Other

let empty_expr (s:sort) : expr =
  App { decl_name = "set.empty"; domain = []; range = s;
        interp = Some 400; int_params = [] } []

let set_binary (op:int) (name:string) (x y:expr) : expr =
  App { decl_name = name; domain = [get_sort x; get_sort y]; range = get_sort x;
        interp = Some op; int_params = [] } [x; y]

let member_expr (x y:expr) : expr =
  App { decl_name = "set.in"; domain = [get_sort x; get_sort y]; range = bool_sort;
        interp = Some 406; int_params = [] } [x; y]

let absorb (union:bool) (x y:expr) =
  match view y with
  | Intersect a b -> union && (x = a || x = b)
  | Union a b -> not union && (x = a || x = b)
  | _ -> false

let rewrite (e:expr) : option expr =
  match view e with
  | Union x y ->
    if x = y || view y = Empty then Some x
    else if view x = Empty then Some y
    else if absorb true x y then Some x
    else if absorb true y x then Some y else None
  | Intersect x y ->
    if view x = Empty then Some x else if view y = Empty then Some y
    else if x = y || absorb false x y then Some x
    else if absorb false y x then Some y else None
  | Difference x y ->
    if x = y then Some (empty_expr (get_sort x))
    else if view x = Empty || view y = Empty then Some x else None
  | Subset x y ->
    if x = y || view x = Empty then Some R.true_expr
    else if view y = Empty then Some (R.mk_eq_expr x y)
    else Some (R.mk_eq_expr (set_binary 403 "set.intersect" x y) x)
  | Member x y ->
    (match view y with
     | Empty -> Some R.false_expr
     | Singleton z -> Some (R.mk_eq_expr x z)
     | Union a b -> Some (App (R.or_decl [member_expr x a; member_expr x b])
                             [member_expr x a; member_expr x b])
     | Intersect a b -> Some (App (R.and_decl [member_expr x a; member_expr x b])
                                 [member_expr x a; member_expr x b])
     | Difference a b ->
       Some (App (R.and_decl [member_expr x a; App R.not_decl [member_expr x b]])
                 [member_expr x a; App R.not_decl [member_expr x b]])
     | _ -> None)
  | _ -> None

let matches (a b:expr) =
  a = b || (match view a, view b with
            | Empty, Empty -> get_sort a = get_sort b
            | Equal x y, Equal u v -> x = v && y = u
            | _, _ -> false)

let check (a b:expr) =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b && get_sort a = get_sort b &&
  ((match rewrite a with Some r -> matches r b | None -> false) ||
   (match rewrite b with Some r -> matches r a | None -> false))

(* Primitive meanings only; no accepted rewrite schema is assumed. *)
let faithful (#v:eqtype) (sets:expr -> GTot (F.fset v))
             (element:expr -> GTot v) (truth:expr -> GTot prop) : GTot prop =
  (forall x y. get_sort x == get_sort y /\ set_sort (get_sort x) ==>
    (element x == element y <==> sets x == sets y)) /\
  (forall e.
    match view e with
    | Empty -> sets e == F.empty_set
    | Singleton x -> sets e == F.singleton (element x)
    | Union x y -> sets e == F.union (sets x) (sets y)
    | Intersect x y -> sets e == F.intersect (sets x) (sets y)
    | Difference x y -> sets e == F.difference (sets x) (sets y)
    | Subset x y -> (truth e <==> (forall z. F.mem (sets x) z ==> F.mem (sets y) z))
    | Member x y -> (truth e <==> F.mem (sets y) (element x))
    | Equal x y ->
      (truth e <==> (if set_sort (get_sort x) then sets x == sets y else element x == element y))
    | Negate x -> (truth e <==> ~(truth x))
    | Conjoin x y -> (truth e <==> truth x /\ truth y)
    | Disjoin x y -> (truth e <==> truth x \/ truth y)
    | TrueValue -> truth e
    | FalseValue -> ~(truth e)
    | Other -> True)

let equivalent (#v:eqtype) (sets:expr -> GTot (F.fset v))
               (truth:expr -> GTot prop) (a b:expr) : GTot prop =
  if set_sort (get_sort a) then sets a == sets b else truth a <==> truth b

val lemma_rewrite (#v:eqtype) (sets:expr -> GTot (F.fset v))
                  (element:expr -> GTot v) (truth:expr -> GTot prop) (e r:expr)
  : Lemma (requires faithful sets element truth /\ D.scoped [] e /\
                    rewrite e == Some r)
          (ensures get_sort e == get_sort r /\ equivalent sets truth e r)

val lemma_check (#v:eqtype) (sets:expr -> GTot (F.fset v))
                (element:expr -> GTot v) (truth:expr -> GTot prop) (a b:expr)
  : Lemma (requires faithful sets element truth /\ check a b)
          (ensures equivalent sets truth a b)
