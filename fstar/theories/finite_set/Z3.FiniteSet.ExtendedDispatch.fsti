module Z3.FiniteSet.ExtendedDispatch

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module F = Z3.FiniteSet.Semantics
module C = FStar.FiniteSet.Base
module I = FStar.IndefiniteDescription

let integer_sort = SortApp IntSymbol []
let set_sort = SortApp FiniteSetSymbol [integer_sort]
let function_sort = ArraySort [integer_sort] integer_sort
let predicate_sort = ArraySort [integer_sort] bool_sort

type operation =
  | Empty
  | Singleton : x:expr -> operation
  | Union : x:expr -> y:expr -> operation
  | Intersect : x:expr -> y:expr -> operation
  | Difference : x:expr -> y:expr -> operation
  | Range : lo:expr -> hi:expr -> operation
  | Member : x:expr -> s:expr -> operation
  | Size : s:expr -> operation
  | Map : f:expr -> s:expr -> operation
  | Filter : p:expr -> s:expr -> operation
  | Equal : x:expr -> y:expr -> operation
  | ReadInt : f:expr -> x:expr -> operation
  | ReadBool : p:expr -> x:expr -> operation
  | Integer : n:int -> operation
  | Add : x:expr -> y:expr -> operation
  | Subtract : x:expr -> y:expr -> operation
  | LessEqual : x:expr -> y:expr -> operation
  | Conjoin : x:expr -> y:expr -> operation
  | ChooseInt : c:expr -> t:expr -> u:expr -> operation
  | ChooseSet : c:expr -> t:expr -> u:expr -> operation
  | Other

let decl (op:int) (name:string) (domain:list sort) (range:sort) : func_decl =
  { decl_name = name; domain = domain; range = range; interp = Some op; int_params = [] }

let view (e:expr) : operation =
  match e with
  | App f [] ->
    if f.interp = Some 400 && f.int_params = [] && f.domain = [] && f.range = set_sort
    then Empty else
    (match f.int_params with
     | [n; 1] ->
       if f = { decl_name = "Int"; domain = []; range = integer_sort;
                interp = Some 22; int_params = [n; 1] } then Integer n else Other
     | _ -> Other)
  | App f [x] ->
    if f.int_params <> [] || f.domain <> [get_sort x] then Other
    else if get_sort x = integer_sort && f.range = set_sort && f.interp = Some 401
    then Singleton x
    else if get_sort x = set_sort && f.range = integer_sort && f.interp = Some 601
    then Size x else Other
  | App f [x; y] ->
    if f.int_params <> [] || f.domain <> [get_sort x; get_sort y] then Other
    else if get_sort x = integer_sort && get_sort y = integer_sort then
      if f.range = set_sort && f.interp = Some 600 then Range x y
      else if f = decl 2 "+" [integer_sort; integer_sort] integer_sort then Add x y
      else if f = decl 25 "-" [integer_sort; integer_sort] integer_sort then Subtract x y
      else if f = decl 27 "<=" [integer_sort; integer_sort] bool_sort then LessEqual x y
      else if f = R.eq_decl integer_sort then Equal x y else Other
    else if get_sort x = set_sort && get_sort y = set_sort then
      if f.range = set_sort then
        if f.interp = Some 402 then Union x y
        else if f.interp = Some 403 then Intersect x y
        else if f.interp = Some 404 then Difference x y else Other
      else if f = R.eq_decl set_sort then Equal x y else Other
    else if get_sort x = integer_sort && get_sort y = set_sort &&
            f.range = bool_sort && f.interp = Some 406 then Member x y
    else if get_sort x = function_sort && get_sort y = set_sort &&
            f.range = set_sort && f.interp = Some 602 then Map x y
    else if get_sort x = predicate_sort && get_sort y = set_sort &&
            f.range = set_sort && f.interp = Some 603 then Filter x y
    else if get_sort x = function_sort && get_sort y = integer_sort &&
            f = decl 3 "select" [function_sort; integer_sort] integer_sort then ReadInt x y
    else if get_sort x = predicate_sort && get_sort y = integer_sort &&
            f = decl 3 "select" [predicate_sort; integer_sort] bool_sort then ReadBool x y
    else if get_sort x = bool_sort && get_sort y = bool_sort &&
            f = R.and_decl [x; y] then Conjoin x y else Other
  | App f [c; t; u] ->
    if get_sort c <> bool_sort || get_sort t <> get_sort u then Other
    else if get_sort t = integer_sort &&
            f = decl 19 "if" [bool_sort; integer_sort; integer_sort] integer_sort
    then ChooseInt c t u
    else if get_sort t = set_sort &&
            f = decl 19 "if" [bool_sort; set_sort; set_sort] set_sort
    then ChooseSet c t u else Other
  | _ -> Other

let empty = App (decl 400 "seq.empty" [] set_sort) []
let single (x:expr) = App (decl 401 "set.singleton" [integer_sort] set_sort) [x]
let binary (op:int) (name:string) (x y:expr) =
  App (decl op name [set_sort; set_sort] set_sort) [x; y]
let interval (lo hi:expr) = App (decl 600 "set.range" [integer_sort; integer_sort] set_sort) [lo; hi]
let image (f s:expr) = App (decl 602 "set.map" [function_sort; set_sort] set_sort) [f; s]
let filter (p s:expr) = App (decl 603 "set.filter" [predicate_sort; set_sort] set_sort) [p; s]
let number (n:int) = App { decl_name = "Int"; domain = []; range = integer_sort;
                           interp = Some 22; int_params = [n; 1] } []
let le (x y:expr) = App (decl 27 "<=" [integer_sort; integer_sort] bool_sort) [x; y]
let add (x y:expr) = App (decl 2 "+" [integer_sort; integer_sort] integer_sort) [x; y]
let sub (x y:expr) = App (decl 25 "-" [integer_sort; integer_sort] integer_sort) [x; y]
let choose (c t u:expr) =
  App (decl 19 "if" [bool_sort; get_sort t; get_sort t] (get_sort t)) [c; t; u]
let select (f x:expr) (result:sort) =
  App (decl 3 "select" [get_sort f; integer_sort] result) [f; x]

let rewrite (e:expr) : option expr =
  match view e with
  | Intersect x y ->
    (match view x, view y with
     | Range a b, Range c d ->
       Some (interval (choose (le a c) c a) (choose (le b d) b d))
     | _, _ -> None)
  | Member x s ->
    (match view s with
     | Range lo hi ->
       let a, b = le lo x, le x hi in Some (App (R.and_decl [a; b]) [a; b])
     | _ -> None)
  | Size s ->
    (match view s with
     | Empty -> Some (number 0)
     | Singleton _ -> Some (number 1)
     | Range lo hi -> Some (choose (le lo hi) (add (sub hi lo) (number 1)) (number 0))
     | _ -> None)
  | Map f s ->
    (match view s with
     | Empty -> Some empty
     | Singleton x -> Some (single (select f x integer_sort))
     | Union a b -> Some (binary 402 "set.union" (image f a) (image f b))
     | _ -> None)
  | Filter p s ->
    (match view s with
     | Empty -> Some empty
     | Singleton x -> Some (choose (select p x bool_sort) s empty)
     | Union a b -> Some (binary 402 "set.union" (filter p a) (filter p b))
     | Intersect a b -> Some (binary 403 "set.intersect" (filter p a) (filter p b))
     | Difference a b -> Some (binary 404 "set.difference" (filter p a) (filter p b))
     | _ -> None)
  | Equal a b ->
    (match view a, view b with Singleton x, Singleton y -> Some (R.mk_eq_expr x y) | _, _ -> None)
  | _ -> None

let matches (a b:expr) =
  a = b || (match view a, view b with
            | Empty, Empty -> true
            | Equal x y, Equal u v -> x = v && y = u
            | _, _ -> false)

let check (a b:expr) =
  Some? (expression_budget 128 a) && Some? (expression_budget 128 b) &&
  D.scoped [] a && D.scoped [] b && get_sort a = get_sort b &&
  ((match rewrite a with Some r -> matches r b | None -> false) ||
   (match rewrite b with Some r -> matches r a | None -> false))

noeq type model = {
  sets: expr -> GTot (F.fset int);
  value: expr -> GTot int;
  truth: expr -> GTot prop;
  functions: expr -> GTot (int -> int);
  predicates: expr -> GTot (int -> bool);
  finite: expr -> GTot (C.set int);
}

(* Primitive operations and finite membership, never endpoint rewrite laws. *)
let faithful (m:model) : GTot prop =
  (forall e. get_sort e == set_sort ==>
    (forall x. C.mem x (m.finite e) <==> F.mem (m.sets e) x)) /\
  (forall e.
    match view e with
    | Empty -> m.sets e == F.empty_set
    | Singleton x -> m.sets e == F.singleton (m.value x)
    | Union x y -> m.sets e == F.union (m.sets x) (m.sets y)
    | Intersect x y -> m.sets e == F.intersect (m.sets x) (m.sets y)
    | Difference x y -> m.sets e == F.difference (m.sets x) (m.sets y)
    | Range lo hi -> m.sets e == F.range_set (m.value lo) (m.value hi)
    | Member x s -> (m.truth e <==> F.mem (m.sets s) (m.value x))
    | Size s -> m.value e == C.cardinality (m.finite s)
    | Map f s -> m.sets e == F.map_set (m.functions f) (m.sets s)
    | Filter p s -> m.sets e == F.filter_set (m.predicates p) (m.sets s)
    | Equal x y ->
      (m.truth e <==> (if get_sort x = set_sort then m.sets x == m.sets y else m.value x == m.value y))
    | ReadInt f x -> m.value e == m.functions f (m.value x)
    | ReadBool p x -> (m.truth e <==> m.predicates p (m.value x) == true)
    | Integer n -> m.value e == n
    | Add x y -> m.value e == m.value x + m.value y
    | Subtract x y -> m.value e == m.value x - m.value y
    | LessEqual x y -> (m.truth e <==> m.value x <= m.value y)
    | Conjoin x y -> (m.truth e <==> m.truth x /\ m.truth y)
    | ChooseInt c t u -> m.value e == (if I.strong_excluded_middle (m.truth c) then m.value t else m.value u)
    | ChooseSet c t u -> m.sets e == (if I.strong_excluded_middle (m.truth c) then m.sets t else m.sets u)
    | Other -> True)

let equivalent (m:model) (a b:expr) : GTot prop =
  if get_sort a = set_sort then m.sets a == m.sets b
  else if get_sort a = bool_sort then m.truth a <==> m.truth b
  else m.value a == m.value b

let rec finite_range (lo:int) (count:nat) : GTot (C.set int) (decreases count) =
  if count = 0 then C.emptyset else C.insert lo (finite_range (lo + 1) (count - 1))

val lemma_rewrite (m:model) (e r:expr)
  : Lemma (requires faithful m /\ rewrite e == Some r)
          (ensures get_sort e == get_sort r /\ equivalent m e r)

val lemma_check (m:model) (a b:expr)
  : Lemma (requires faithful m /\ check a b)
          (ensures equivalent m a b)
