module Z3.FiniteSet.EqualityDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

open Z3.Ast.Syntax
module L = FStar.List.Tot
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module F = Z3.FiniteSet.Semantics
module C = FStar.FiniteSet.Base
module X = FStar.FunctionalExtensionality

let integer_sort = SortApp IntSymbol []
let boxed_integer (s:sort) =
  match s with
  | SortApp (DatatypeSymbol _) [SortApp (ExtensionSymbol 600 0) [SortApp IntSymbol []]] -> true
  | _ -> false
let element_sort (s:sort) = s = integer_sort || boxed_integer s
let set_element (s:sort) =
  match s with SortApp FiniteSetSymbol [t] -> if element_sort t then Some t else None | _ -> None

type integer =
  | Number : n:int -> integer
  | Parameter : e:expr -> integer
  | Bound : index:nat -> integer
type set_term =
  | SetAtom : e:expr -> set_term
  | Empty
  | Singleton : x:integer -> set_term
  | Union : a:set_term -> b:set_term -> set_term
  | Intersect : a:set_term -> b:set_term -> set_term
  | Difference : a:set_term -> b:set_term -> set_term
  | Filter : predicate:formula -> domain:set_term -> set_term
and formula =
  | Boolean : b:bool -> formula
  | BooleanAtom : e:expr -> formula
  | Not : p:formula -> formula
  | And : ps:list formula -> formula
  | Or : ps:list formula -> formula
  | Implies : p:formula -> q:formula -> formula
  | IntegerEqual : a:integer -> b:integer -> formula
  | LessEqual : a:integer -> b:integer -> formula
  | SetEqual : a:set_term -> b:set_term -> formula
  | Member : x:integer -> s:set_term -> formula

let typed (f:func_decl) (args:list expr) =
  f.domain = L.map get_sort args

let rec parse_integer (e:expr) : Tot (option integer) (decreases e) =
  match e with
  | Var n s -> if element_sort s then Some (Bound n) else None
  | App f [] ->
    if f.domain = [] && element_sort f.range then
      if f.interp = None && f.int_params = [] then Some (Parameter e)
      else match f.int_params with
           | [n; 1] ->
             if f.range = integer_sort && f.interp = Some 22 && f.decl_name = "Int"
             then Some (Number n) else None
           | _ -> None
    else None
  | App f [x] ->
    if typed f [x] && f.int_params = [0; 0] &&
       ((f.interp = Some 600 && f.decl_name = "dt.constructor" &&
         f.domain = [integer_sort] && boxed_integer f.range) ||
        (f.interp = Some 603 && f.decl_name = "dt.accessor" &&
         boxed_integer (get_sort x) && f.range = integer_sort))
    then parse_integer x else None
  | _ -> None

let rec parse_set (e:expr) : Tot (option set_term) (decreases e) =
  match e with
  | App f [] ->
    if f.domain <> [] || not (Some? (set_element f.range)) then None
    else if f.interp = None && f.int_params = [] then Some (SetAtom e)
    else if f.interp = Some 400 && f.int_params = [] &&
            (f.decl_name = "seq.empty" || f.decl_name = "set.empty") then Some Empty
    else None
  | App f [x] ->
    if f.interp = Some 401 && f.decl_name = "set.singleton" &&
       f.int_params = [] && typed f [x] &&
       f.range = SortApp FiniteSetSymbol [get_sort x] then
      (match parse_integer x with Some n -> Some (Singleton n) | _ -> None)
    else None
  | App f [x; y] ->
    if not (typed f [x; y]) || f.int_params <> [] then None
    else if get_sort x = f.range && get_sort y = f.range && Some? (set_element f.range) then
      (match parse_set x, parse_set y with
       | Some a, Some b ->
         if f.interp = Some 402 && f.decl_name = "set.union" then Some (Union a b)
         else if f.interp = Some 403 && f.decl_name = "set.intersect" then Some (Intersect a b)
         else if f.interp = Some 404 && f.decl_name = "set.difference" then Some (Difference a b)
         else None
       | _, _ -> None)
    else if f.interp = Some 603 && f.decl_name = "set.filter" && get_sort y = f.range then
      (match set_element f.range, x with
       | Some t, Quantifier Lambda_k [bound] result body ->
         if bound = t && result = ArraySort [t] bool_sort then
           (match parse_formula body, parse_set y with
            | Some p, Some s -> Some (Filter p s)
            | _, _ -> None)
         else None
       | _, _ -> None)
    else None
  | _ -> None
and parse_formula (e:expr) : Tot (option formula) (decreases e) =
  if e = R.true_expr then Some (Boolean true)
  else if e = R.false_expr then Some (Boolean false)
  else match e with
  | App f args ->
    if not (typed f args) || f.range <> bool_sort || f.int_params <> [] then None
    else if f.interp = None && args = [] then Some (BooleanAtom e)
    else if f = R.and_decl args || f = R.or_decl args then
      (match parse_formulas args with
       | Some ps -> Some (if f = R.and_decl args then And ps else Or ps)
       | _ -> None)
    else (match args with
    | [a] ->
      if f = R.not_decl then
        (match parse_formula a with Some p -> Some (Not p) | _ -> None)
      else None
    | [a; b] ->
      if f = R.eq_decl (get_sort a) && get_sort a = get_sort b then
        if Some? (set_element (get_sort a)) then
          (match parse_set a, parse_set b with
           | Some x, Some y -> Some (SetEqual x y) | _, _ -> None)
        else
          (match parse_integer a, parse_integer b with
           | Some x, Some y -> Some (IntegerEqual x y) | _, _ -> None)
      else if f.interp = Some 406 && f.decl_name = "set.in" &&
              set_element (get_sort b) = Some (get_sort a) then
        (match parse_integer a, parse_set b with
         | Some x, Some s -> Some (Member x s) | _, _ -> None)
      else if f.interp = Some 15 && f.decl_name = "=>" &&
              f.domain = [bool_sort; bool_sort] then
        (match parse_formula a, parse_formula b with
         | Some p, Some q -> Some (Implies p q) | _, _ -> None)
      else if f.domain = [integer_sort; integer_sort] then
        (match parse_integer a, parse_integer b with
         | Some x, Some y ->
           if f.interp = Some 27 && f.decl_name = "<=" then Some (LessEqual x y)
           else if f.interp = Some 29 && f.decl_name = ">=" then Some (LessEqual y x)
           else if f.interp = Some 28 && f.decl_name = "<" then Some (Not (LessEqual y x))
           else if f.interp = Some 30 && f.decl_name = ">" then Some (Not (LessEqual x y))
           else None
         | _, _ -> None)
      else None
    | _ -> None)
  | _ -> None
and parse_formulas (es:list expr) : Tot (option (list formula)) (decreases es) =
  match es with
  | [] -> Some []
  | e :: rest ->
    match parse_formula e, parse_formulas rest with
    | Some p, Some ps -> Some (p :: ps)
    | _, _ -> None

let rec ground (s:set_term) : Tot (option (list int)) (decreases s) =
  match s with
  | Empty -> Some []
  | Singleton (Number n) -> Some [n]
  | Union a b | Intersect a b | Difference a b ->
    (match ground a, ground b with
     | Some xs, Some ys ->
       (match s with
        | Union _ _ -> Some (L.append xs ys)
        | Intersect _ _ -> Some (L.filter (fun x -> L.mem x ys) xs)
        | _ -> Some (L.filter (fun x -> not (L.mem x ys)) xs))
     | _, _ -> None)
  | _ -> None

let same_ground (xs ys:list int) =
  L.for_all (fun x -> L.mem x ys) xs && L.for_all (fun y -> L.mem y xs) ys
let independent (x:integer) = match x with Bound _ -> false | _ -> true

let point (p:formula) : option integer =
  match p with
  | IntegerEqual (Bound 0) x | IntegerEqual x (Bound 0) ->
    if independent x then Some x else None
  | And [LessEqual x (Bound 0); LessEqual (Bound 0) y]
  | And [LessEqual (Bound 0) y; LessEqual x (Bound 0)] ->
    if x = y && independent x then Some x else None
  | _ -> None

let reduce (p:formula) : option formula =
  match p with
  | SetEqual Empty (Singleton _) | SetEqual (Singleton _) Empty -> Some (Boolean false)
  | SetEqual (Filter _ Empty) Empty | SetEqual Empty (Filter _ Empty) -> Some (Boolean true)
  | SetEqual (Filter (BooleanAtom b) s) t ->
    if s = t then Some (Or [BooleanAtom b; SetEqual s Empty]) else None
  | SetEqual (Filter (Implies (BooleanAtom b) q) s) t ->
    if s = t then Some (Or [Not (BooleanAtom b); SetEqual (Filter q s) s]) else None
  | SetEqual (Filter (Or [BooleanAtom b; q]) s) t ->
    if s = t then Some (Or [BooleanAtom b; SetEqual (Filter q s) s]) else None
  | SetEqual (Filter (SetEqual (Filter (LessEqual (Bound 0) (Bound 1)) (SetAtom a)) (SetAtom b)) (SetAtom c)) Empty ->
    if a = b && b = c then Some (SetEqual (SetAtom a) Empty) else None
  | SetEqual (Filter q s) Empty ->
    (match point q with Some x -> Some (Not (Member x s)) | _ -> None)
  | SetEqual a b ->
    (match ground a, ground b with
     | Some xs, Some ys -> Some (Boolean (same_ground xs ys))
     | _, _ -> None)
  | _ -> None

let check (a b:expr) =
  if not (Some? (expression_budget 128 a) && Some? (expression_budget 128 b) &&
          D.scoped [] a && D.scoped [] b && get_sort a = bool_sort && get_sort b = bool_sort)
  then false
  else match parse_formula a, parse_formula b with
       | Some p, Some q -> reduce p = Some q || reduce q = Some p
       | _, _ -> false

noeq type model = {
  integers: expr -> GTot int;
  booleans: expr -> GTot prop;
  finite: expr -> GTot (C.set int)
}

let value (m:model) (env:list int) (x:integer) : GTot int =
  match x with
  | Number n -> n
  | Parameter e -> m.integers e
  | Bound n -> (match L.nth env n with Some v -> v | _ -> 0)

let finite_set (s:C.set int) : F.fset int = X.on int (fun x -> C.mem x s == true)

let rec meaning_set (m:model) (env:list int) (s:set_term) : GTot (F.fset int) (decreases s) =
  match s with
  | SetAtom e -> finite_set (m.finite e)
  | Empty -> F.empty_set
  | Singleton x -> F.singleton (value m env x)
  | Union a b -> F.union (meaning_set m env a) (meaning_set m env b)
  | Intersect a b -> F.intersect (meaning_set m env a) (meaning_set m env b)
  | Difference a b -> F.difference (meaning_set m env a) (meaning_set m env b)
  | Filter p a ->
    X.on int (fun x -> F.mem (meaning_set m env a) x /\ meaning m (x :: env) p)
and meaning (m:model) (env:list int) (p:formula) : GTot prop (decreases p) =
  match p with
  | Boolean b -> b == true
  | BooleanAtom e -> m.booleans e
  | Not p -> ~(meaning m env p)
  | And ps -> meanings m env true ps
  | Or ps -> meanings m env false ps
  | Implies p q -> meaning m env p ==> meaning m env q
  | IntegerEqual a b -> value m env a == value m env b
  | LessEqual a b -> value m env a <= value m env b
  | SetEqual a b -> meaning_set m env a == meaning_set m env b
  | Member x s -> F.mem (meaning_set m env s) (value m env x)
and meanings (m:model) (env:list int) (conjunction:bool) (ps:list formula)
  : GTot prop (decreases ps) =
  match ps with
  | [] -> conjunction == true
  | p :: rest ->
    if conjunction then meaning m env p /\ meanings m env conjunction rest
    else meaning m env p \/ meanings m env conjunction rest

let expression_meaning (m:model) (e:expr) : GTot prop =
  match parse_formula e with Some p -> meaning m [] p | _ -> False

val lemma_ground (m:model) (env:list int) (s:set_term) (xs:list int)
  : Lemma (requires ground s == Some xs)
          (ensures forall x. F.mem (meaning_set m env s) x <==> L.mem x xs)
val lemma_reduce (m:model) (env:list int) (p q:formula)
  : Lemma (requires reduce p == Some q)
          (ensures meaning m env p <==> meaning m env q)
val lemma_check (m:model) (a b:expr)
  : Lemma (requires check a b)
          (ensures expression_meaning m a <==> expression_meaning m b)
