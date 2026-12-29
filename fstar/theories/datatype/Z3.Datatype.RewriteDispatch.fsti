module Z3.Datatype.RewriteDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module L = FStar.List.Tot
module B = Z3.Bool.Syntax
module T = Z3.Bool.TruthTable
module D = Z3.Ast.Scope

let integer_sort = SortApp IntSymbol []
type schema = { owner:nat; first:nat; second:option nat }
let domains (n:nat) = if n = 0 then [] else if n = 1 then [integer_sort] else [integer_sort; integer_sort]
let carrier (s:schema) =
  let first = SortApp (ExtensionSymbol 600 0) (domains s.first) in
  SortApp (DatatypeSymbol s.owner)
    (match s.second with None -> [first] | Some n -> [first; SortApp (ExtensionSymbol 600 1) (domains n)])
let width (ss:list sort) : option nat =
  if ss = [] then Some 0 else if ss = [integer_sort] then Some 1
  else if ss = [integer_sort; integer_sort] then Some 2 else None
let schema_of (t:sort) : option schema =
  match t with
  | SortApp (DatatypeSymbol owner) [SortApp (ExtensionSymbol 600 0) xs] ->
    (match width xs with Some n -> Some {owner=owner; first=n; second=None} | None -> None)
  | SortApp (DatatypeSymbol owner)
      [SortApp (ExtensionSymbol 600 0) xs; SortApp (ExtensionSymbol 600 1) ys] ->
    (match width xs, width ys with
     | Some n, Some m -> Some {owner=owner; first=n; second=Some m}
     | _, _ -> None)
  | _ -> None
let arity (s:schema) (c:int) =
  if c = 0 then s.first else match s.second with Some n -> n | None -> 0
type operation = | Make | SymbolicIs | Is | Read | Write
type view = { shape:schema; op:operation; constructor:int; field:nat }
let declaration (f:func_decl) (args:list expr) : option view =
  let target = if f.interp = Some 800 then f.range
               else match f.domain with s :: _ -> s | _ -> bool_sort in
  match schema_of target, f.int_params with
  | Some s, [(c:int); (n:int)] ->
    if c < 0 || c > 1 || (c = 1 && s.second = None) || n < 0 ||
       not (sorts_match args f.domain) then None
    else
      let candidate op = Some {shape=s; op=op; constructor=c; field=n} in
      if f.interp = Some 800 && f.decl_name = "dt.constructor" && n = 0 &&
         f.domain = domains (arity s c) && f.range = carrier s
      then candidate Make
      else if (f.interp = Some 801 || f.interp = Some 802) && n = 0 &&
         f.decl_name = (if f.interp = Some 801 then "dt.symbolic-is" else "dt.is") &&
         f.domain = [carrier s] && f.range = bool_sort
      then candidate (if f.interp = Some 801 then SymbolicIs else Is)
      else if f.interp = Some 803 && f.decl_name = "dt.accessor" &&
         f.domain = [carrier s] && f.range = integer_sort && n < arity s c
      then candidate Read
      else if f.interp = Some 804 && f.decl_name = "dt.update" &&
         f.domain = [carrier s; integer_sort] && f.range = carrier s && n < arity s c
      then candidate Write
      else None
  | _, _ -> None

type scalar =
  | ScalarAtom : e:expr -> scalar
  | FieldAtom : e:expr -> n:nat -> scalar
  | Project : c:int -> n:nat -> d:datum -> scalar
and datum =
  | DataAtom : e:expr -> datum
  | Construct : c:int -> fields:list scalar -> datum
  | Update : c:int -> n:nat -> d:datum -> v:scalar -> datum
type formula =
  | BooleanAtom : e:expr -> formula
  | Boolean : b:bool -> formula
  | Recognize : c:int -> d:datum -> formula
  | ScalarEqual : a:scalar -> b:scalar -> formula
  | DataEqual : a:datum -> b:datum -> formula
  | Conjunction : xs:list formula -> formula

let opaque_data (s:schema) (e:expr) : datum =
  match s.second with
  | Some _ -> DataAtom e
  | None -> Construct 0
      (if s.first = 0 then [] else if s.first = 1 then [FieldAtom e 0]
       else [FieldAtom e 0; FieldAtom e 1])
let rec parse_scalar (s:schema) (e:expr) : Tot scalar (decreases e) =
  match e with
  | App f [d] ->
    (match declaration f [d] with
     | Some v ->
       if v.shape = s && v.op = Read then Project v.constructor v.field (parse_data s d)
       else ScalarAtom e
     | _ -> ScalarAtom e)
  | _ -> ScalarAtom e
and parse_data (s:schema) (e:expr) : Tot datum (decreases e) =
  match e with
  | App f args ->
    (match declaration f args with
     | Some v ->
       if v.shape <> s then opaque_data s e
       else (match v.op, args with
             | Make, _ -> Construct v.constructor (parse_fields s args)
             | Write, [d; x] -> Update v.constructor v.field (parse_data s d) (parse_scalar s x)
             | _, _ -> opaque_data s e)
     | None -> opaque_data s e)
  | _ -> opaque_data s e
and parse_fields (s:schema) (es:list expr) : Tot (list scalar) (decreases es) =
  match es with [] -> [] | e :: rest -> parse_scalar s e :: parse_fields s rest

let rec parse_formula (s:schema) (e:expr) : Tot formula (decreases e) =
  match e with
  | App f args ->
    let recognized =
      match declaration f args, args with
      | Some v, [d] ->
        if v.shape = s && (v.op = Is || v.op = SymbolicIs)
        then Some (Recognize v.constructor (parse_data s d)) else None
      | _, _ -> None in
    (match recognized with
     | Some result -> result
     | None ->
       if f = Z3.Proof.Clause.eq_decl integer_sort then
         (match args with [a; b] -> ScalarEqual (parse_scalar s a) (parse_scalar s b) | _ -> BooleanAtom e)
       else if f = Z3.Proof.Clause.eq_decl (carrier s) then
         (match args with [a; b] -> DataEqual (parse_data s a) (parse_data s b) | _ -> BooleanAtom e)
       else match B.native_bool_op f args with
       | T.BTrue -> Boolean true
       | T.BFalse -> Boolean false
       | T.BNary T.And -> Conjunction (parse_formulas s args)
       | _ -> BooleanAtom e)
  | _ -> BooleanAtom e
and parse_formulas (s:schema) (es:list expr) : Tot (list formula) (decreases es) =
  match es with [] -> [] | e :: rest -> parse_formula s e :: parse_formulas s rest

let rec replace (#a:Type0) (n:nat) (v:a) (xs:list a) : Tot (list a) (decreases xs) =
  match xs with [] -> [] | x :: rest -> if n = 0 then v :: rest else x :: replace (n - 1) v rest
let rec at (n:nat) (xs:list int) : Tot int (decreases xs) =
  match xs with [] -> 0 | x :: rest -> if n = 0 then x else at (n - 1) rest
let rec recognize (c:int) (d:datum) : Tot formula (decreases d) =
  match d with
  | Construct tag _ -> Boolean (c = tag)
  | Update _ _ base _ -> recognize c base
  | _ -> Recognize c d
let rec conjoin (xs:list formula) : Tot formula (decreases xs) =
  match xs with
  | [] -> Boolean true
  | Boolean false :: _ -> Boolean false
  | Boolean true :: rest -> conjoin rest
  | x :: rest ->
    (match conjoin rest with
     | Boolean false -> Boolean false
     | Boolean true -> x
     | tail -> Conjunction [x; tail])
let rec field_equalities (xs ys:list scalar) : Tot (list formula) (decreases xs) =
  match xs, ys with
  | x :: rest, y :: tail ->
    (if x = y then Boolean true else ScalarEqual x y) :: field_equalities rest tail
  | _, _ -> []
let rec normalize_scalar (x:scalar) : Tot scalar (decreases x) =
  match x with
  | Project c n d ->
    let d = normalize_data d in
    (match d with
     | Construct tag xs ->
       if c = tag && n < L.length xs then L.index xs n else Project c n d
     | _ -> Project c n d)
  | _ -> x
and normalize_data (d:datum) : Tot datum (decreases d) =
  match d with
  | Construct c xs -> Construct c (normalize_fields xs)
  | Update c n base v ->
    let base = normalize_data base in
    let v = normalize_scalar v in
    (match base with
     | Construct tag xs -> Construct tag (if c = tag then replace n v xs else xs)
     | _ -> Update c n base v)
  | _ -> d
and normalize_fields (xs:list scalar) : Tot (list scalar) (decreases xs) =
  match xs with [] -> [] | x :: rest -> normalize_scalar x :: normalize_fields rest
let rec normalize_formula (f:formula) : Tot formula (decreases f) =
  match f with
  | Recognize c d -> recognize c (normalize_data d)
  | ScalarEqual a b ->
    let a = normalize_scalar a in
    let b = normalize_scalar b in
    if a = b then Boolean true else ScalarEqual a b
  | DataEqual a b ->
    let a = normalize_data a in
    let b = normalize_data b in
    if a = b then Boolean true
    else (match a, b with
          | Construct c xs, Construct d ys ->
            if c <> d || L.length xs <> L.length ys then Boolean false
            else conjoin (field_equalities xs ys)
          | _, _ -> DataEqual a b)
  | Conjunction xs -> conjoin (normalize_formulas xs)
  | _ -> f
and normalize_formulas (xs:list formula) : Tot (list formula) (decreases xs) =
  match xs with [] -> [] | x :: rest -> normalize_formula x :: normalize_formulas rest

type data_value = { tag:int; fields:list int }
noeq type model = {
  integers:expr -> GTot int;
  fields:expr -> nat -> GTot int;
  datatypes:expr -> GTot data_value;
  booleans:expr -> GTot bool;
  fallback:int -> nat -> data_value -> GTot int;
}
let rec eval_scalar (m:model) (x:scalar) : GTot int (decreases x) =
  match x with
  | ScalarAtom e -> m.integers e
  | FieldAtom e n -> m.fields e n
  | Project c n d ->
    let value = eval_data m d in
    if value.tag = c then at n value.fields else m.fallback c n value
and eval_data (m:model) (d:datum) : GTot data_value (decreases d) =
  match d with
  | DataAtom e -> m.datatypes e
  | Construct c xs -> {tag=c; fields=eval_fields m xs}
  | Update c n base v ->
    let value = eval_data m base in
    if value.tag = c then {value with fields=replace n (eval_scalar m v) value.fields} else value
and eval_fields (m:model) (xs:list scalar) : GTot (list int) (decreases xs) =
  match xs with [] -> [] | x :: rest -> eval_scalar m x :: eval_fields m rest
let rec eval_formula (m:model) (f:formula) : GTot bool (decreases f) =
  match f with
  | BooleanAtom e -> m.booleans e
  | Boolean b -> b
  | Recognize c d -> (eval_data m d).tag = c
  | ScalarEqual a b -> eval_scalar m a = eval_scalar m b
  | DataEqual a b -> eval_data m a = eval_data m b
  | Conjunction xs -> eval_formulas m xs
and eval_formulas (m:model) (xs:list formula) : GTot bool (decreases xs) =
  match xs with [] -> true | x :: rest -> eval_formula m x && eval_formulas m rest

let rec find_schema (es:list expr) : Tot (option schema) (decreases es) =
  match es with
  | [] -> None
  | e :: rest ->
    (match e with
     | App f args ->
       (match declaration f args with
        | Some v -> Some v.shape
        | None -> (match find_schema args with Some s -> Some s | None -> find_schema rest))
     | _ -> find_schema rest)
let check_with (s:schema) (a b:expr) : bool =
  if get_sort a <> get_sort b then false
  else if get_sort a = integer_sort then normalize_scalar (parse_scalar s a) = normalize_scalar (parse_scalar s b)
  else if get_sort a = carrier s then normalize_data (parse_data s a) = normalize_data (parse_data s b)
  else if get_sort a = bool_sort then normalize_formula (parse_formula s a) = normalize_formula (parse_formula s b)
  else false
let check (a b:expr) : bool =
  D.scoped [] a && D.scoped [] b && Some? (arguments_budget 64 [a; b]) &&
  (match find_schema [a; b] with Some s -> check_with s a b | None -> false)

val lemma_normalize_scalar (m:model) (x:scalar)
  : Lemma (eval_scalar m (normalize_scalar x) == eval_scalar m x)
val lemma_normalize_data (m:model) (d:datum)
  : Lemma (eval_data m (normalize_data d) == eval_data m d)
val lemma_normalize_formula (m:model) (f:formula)
  : Lemma (eval_formula m (normalize_formula f) == eval_formula m f)
val lemma_check (m:model) (a b:expr)
  : Lemma (requires check a b)
          (ensures D.scoped [] a /\ D.scoped [] b /\
            (exists s. check_with s a b /\
              (if get_sort a = integer_sort
               then eval_scalar m (parse_scalar s a) == eval_scalar m (parse_scalar s b)
               else if get_sort a = carrier s
               then eval_data m (parse_data s a) == eval_data m (parse_data s b)
               else eval_formula m (parse_formula s a) == eval_formula m (parse_formula s b))))
