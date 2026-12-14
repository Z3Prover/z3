module Z3.Seq.RewriteDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module D = Z3.Ast.Scope
module Q = Z3.Seq.Semantics
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let op_seq_concat = 413
let op_seq_length = 414
let op_seq_extract = 415
let op_seq_at = 416
let int_sort = SortApp IntSymbol []

let sequence_sort (s:sort) =
  valid_sort s && (match s with SortApp SeqSymbol [_] -> true | _ -> false)
let element_sort (s:sort) = match s with SortApp SeqSymbol [t] -> t | _ -> bool_sort
let decl (tag:int) (name:string) (ss:list sort) (s:sort) : func_decl =
  { decl_name = name; domain = ss; range = s; interp = Some tag; int_params = [] }
let seq_name (s:sort) (string_name sequence_name:string) =
  if s = SortApp SeqSymbol [SortApp CharSymbol []] then string_name else sequence_name
let empty_expr (s:sort) = App (decl op_seq_empty "seq.empty" [] s) []
let same_sorts (s:sort) (xs:list expr) = L.for_all (fun x -> get_sort x = s) xs

type shape =
  | Empty
  | Unit : expr -> shape
  | Concat : list expr -> shape
  | Extract : expr -> expr -> expr -> shape
  | At : expr -> expr -> shape
  | Opaque : expr -> shape

let view (e:expr) : shape =
  match e with
  | App f xs ->
    if not (sequence_sort f.range) then Opaque e
    else if f = decl op_seq_empty "seq.empty" [] f.range && xs = [] then Empty
    else if f = decl op_seq_concat (seq_name f.range "str.++" "seq.++")
                       (L.map get_sort xs) f.range && same_sorts f.range xs
    then Concat xs
    else (match xs with
      | [x] ->
        if get_sort x = element_sort f.range &&
           f = decl op_seq_unit "seq.unit" [element_sort f.range] f.range
        then Unit x else Opaque e
      | [x; i] ->
        if get_sort x = f.range && get_sort i = int_sort &&
           f = decl op_seq_at (seq_name f.range "str.at" "seq.at") [f.range; int_sort] f.range
        then At x i else Opaque e
      | [x; i; n] ->
        if get_sort x = f.range && get_sort i = int_sort && get_sort n = int_sort &&
           f = decl op_seq_extract (seq_name f.range "str.substr" "seq.extract")
                      [f.range; int_sort; int_sort] f.range
        then Extract x i n else Opaque e
      | _ -> Opaque e)
  | _ -> Opaque e

let literal (e:expr) : option int =
  match e with
  | App f [] ->
    (match f.int_params with
     | [n; 1] -> if f = { (decl op_num_rational "Int" [] int_sort) with int_params = [n; 1] }
                 then Some n else None
     | _ -> None)
  | _ -> None
let number (e:expr) : option int =
  match literal e with
  | Some n -> Some n
  | None ->
    (match e with
     | App f [x] ->
       if f = decl op_arith_sub "-" [int_sort] int_sort && get_sort x = int_sort
       then (match literal x with Some n -> Some (-n) | None -> None) else None
     | _ -> None)
let length_of (e x:expr) =
  let s = get_sort x in
  sequence_sort s &&
  e = App (decl op_seq_length (seq_name s "str.len" "seq.len") [s] int_sort) [x]
let zero (e:expr) = number e = Some 0
let negative (e:expr) = match number e with Some n -> n < 0 | _ -> false
let positive (e:expr) = match number e with Some n -> n > 0 | _ -> false
let nonpositive (e:expr) = match number e with Some n -> n <= 0 | _ -> false

let rec strip_empty (xs:list expr) : Tot (list expr) =
  match xs with [] -> [] | x :: rest ->
    if view x = Empty then strip_empty rest else x :: strip_empty rest
let concat_expr (s:sort) (xs:list expr) =
  match xs with
  | [] -> empty_expr s
  | [x] -> x
  | _ -> App (decl op_seq_concat (seq_name s "str.++" "seq.++") (L.map get_sort xs) s) xs
let at_expr (s:sort) (x i:expr) =
  App (decl op_seq_at (seq_name s "str.at" "seq.at") [s; int_sort] s) [x; i]

let rewrite (e:expr) : option expr =
  match view e with
  | Concat xs -> Some (concat_expr (get_sort e) (strip_empty xs))
  | Extract x i n ->
    if view x = Empty || negative i || nonpositive n || (Unit? (view x) && positive i)
    then Some (empty_expr (get_sort e))
    else if zero i && (length_of n x || (Unit? (view x) && positive n)) then Some x
    else if number n = Some 1 then Some (at_expr (get_sort e) x i)
    else None
  | At x i ->
    if view x = Empty || negative i || ((Unit? (view x) || At? (view x)) && positive i)
    then Some (empty_expr (get_sort e))
    else if (Unit? (view x) || At? (view x)) && zero i then Some x else None
  | _ -> None

let check (a b:expr) =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b && get_sort a = get_sort b &&
  sequence_sort (get_sort a) && (rewrite a = Some b || rewrite b = Some a)

let rec concat_values (#a:Type) (v:expr -> GTot (Q.seq a)) (xs:list expr)
  : GTot (Q.seq a) =
  match xs with [] -> [] | x :: rest -> Q.concat (v x) (concat_values v rest)
let meaning (#a:Type) (s:shape) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) : GTot (Q.seq a) =
  match s with
  | Empty -> []
  | Unit x -> [element x]
  | Concat xs -> concat_values v xs
  | Extract x i n -> Q.extract (v x) (integer i) (integer n)
  | At x i -> Q.at (v x) (integer i)
  | Opaque e -> v e
let integer_meaning (#a:Type) (v:expr -> GTot (Q.seq a))
    (integer:expr -> GTot int) (e:expr) : GTot int =
  match number e with
  | Some n -> n
  | None ->
    (match e with
     | App _ [x] -> if length_of e x then Q.len (v x) else integer e
     | _ -> integer e)
let model (#a:Type) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) : GTot prop =
  (forall e. v e == meaning (view e) v element integer) /\
  (forall e. integer e == integer_meaning v integer e)

val lemma_rewrite (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (e out:expr)
  : Lemma (requires model v element integer /\ rewrite e == Some out)
          (ensures v e == v out)
val lemma_check_sequence (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (x y:expr)
  : Lemma (requires model v element integer /\ check x y)
          (ensures v x == v y)

let typed_sequence (#a:Type) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (Q.seq a))) (e:expr)
  : GTot (Q.seq a) =
  if D.scoped [] e then project (get_sort e) (V.evaluate sigma i [] rho e) else []
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (Q.seq a)))
    (element:expr -> GTot a) (integer:expr -> GTot int) (x y:expr)
  : Lemma (requires check x y /\ model (typed_sequence sigma i rho project) element integer /\
      (forall (s:sort) (u v:V.value base sigma s).
        sequence_sort s /\ project s u == project s v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
