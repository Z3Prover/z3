module Z3.Seq.FoldSummaryDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module H = Z3.Seq.HigherOrderDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let function_sort (s:sort) = ArraySort [s; S.int_sort] s
let binary_lambda (s:sort) (body:expr) =
  Quantifier Lambda_k [s; S.int_sort] (function_sort s) body
let folding (s:sort) (f init x:expr) =
  App (S.decl 436 "seq.fold_left" [function_sort s; s; H.sequence_sort] s) [f; init; x]
let fold_view (e:expr) : option (sort & expr & expr & expr) =
  match e with
  | App _ [f; init; x] ->
    let s = get_sort init in
    if get_sort f = function_sort s && get_sort x = H.sequence_sort &&
       e = folding s f init x then Some (s, f, init, x) else None
  | _ -> None
let element = Var 0 S.int_sort
let accumulator (s:sort) = Var 1 s
let unit (x:expr) =
  App (S.decl op_seq_unit "seq.unit" [S.int_sort] H.sequence_sort) [x]
let append_body (t:expr) =
  S.concat_expr H.sequence_sort [accumulator H.sequence_sort; unit t]
let add_body (c:expr) (flipped:bool) =
  C.sum (if flipped then [c; accumulator S.int_sort] else [accumulator S.int_sort; c])
let conjunction (a b:expr) =
  App (S.decl op_and "and" [bool_sort; bool_sort] bool_sort) [a; b]
let and_body (p:expr) (flipped:bool) =
  if flipped then conjunction p (accumulator bool_sort)
  else conjunction (accumulator bool_sort) p
let choose (p x y:expr) =
  App (S.decl op_ite "if" [bool_sort; bool_sort; bool_sort] bool_sort) [p; x; y]
let ternary_sort = ArraySort [S.int_sort; S.int_sort; S.int_sort] S.int_sort
let ternary_lambda (body:expr) =
  Quantifier Lambda_k [S.int_sort; S.int_sort; S.int_sort] ternary_sort body
let indexed_body (flipped:bool) = add_body (Var 2 S.int_sort) flipped
let indexed (f k init x:expr) =
  App (S.decl 448 "seq.fold_lefti"
    [ternary_sort; S.int_sort; S.int_sort; H.sequence_sort] S.int_sort) [f; k; init; x]
let divide (a b:expr) =
  App (S.decl op_idiv "div" [S.int_sort; S.int_sort] S.int_sort) [a; b]
let indexed_result (k init x:expr) =
  let n = C.length x in
  let triangle = divide (S.multiply_expr n (C.subtract n (C.numeral 1))) (C.numeral 2) in
  C.sum [init; C.sum [S.multiply_expr n (C.numeral 0);
    S.multiply_expr (C.numeral 1) (C.sum [S.multiply_expr n k; triangle])]]

type step =
  | AppendMap : expr -> expr -> expr -> step
  | AddConstant : expr -> bool -> expr -> expr -> step
  | AndConstant : expr -> bool -> expr -> expr -> step
  | AddIndices : bool -> expr -> expr -> expr -> step
  | NoStep

let inspect (e:expr) : step =
  match fold_view e with
  | Some (s, f, init, x) ->
    (match f with
     | Quantifier Lambda_k _ _ body ->
       if f <> binary_lambda s body then NoStep
       else if s = H.sequence_sort then
         (match S.view body with
          | S.Concat [_; u] ->
            (match S.view u with
             | S.Unit t ->
               if body = append_body t && get_sort t = S.int_sort &&
                  D.scoped [S.int_sort] t then AppendMap t init x else NoStep
             | _ -> NoStep)
          | _ -> NoStep)
       else if s = S.int_sort then
         (match C.integer_view body with
          | C.Sum [a; b] ->
            if a = accumulator s && get_sort b = S.int_sort && D.scoped [] b
            then AddConstant b false init x
            else if b = accumulator s && get_sort a = S.int_sort && D.scoped [] a
            then AddConstant a true init x else NoStep
          | _ -> NoStep)
       else if s = bool_sort then
         (match body with
          | App _ [a; b] ->
            if body <> conjunction a b then NoStep
            else if a = accumulator s && get_sort b = bool_sort && D.scoped [] b
            then AndConstant b false init x
            else if b = accumulator s && get_sort a = bool_sort && D.scoped [] a
            then AndConstant a true init x else NoStep
          | _ -> NoStep)
       else NoStep
     | _ -> NoStep)
  | None ->
    (match e with
     | App _ [f; k; init; x] ->
       if get_sort k = S.int_sort && get_sort init = S.int_sort &&
          get_sort x = H.sequence_sort && e = indexed f k init x then
         if f = ternary_lambda (indexed_body false) then AddIndices false k init x
         else if f = ternary_lambda (indexed_body true) then AddIndices true k init x
         else NoStep
       else NoStep
     | _ -> NoStep)
let result (s:step) : option expr =
  match s with
  | AppendMap t init x ->
    Some (S.concat_expr H.sequence_sort
      [init; if t = element then x else H.mapping (Quantifier Lambda_k [S.int_sort] H.unary_sort t) x])
  | AddConstant c _ init x -> Some (C.sum [init; S.multiply_expr (C.length x) c])
  | AndConstant p _ init x ->
    Some (if init = C.truth false then init else
      choose (C.equal x (S.empty_expr H.sequence_sort)) init (conjunction init p))
  | AddIndices _ k init x -> Some (indexed_result k init x)
  | NoStep -> None
let rewrite (e:expr) = result (inspect e)
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  (get_sort x = H.sequence_sort || get_sort x = S.int_sort || get_sort x = bool_sort) &&
  (rewrite x = Some y || rewrite y = Some x)

noeq type valuation = {
  sequence: expr -> GTot (list int);
  integer: expr -> GTot int;
  boolean: expr -> GTot bool;
  unary: expr -> int -> int;
  binary: expr -> int -> int -> int;
  ternary: expr -> int -> int -> int -> int;
  sequence_function: expr -> list int -> int -> list int;
  boolean_function: expr -> bool -> int -> bool;
  integer_bound: list int -> expr -> GTot int;
  sequence_bound: list int -> int -> expr -> GTot (list int);
  boolean_bound: bool -> int -> expr -> GTot bool;
}

let integer_binding (v:valuation) (env:list int) (e:expr) : GTot int =
  if D.scoped [] e then v.integer e
  else match e, env with
  | Var 0 s, x::_ -> if s = S.int_sort then x else v.integer_bound env e
  | Var 1 s, _::x::_ -> if s = S.int_sort then x else v.integer_bound env e
  | Var 2 s, _::_::x::_ -> if s = S.int_sort then x else v.integer_bound env e
  | _, _ ->
    (match C.integer_view e with
     | C.Sum xs -> C.sum_values (v.integer_bound env) xs
     | _ -> v.integer_bound env e)
let sequence_binding (v:valuation) (acc:list int) (x:int) (e:expr) : GTot (list int) =
  if D.scoped [] e then v.sequence e
  else if e = accumulator H.sequence_sort then acc
  else S.meaning (S.view e) (v.sequence_bound acc x) (v.integer_bound [x]) (v.integer_bound [x])
let boolean_binding (v:valuation) (acc:bool) (x:int) (e:expr) : GTot bool =
  if D.scoped [] e then v.boolean e
  else if e = accumulator bool_sort then acc
  else match e with
  | App _ [a; b] ->
    if e = conjunction a b then v.boolean_bound acc x a && v.boolean_bound acc x b
    else v.boolean_bound acc x e
  | _ -> v.boolean_bound acc x e
let sequence_meaning (v:valuation) (e:expr) : GTot (list int) =
  match fold_view e with
  | Some (s, f, init, x) ->
    if s = H.sequence_sort then Q.fold_left (v.sequence_function f) (v.sequence init) (v.sequence x)
    else v.sequence e
  | None -> v.sequence e
let integer_meaning (v:valuation) (e:expr) : GTot int =
  match e with
  | App _ [f; k; init; x] ->
    if get_sort f = ternary_sort && get_sort k = S.int_sort && get_sort init = S.int_sort &&
       get_sort x = H.sequence_sort && e = indexed f k init x
    then Q.fold_lefti (v.ternary f) (v.integer k) (v.integer init) (v.sequence x)
    else v.integer e
  | App _ [a; b] ->
    if get_sort a = S.int_sort && get_sort b = S.int_sort && e = divide a b && v.integer b > 0
    then v.integer a / v.integer b else v.integer e
  | _ -> v.integer e
let boolean_meaning (v:valuation) (e:expr) : GTot bool =
  match fold_view e with
  | Some (s, f, init, x) ->
    if s = bool_sort then Q.fold_left (v.boolean_function f) (v.boolean init) (v.sequence x)
    else v.boolean e
  | None ->
    (match e with
     | App _ [a; b] ->
       if get_sort a = bool_sort && get_sort b = bool_sort && e = conjunction a b
       then v.boolean a && v.boolean b else v.boolean e
     | App _ [p; x; y] ->
       if get_sort p = bool_sort && get_sort x = bool_sort && get_sort y = bool_sort &&
          e = choose p x y then (if v.boolean p then v.boolean x else v.boolean y)
       else v.boolean e
     | _ -> v.boolean e)
let model (v:valuation) : GTot prop =
  H.model v.sequence v.integer v.boolean v.unary v.binary /\
  (forall e. v.sequence e == sequence_meaning v e) /\
  (forall e. v.integer e == integer_meaning v e) /\
  (forall e. v.boolean e == boolean_meaning v e) /\
  (forall env e. v.integer_bound env e == integer_binding v env e) /\
  (forall acc x e. v.sequence_bound acc x e == sequence_binding v acc x e) /\
  (forall acc x e. v.boolean_bound acc x e == boolean_binding v acc x e) /\
  (forall body x. v.unary (Quantifier Lambda_k [S.int_sort] H.unary_sort body) x ==
    v.integer_bound [x] body) /\
  (forall body acc x. v.binary (binary_lambda S.int_sort body) acc x ==
    v.integer_bound [x; acc] body) /\
  (forall body k acc x. v.ternary (ternary_lambda body) k acc x ==
    v.integer_bound [x; acc; k] body) /\
  (forall body acc x. v.sequence_function (binary_lambda H.sequence_sort body) acc x ==
    v.sequence_bound acc x body) /\
  (forall body acc x. v.boolean_function (binary_lambda bool_sort body) acc x ==
    v.boolean_bound acc x body)

val lemma_rewrite (v:valuation) (e out:expr)
  : Lemma (requires model v /\ rewrite e == Some out)
          (ensures get_sort out == get_sort e /\
            (get_sort e == H.sequence_sort ==> v.sequence e == v.sequence out) /\
            (get_sort e == S.int_sort ==> v.integer e == v.integer out) /\
            (get_sort e == bool_sort ==> v.boolean e == v.boolean out))
val lemma_check_values (v:valuation) (x y:expr)
  : Lemma (requires model v /\ check x y)
          (ensures (get_sort x == H.sequence_sort ==> v.sequence x == v.sequence y) /\
                   (get_sort x == S.int_sort ==> v.integer x == v.integer y) /\
                   (get_sort x == bool_sort ==> v.boolean x == v.boolean y))

val lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (list int)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (v:valuation) (x y:expr)
  : Lemma (requires check x y /\ model v /\
      v.sequence == S.typed_sequence sigma i rho sequence_project /\
      v.integer == C.typed_integer sigma i rho integer_project /\
      v.boolean == C.typed_boolean sigma i rho boolean_project /\
      (forall (s:sort) (a b:V.value base sigma s).
        (s == H.sequence_sort /\ sequence_project s a == sequence_project s b ==> a == b) /\
        (s == S.int_sort /\ integer_project s a == integer_project s b ==> a == b) /\
        (s == bool_sort /\ boolean_project s a == boolean_project s b ==> a == b)))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
