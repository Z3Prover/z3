module Z3.Seq.FoldDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module H = Z3.Seq.HigherOrderDispatch
module N = Z3.Seq.HigherOrderAlgebra
module B = Z3.Seq.BoundaryDispatch
module I = Z3.Seq.ConditionalDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let function_sort (s:sort) = ArraySort [s; S.int_sort] s
let lambda (s:sort) (body:expr) = Quantifier Lambda_k [s; S.int_sort] (function_sort s) body
let folding (s:sort) (f seed xs:expr) =
  App (S.decl 436 "seq.fold_left" [function_sort s; s; H.sequence_sort] s) [f; seed; xs]
let view (e:expr) : option (sort & expr & expr & expr) =
  match e with
  | App _ [f; seed; xs] ->
    let s = get_sort seed in
    if (s = H.sequence_sort || s = bool_sort) && get_sort f = function_sort s &&
       get_sort xs = H.sequence_sort && e = folding s f seed xs
    then Some (s, f, seed, xs) else None
  | _ -> None
let body (s:sort) (f:expr) =
  match f with
  | Quantifier Lambda_k _ _ e -> if f = lambda s e then Some e else None
  | _ -> None
let append_body (g:expr) =
  S.concat_expr H.sequence_sort [Var 1 H.sequence_sort; H.unit g]
let and_body (p:expr) = B.junction true [Var 1 bool_sort; p]
let add_body (k:expr) = C.sum [N.first; k]

type step =
  | Append : expr -> expr -> expr -> step
  | Add : expr -> expr -> expr -> step
  | Meet : expr -> expr -> expr -> step
  | NoStep
let inspect (e:expr) =
  match view e with
  | Some (s, f, seed, xs) ->
    (match body s f with
     | Some b ->
       if s = H.sequence_sort then
         (match S.view b with
          | S.Concat [acc; unit] ->
            (match S.view unit with
             | S.Unit g ->
               if acc = Var 1 H.sequence_sort && get_sort g = S.int_sort &&
                  D.scoped [S.int_sort] g then Append g seed xs else NoStep
             | _ -> NoStep)
          | _ -> NoStep)
       else
         (match B.boolean_view b with
          | B.Junction true [acc; p] ->
            if acc = Var 1 bool_sort && D.scoped [] p then Meet p seed xs else NoStep
          | _ -> NoStep)
     | _ -> NoStep)
  | _ ->
    (match H.view e with
     | H.Fold f seed xs ->
       (match body S.int_sort f with
        | Some b ->
          (match C.integer_view b with
           | C.Sum [a; k] ->
             if a = N.first && D.scoped [] k then Add k seed xs
             else if k = N.first && D.scoped [] a then Add a seed xs else NoStep
           | _ -> NoStep)
        | _ -> NoStep)
     | _ -> NoStep)
let result (s:step) =
  match s with
  | Append g seed xs ->
    Some (S.concat_expr H.sequence_sort
      [seed; if g = N.element then xs else H.mapping (N.lambda1 g) xs])
  | Add k seed xs -> Some (C.sum [seed; S.multiply_expr (C.length xs) k])
  | Meet p seed xs ->
    if seed = C.truth false then Some seed
    else Some (I.choose (C.equal xs (S.empty_expr H.sequence_sort)) seed (B.junction true [seed; p]))
  | NoStep -> None
let rewrite (e:expr) = result (inspect e)
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  (get_sort x = H.sequence_sort || get_sort x = S.int_sort || get_sort x = bool_sort) &&
  (rewrite x = Some y || rewrite y = Some x)

noeq type valuation = {
  core: N.valuation;
  sequence_function: expr -> list int -> int -> list int;
  boolean_function: expr -> bool -> int -> bool;
  bound_sequence: expr -> list int -> int -> GTot (list int);
  bound_boolean: expr -> bool -> int -> GTot bool;
  bound_integer: expr -> list int -> int -> GTot int;
}

(* Primitive mixed-binder evaluation, with weakening for accumulator-free terms. *)
let sequence_binding (v:valuation) (e:expr) (acc:list int) (x:int) : GTot (list int) =
  if D.scoped [] e then v.core.sequence e
  else if e = Var 1 H.sequence_sort then acc
  else match S.view e with
  | S.Concat [a; b] -> Q.concat (v.bound_sequence a acc x) (v.bound_sequence b acc x)
  | S.Unit g -> [v.bound_integer g acc x]
  | _ -> v.bound_sequence e acc x
let boolean_binding (v:valuation) (e:expr) (acc:bool) (x:int) : GTot bool =
  if D.scoped [] e then v.core.boolean e
  else if e = Var 1 bool_sort then acc
  else match B.boolean_view e with
  | B.Junction true [a; b] -> v.bound_boolean a acc x && v.bound_boolean b acc x
  | _ -> v.bound_boolean e acc x
let sequence_meaning (v:valuation) (e:expr) : GTot (list int) =
  match view e with
  | Some (s, f, seed, xs) ->
    if s = H.sequence_sort then
      Q.fold_left (v.sequence_function f) (v.core.sequence seed) (v.core.sequence xs)
    else v.core.sequence e
  | _ -> v.core.sequence e
let boolean_meaning (v:valuation) (e:expr) : GTot bool =
  match view e with
  | Some (s, f, seed, xs) ->
    if s = bool_sort then
      Q.fold_left (v.boolean_function f) (v.core.boolean seed) (v.core.sequence xs)
    else v.core.boolean e
  | _ ->
    (match I.conditional e with
     | Some (condition, x, y) ->
       if get_sort e = bool_sort then
         (if v.core.boolean condition then v.core.boolean x else v.core.boolean y)
       else v.core.boolean e
     | _ -> B.boolean_meaning v.core.integer v.core.boolean e)
let model (v:valuation) : GTot prop =
  N.model v.core /\
  (forall e acc x. v.bound_sequence e acc x == sequence_binding v e acc x) /\
  (forall e acc x. v.bound_boolean e acc x == boolean_binding v e acc x) /\
  (forall e acc x. D.scoped [S.int_sort] e ==>
    v.bound_integer e acc x == v.core.bound [x] e) /\
  (forall b acc x. v.sequence_function (lambda H.sequence_sort b) acc x ==
    v.bound_sequence b acc x) /\
  (forall b acc x. v.boolean_function (lambda bool_sort b) acc x ==
    v.bound_boolean b acc x) /\
  (forall e. v.core.sequence e == sequence_meaning v e) /\
  (forall e. v.core.boolean e == boolean_meaning v e)

val lemma_rewrite (v:valuation) (e out:expr)
  : Lemma (requires model v /\ rewrite e == Some out)
    (ensures get_sort e == get_sort out /\
      (get_sort e == H.sequence_sort ==> v.core.sequence e == v.core.sequence out) /\
      (get_sort e == S.int_sort ==> v.core.integer e == v.core.integer out) /\
      (get_sort e == bool_sort ==> v.core.boolean e == v.core.boolean out))
val lemma_check_values (v:valuation) (x y:expr)
  : Lemma (requires model v /\ check x y)
    (ensures (get_sort x == H.sequence_sort ==> v.core.sequence x == v.core.sequence y) /\
      (get_sort x == S.int_sort ==> v.core.integer x == v.core.integer y) /\
      (get_sort x == bool_sort ==> v.core.boolean x == v.core.boolean y))
val lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (list int)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (v:valuation) (x y:expr)
  : Lemma (requires check x y /\ model v /\
      v.core.sequence == S.typed_sequence sigma i rho sequence_project /\
      v.core.integer == C.typed_integer sigma i rho integer_project /\
      v.core.boolean == C.typed_boolean sigma i rho boolean_project /\
      (forall (s:sort) (a b:V.value base sigma s).
        (s == H.sequence_sort /\ sequence_project s a == sequence_project s b ==> a == b) /\
        (s == S.int_sort /\ integer_project s a == integer_project s b ==> a == b) /\
        (s == bool_sort /\ boolean_project s a == boolean_project s b ==> a == b)))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)

let lambda3 (b:expr) =
  Quantifier Lambda_k [S.int_sort;S.int_sort;S.int_sort] N.ternary_sort b
let index_variable = Var 2 S.int_sort
let indexed_body = C.sum [N.first;index_variable]
let divide (x y:expr) =
  App (S.decl Z3.Ast.Tags.op_idiv "div" [S.int_sort;S.int_sort] S.int_sort) [x;y]
let triangular (n:expr) =
  divide (S.multiply_expr n (C.subtract n (C.numeral 1))) (C.numeral 2)
let indexed_result (start seed xs:expr) =
  let n = C.length xs in
  C.sum [seed;C.sum [S.multiply_expr n (C.numeral 0);
    S.multiply_expr (C.numeral 1) (C.sum [S.multiply_expr n start;triangular n])]]
let indexed_view (e:expr) =
  match e with
  | App _ [f;start;seed;xs] ->
    if f=lambda3 indexed_body && get_sort start=S.int_sort && get_sort seed=S.int_sort &&
       get_sort xs=H.sequence_sort && e=N.folding_indexed f start seed xs
    then Some (start,seed,xs) else None
  | _ -> None
let indexed_rewrite (e:expr) =
  match indexed_view e with
  | Some (start,seed,xs) -> Some (indexed_result start seed xs)
  | _ -> None
let check_indexed (x y:expr) =
  get_sort x=S.int_sort && get_sort y=S.int_sort &&
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y &&
  (indexed_rewrite x=Some y || indexed_rewrite y=Some x)
noeq type indexed_valuation = {
  indexed_core: N.valuation;
  indexed_bound: list int -> expr -> GTot int;
}
let indexed_binding (v:indexed_valuation) (env:list int) (e:expr) : GTot int =
  if D.scoped [] e then v.indexed_core.integer e
  else match e,env with
  | Var 0 s, x::_ | Var 1 s, _::x::_ | Var 2 s, _::_::x::_ ->
    if s=S.int_sort then x else v.indexed_bound env e
  | _,_ ->
    (match C.integer_view e with
     | C.Sum [a;b] -> v.indexed_bound env a+v.indexed_bound env b
     | _ -> v.indexed_bound env e)
let division_meaning (integer:expr -> GTot int) (e:expr) : GTot int =
  match e with
  | App _ [x;y] ->
    if get_sort x=S.int_sort && get_sort y=S.int_sort &&
       e=divide x y && integer y>0 then integer x / integer y else integer e
  | _ -> integer e
let indexed_model (v:indexed_valuation) : GTot prop =
  N.model v.indexed_core /\
  (forall env e. v.indexed_bound env e==indexed_binding v env e) /\
  (forall b idx acc el.
    v.indexed_core.ternary (lambda3 b) idx acc el==v.indexed_bound [el;acc;idx] b) /\
  (forall e. v.indexed_core.integer e==division_meaning v.indexed_core.integer e)
val lemma_check_indexed_values (v:indexed_valuation) (x y:expr)
  : Lemma (requires indexed_model v /\ check_indexed x y)
    (ensures v.indexed_core.integer x==v.indexed_core.integer y)
