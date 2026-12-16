module Z3.Seq.HigherOrderAlgebra

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module H = Z3.Seq.HigherOrderDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let lambda1 (body:expr) = Quantifier Lambda_k [S.int_sort] H.unary_sort body
let lambda2 (body:expr) = Quantifier Lambda_k [S.int_sort; S.int_sort] H.binary_sort body
let element = Var 0 S.int_sort
let first = Var 1 S.int_sort
let identity = lambda1 element
let indexed_identity = lambda2 element
let accumulator = lambda2 first
let compose (g f:expr) = lambda1 (H.selection g [H.selection f [element]])
let indexed_compose (g f:expr) =
  lambda2 (H.selection g [first; H.selection f [first; element]])
let shift (f k:expr) = lambda2 (H.selection f [C.sum [first; k]; element])
let fold_map (f g:expr) = lambda2 (H.selection f [first; H.selection g [element]])
let ternary_sort = ArraySort [S.int_sort; S.int_sort; S.int_sort] S.int_sort
let folding_indexed (f k init x:expr) =
  App (S.decl 448 "seq.fold_lefti"
    [ternary_sort; S.int_sort; S.int_sort; H.sequence_sort] S.int_sort) [f; k; init; x]

type step =
  | MapIdentity : expr -> step
  | MapCompose : expr -> expr -> expr -> step
  | MapiIdentity : expr -> expr -> step
  | MapiConcat : expr -> expr -> expr -> expr -> step
  | MapiShift : expr -> expr -> expr -> step
  | MapiCompose : expr -> expr -> expr -> step
  | FoldIdentity : expr -> expr -> step
  | FoldConcat : expr -> expr -> expr -> expr -> step
  | FoldMap : expr -> expr -> expr -> expr -> step
  | FoldiConcat : expr -> expr -> expr -> expr -> expr -> step
  | NoStep

let inspect (e:expr) =
  match H.view e with
  | H.Map g x ->
    if g = identity then MapIdentity x
    else (match H.view x with
      | H.Map f a ->
        if D.scoped [] g && D.scoped [] f then MapCompose g f a else NoStep
      | _ -> NoStep)
  | H.Mapi f k x ->
    if f = indexed_identity then MapiIdentity k x
    else (match S.view x with
      | S.Concat [a; b] ->
        if get_sort a = H.sequence_sort && get_sort b = H.sequence_sort
        then MapiConcat f k a b else NoStep
      | _ ->
        if k <> C.numeral 0 && D.scoped [] f && D.scoped [] k then MapiShift f k x
        else (match H.view x with
          | H.Mapi g j a ->
            if k = C.numeral 0 && j = C.numeral 0 &&
               D.scoped [] f && D.scoped [] g then MapiCompose f g a else NoStep
          | _ -> NoStep))
  | H.Fold f init x ->
    if f = accumulator then FoldIdentity init x
    else (match S.view x with
      | S.Concat [a; b] ->
        if get_sort a = H.sequence_sort && get_sort b = H.sequence_sort
        then FoldConcat f init a b else NoStep
      | _ ->
        (match H.view x with
         | H.Map g a ->
           if D.scoped [] f && D.scoped [] g then FoldMap f g init a else NoStep
         | _ -> NoStep))
  | _ ->
    (match e with
     | App _ [f; k; init; x] ->
       if get_sort f = ternary_sort && get_sort k = S.int_sort &&
          get_sort init = S.int_sort && get_sort x = H.sequence_sort &&
          e = folding_indexed f k init x then
         (match S.view x with
          | S.Concat [a; b] ->
            if get_sort a = H.sequence_sort && get_sort b = H.sequence_sort
            then FoldiConcat f k init a b else NoStep
          | _ -> NoStep)
       else NoStep
     | _ -> NoStep)

let result (s:step) : option expr =
  match s with
  | MapIdentity x | MapiIdentity _ x -> Some x
  | MapCompose g f x -> Some (H.mapping (compose g f) x)
  | MapiConcat f k a b ->
    Some (S.concat_expr H.sequence_sort
      [H.indexed f k a; H.indexed f (C.sum [k; C.length a]) b])
  | MapiShift f k x -> Some (H.indexed (shift f k) (C.numeral 0) x)
  | MapiCompose g f x -> Some (H.indexed (indexed_compose g f) (C.numeral 0) x)
  | FoldIdentity init _ -> Some init
  | FoldConcat f init a b -> Some (H.folding f (H.folding f init a) b)
  | FoldMap f g init x -> Some (H.folding (fold_map f g) init x)
  | FoldiConcat f k init a b ->
    Some (folding_indexed f (C.sum [k; C.length a]) (folding_indexed f k init a) b)
  | NoStep -> None
let rewrite (e:expr) = result (inspect e)
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  (get_sort x = H.sequence_sort || get_sort x = S.int_sort) &&
  (rewrite x = Some y || rewrite y = Some x)

noeq type valuation = {
  sequence: expr -> GTot (list int);
  integer: expr -> GTot int;
  boolean: expr -> GTot bool;
  unary: expr -> int -> int;
  binary: expr -> int -> int -> int;
  ternary: expr -> int -> int -> int -> int;
  bound: list int -> expr -> GTot int;
}

(* Primitive de Bruijn evaluation, application and arithmetic under a binder. *)
let binding_meaning (v:valuation) (env:list int) (e:expr) : GTot int =
  if D.scoped [] e then v.integer e
  else match e, env with
  | Var 0 s, x::_ -> if s = S.int_sort then x else v.bound env e
  | Var 1 s, _::x::_ -> if s = S.int_sort then x else v.bound env e
  | _, _ ->
    (match H.application_view e with
     | H.Unary f x ->
       if D.scoped [] f then v.unary f (v.bound env x) else v.bound env e
     | H.Binary f x y ->
       if D.scoped [] f then v.binary f (v.bound env x) (v.bound env y) else v.bound env e
     | _ ->
       (match C.integer_view e with
        | C.Sum [x; y] -> v.bound env x + v.bound env y
        | _ -> v.bound env e))
let foldi_meaning (v:valuation) (e:expr) : GTot int =
  match e with
  | App _ [f; k; init; x] ->
    if get_sort f = ternary_sort && get_sort k = S.int_sort &&
       get_sort init = S.int_sort && get_sort x = H.sequence_sort &&
       e = folding_indexed f k init x
    then Q.fold_lefti (v.ternary f) (v.integer k) (v.integer init) (v.sequence x)
    else v.integer e
  | _ -> v.integer e
let model (v:valuation) : GTot prop =
  H.model v.sequence v.integer v.boolean v.unary v.binary /\
  (forall env e. v.bound env e == binding_meaning v env e) /\
  (forall body x. v.unary (lambda1 body) x == v.bound [x] body) /\
  (forall body x y. v.binary (lambda2 body) x y == v.bound [y; x] body) /\
  (forall e. v.integer e == foldi_meaning v e)

val lemma_rewrite (v:valuation) (e out:expr)
  : Lemma (requires model v /\ rewrite e == Some out)
          (ensures get_sort out == get_sort e /\
            (get_sort e == H.sequence_sort ==> v.sequence e == v.sequence out) /\
            (get_sort e == S.int_sort ==> v.integer e == v.integer out))
val lemma_check_values (v:valuation) (x y:expr)
  : Lemma (requires model v /\ check x y)
          (ensures (get_sort x == H.sequence_sort ==> v.sequence x == v.sequence y) /\
                   (get_sort x == S.int_sort ==> v.integer x == v.integer y))
val lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (list int)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (v:valuation) (x y:expr)
  : Lemma (requires check x y /\ model v /\
      v.sequence == S.typed_sequence sigma i rho sequence_project /\
      v.integer == C.typed_integer sigma i rho integer_project /\
      (forall (s:sort) (a b:V.value base sigma s).
        (s == H.sequence_sort /\ sequence_project s a == sequence_project s b ==> a == b) /\
        (s == S.int_sort /\ integer_project s a == integer_project s b ==> a == b)))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
