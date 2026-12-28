module Z3.Seq.SearchExtendedDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module R = Z3.Seq.SearchDispatch
module J = Z3.Seq.Search
module E = Z3.Seq.EqualityDispatch
module W = Z3.Seq.ReplacementDispatch
module B = Z3.Seq.BoundaryDispatch
module H = Z3.Seq.ConditionalDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let zero = C.numeral 0
let failure = C.numeral (-1)
let adjust (e:expr) =
  H.choose (B.relation B.Ge e zero) (C.sum [C.numeral 1;e]) failure
let singleton (x:expr) =
  match G.evaluate 16 x with Some [_] -> true | _ -> false
let distinct_heads (x y:expr) =
  match S.view x,S.view y with
  | S.Concat [u;_],S.Concat [v;_] ->
    (match S.view u,S.view v with S.Unit a,S.Unit b -> E.different a b | _ -> false)
  | _ -> false
let rewrite (e:expr) : option expr =
  match R.view e with
  | R.Index x y i ->
    if S.view y=S.Empty then
      Some (H.choose (B.junction true [B.relation B.Le zero i;B.relation B.Le i (C.length x)]) i failure)
    else if S.view x=S.Empty then
      Some (H.choose (B.junction true [C.equal i zero;C.equal y x]) zero failure)
    else if x=y then Some (H.choose (C.equal zero i) zero failure)
    else if singleton x && singleton y then
      Some (H.choose (B.relation B.Le i failure) failure
        (H.choose (C.equal i zero) (H.choose (C.equal x y) zero failure) failure))
    else (match S.view x with
      | S.Concat [u;tail] ->
        if not (S.Unit? (S.view u)) then None
        else if S.number i=Some 1 then Some (adjust (R.index tail y zero))
        else if S.zero i then
          let rest = adjust (R.index tail y zero) in
          Some (if distinct_heads x y then rest
                else H.choose (C.predicate C.op_prefix y x) zero rest)
        else None
      | _ -> None)
  | R.Last x y ->
    if singleton x && singleton y then Some (H.choose (C.equal x y) zero failure) else None
  | _ -> None
let value (e:expr) : option int =
  match R.view e with
  | R.Last x y ->
    (match G.evaluate 16 x,G.evaluate 16 y with
     | Some [a;b;c],Some [d] ->
       if b=d && E.different a d && E.different c d then Some 1 else None
     | _ -> None)
  | _ -> G.integer_value e
let marker_check (x y:expr) =
  match R.view x,R.view y with
  | R.Index a p i,R.Index b q j ->
    if p<>q || not (S.zero i && S.zero j) then false else
    (match G.evaluate 16 p with
     | Some [c] -> W.clear 16 c a=W.clear 16 c b
     | _ -> false)
  | _ -> false
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x=S.int_sort && get_sort y=S.int_sort &&
  (rewrite x=Some y || rewrite y=Some x ||
   (Some? (value x) && value x=value y) || marker_check x y)

let model (#a:eqtype) (v:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) : GTot prop =
  E.model v element integer boolean /\ B.model v element integer boolean /\
  (forall e. integer e==R.meaning v integer e)
val lemma_rewrite (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v element integer boolean /\ rewrite e=Some out)
          (ensures integer e==integer out)
val lemma_check_values (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v element integer boolean /\ check x y)
          (ensures integer x==integer y)
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (project:(s:sort -> V.value base sigma s -> GTot int)) (x y:expr)
  : Lemma (requires check x y /\ model sequence element integer boolean /\
      (forall e. D.scoped [] e /\ get_sort e=S.int_sort ==>
        integer e==C.typed_integer sigma i rho project e) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s=S.int_sort /\ project s u==project s v ==> u==v))
    (ensures V.evaluate sigma i [] rho x==V.evaluate sigma i [] rho y)
