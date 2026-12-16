module Z3.Seq.ReplaceAllDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module E = Z3.Seq.EqualityDispatch
module H = Z3.Seq.ConditionalDispatch
module M = Z3.Regex.MembershipDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let rec cut (#a:eqtype) (ps xs:list a)
  : Tot (option (rest:list a{L.length rest + L.length ps = L.length xs})) (decreases ps) =
  match ps,xs with
  | [],_ -> Some xs
  | p::pt,x::xt -> if p=x then cut pt xt else None
  | _ -> None
let cut_result (#a:eqtype) (ps xs:list a) : option (list a) =
  match cut ps xs with Some rest -> Some rest | None -> None
let rec replace_all (#a:eqtype) (xs ps rs:list a)
  : Tot (list a) (decreases (L.length xs)) =
  match ps with
  | [] -> xs
  | _::_ ->
    (match cut ps xs with
     | Some rest -> Q.concat rs (replace_all rest ps rs)
     | None -> (match xs with [] -> [] | x::rest -> x::replace_all rest ps rs))

let application (x p r:expr) =
  let s = get_sort x in
  App (S.decl 447 "str.replace_all" [s;s;s] s) [x;p;r]
let view (e:expr) : option (expr & expr & expr) =
  match e with
  | App _ [x;p;r] ->
    if S.sequence_sort (get_sort x) && get_sort x=get_sort p && get_sort x=get_sort r &&
       e=application x p r then Some (x,p,r) else None
  | _ -> None
type matched = | Hit : list E.piece -> matched | Miss | Undecided
let rec matching (ps xs:list E.piece) : Tot matched (decreases ps) =
  match ps,xs with
  | [],_ -> Hit xs
  | E.Element p::pt,E.Element x::xt ->
    if p=x then matching pt xt else if E.different p x then Miss else Undecided
  | E.Element _::_,[] -> Miss
  | _ -> Undecided
type token =
  | Plain : E.piece -> token
  | Residual : list E.piece -> list E.piece -> list E.piece -> token
  | Self : expr -> expr -> token
let rec plain (xs:list E.piece) : list token =
  match xs with [] -> [] | x::rest -> Plain x::plain rest
let rec replace (fuel:nat) (xs ps rs:list E.piece) : list token =
  if ps=[] || xs=[] then plain xs else if fuel=0 then [Residual xs ps rs] else
  match matching ps xs with
  | Hit rest -> L.append (plain rs) (replace (fuel-1) rest ps rs)
  | Miss ->
    (match xs with
     | [] -> []
     | E.Element x::rest -> Plain (E.Element x)::replace (fuel-1) rest ps rs
     | _ -> [Residual xs ps rs])
  | Undecided -> [Residual xs ps rs]
let self_conditional (e:expr) : option (expr & expr) =
  match H.conditional e with
  | Some (condition,yes,no) ->
    (match C.boolean_view condition with
     | C.Equal x empty ->
       if get_sort e=get_sort x && E.pieces 32 empty=[] && E.pieces 32 yes=[]
       then Some (x,no) else None
     | _ -> None)
  | _ -> None
let rec normalize (fuel:nat) (e:expr) : Tot (list token) (decreases %[fuel; 0]) =
  if fuel=0 then plain (E.pieces 32 e) else
  match view e with
  | Some (x,p,r) ->
    if p=r || E.pieces 32 p=[] then normalize (fuel-1) x
    else if x=p then [Self x r]
    else replace 32 (E.pieces 32 x) (E.pieces 32 p) (E.pieces 32 r)
  | None ->
    (match S.view e with
     | S.Concat xs -> normalize_many (fuel-1) xs
     | _ ->
       (match self_conditional e with
        | Some (x,r) -> [Self x r]
        | _ -> plain (E.pieces 32 e)))
and normalize_many (fuel:nat) (xs:list expr)
  : Tot (list token) (decreases %[fuel; 1; xs]) =
  match xs with [] -> [] | x::rest -> L.append (normalize fuel x) (normalize_many fuel rest)
let membership (e:expr) =
  match M.view e with M.Member x r -> Some (normalize 16 x,r) | _ -> None
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x=get_sort y &&
  (if S.sequence_sort (get_sort x) then
     let nx=normalize 16 x in
     let ny=normalize 16 y in
     nx=ny && (nx<>plain (E.pieces 32 x) || ny<>plain (E.pieces 32 y))
   else get_sort x=bool_sort && Some? (membership x) && membership x=membership y)

let value (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a) (t:token)
  : GTot (list a) =
  match t with
  | Plain p -> E.value v el p
  | Residual xs ps rs -> replace_all (E.word v el xs) (E.word v el ps) (E.word v el rs)
  | Self x r -> if v x=[] then [] else v r
let rec word (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a) (xs:list token)
  : GTot (list a) =
  match xs with [] -> [] | x::rest -> Q.concat (value v el x) (word v el rest)
let model (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (language:expr -> list a -> GTot bool) : GTot prop =
  E.model v el integer boolean /\ H.model v el integer boolean /\
  (forall e x p r. view e==Some (x,p,r) ==> v e==replace_all (v x) (v p) (v r)) /\
  (forall e x r. M.view e==M.Member x r ==> boolean e==language r (v x))

val lemma_identity (#a:eqtype) (xs ps:list a)
  : Lemma (replace_all xs ps ps==xs)
val lemma_self (#a:eqtype) (xs rs:list a)
  : Lemma (replace_all xs xs rs==(if xs=[] then [] else rs))
val lemma_normalize (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (language:expr -> list a -> GTot bool) (fuel:nat) (e:expr)
  : Lemma (requires model v el integer boolean language)
          (ensures word v el (normalize fuel e)==v e)
val lemma_check_values (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (language:expr -> list a -> GTot bool) (x y:expr)
  : Lemma (requires model v el integer boolean language /\ check x y)
          (ensures (S.sequence_sort (get_sort x) ==> v x==v y) /\
                   (get_sort x==bool_sort ==> boolean x==boolean y))
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (list a)))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (el:expr -> GTot a) (integer:expr -> GTot int)
    (language:expr -> list a -> GTot bool) (x y:expr)
  : Lemma (requires check x y /\
      model (S.typed_sequence sigma i rho sequence_project) el integer
            (C.typed_boolean sigma i rho boolean_project) language /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.sequence_sort s /\ sequence_project s u==sequence_project s v ==> u==v) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s==bool_sort /\ boolean_project s u==boolean_project s v ==> u==v))
    (ensures V.evaluate sigma i [] rho x==V.evaluate sigma i [] rho y)
