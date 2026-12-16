module Z3.Seq.ReplacementDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module E = Z3.Seq.EqualityDispatch
module B = Z3.Seq.BoundaryDispatch
module H = Z3.Seq.ConditionalDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

type token =
  | Plain : E.piece -> token
  | Residual : list E.piece -> list E.piece -> list E.piece -> token
  | Tail : expr -> token
let rec plain (xs:list E.piece) : list token =
  match xs with [] -> [] | x::rest -> Plain x :: plain rest
let rec strip (ps xs:list E.piece) : Tot (option (list E.piece)) (decreases ps) =
  match ps,xs with
  | [],_ -> Some xs
  | p::pt,x::xt -> if p=x then strip pt xt else None
  | _ -> None
let rec replace (fuel:nat) (xs ps rs:list E.piece) : list token =
  if fuel=0 then [Residual xs ps rs] else
  match strip ps xs with
  | Some rest -> L.append (plain rs) (plain rest)
  | None ->
    (match xs,ps with
     | E.Element x::xt,E.Element y::_ ->
       if E.different x y then Plain (E.Element x)::replace (fuel-1) xt ps rs
       else [Residual xs ps rs]
     | [],E.Element _::_ -> []
     | _ -> [Residual xs ps rs])
let first_at (source needle:expr) =
  match S.view needle with S.At x i -> x=source && S.number i=Some 0 | _ -> false
let tail_extract (source i n:expr) =
  S.number i=Some 1 && C.integer_view n=C.Length source
let rec normalize (fuel:nat) (e:expr) : Tot (list token) (decreases %[fuel; 0]) =
  if fuel=0 then plain (E.pieces 32 e) else
  match S.view e with
  | S.Concat xs -> normalize_many (fuel-1) xs
  | S.Replace x p r ->
    if first_at x p && E.pieces 32 r=[] then [Tail x]
    else replace 32 (E.pieces 32 x) (E.pieces 32 p) (E.pieces 32 r)
  | S.Extract x i n ->
    if tail_extract x i n then [Tail x] else plain (E.pieces 32 e)
  | _ -> plain (E.pieces 32 e)
and normalize_many (fuel:nat) (xs:list expr)
  : Tot (list token) (decreases %[fuel; 1; xs]) =
  match xs with [] -> [] | x::rest -> L.append (normalize fuel x) (normalize_many fuel rest)

type mask =
  | Opaque : expr -> mask
  | Join : list mask -> mask
  | Window : mask -> expr -> expr -> mask
let harmless (c p r:expr) =
  match G.evaluate 16 p,G.evaluate 16 r with
  | Some [x],Some [y] -> E.different c x && E.different c y
  | _ -> false
let rec clear (fuel:nat) (c e:expr) : Tot mask (decreases %[fuel; 0]) =
  if fuel=0 then Opaque e else
  match S.view e with
  | S.Replace x p r -> if harmless c p r then clear (fuel-1) c x else Opaque e
  | S.Concat xs -> Join (clear_many (fuel-1) c xs)
  | S.Extract x i n -> Window (clear (fuel-1) c x) i n
  | _ -> Opaque e
and clear_many (fuel:nat) (c:expr) (xs:list expr)
  : Tot (list mask) (decreases %[fuel; 1; xs]) =
  match xs with [] -> [] | x::rest -> clear fuel c x::clear_many fuel c rest
let containment (e:expr) : option (expr & mask) =
  match C.boolean_view e with
  | C.Contains x y ->
    (match G.evaluate 16 y with Some [c] -> Some (c,clear 16 c x) | _ -> None)
  | _ -> None
let rewrite_boundary (e:expr) : option expr =
  match C.boolean_view e with
  | C.Prefix a b | C.Suffix a b ->
    (match S.view a with
     | S.Replace x p r ->
       if x = r && p = b then
         Some (C.predicate (if C.Prefix? (C.boolean_view e) then C.op_prefix else C.op_suffix) x b)
       else None
     | _ -> None)
  | _ -> None
let rewrite_window (e:expr) : option expr =
  match S.view e with
  | S.Replace x p r ->
    (match S.view x, S.view p with
     | S.Concat [u;v], S.Concat [w;_] ->
       (match S.view u, S.view v with
        | S.Unit a, S.Unit b ->
          if v = w && E.different a b then
            Some (H.choose (C.equal v p) (S.concat_expr (get_sort e) [u;r]) x)
          else None
        | _,_ -> None)
     | _,_ -> None)
  | _ -> None
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x=get_sort y &&
  (if S.sequence_sort (get_sort x) then
     let nx = normalize 16 x in
     let ny = normalize 16 y in
     nx=ny && (nx<>plain (E.pieces 32 x) || ny<>plain (E.pieces 32 y))
   else get_sort x=bool_sort &&
     ((Some? (containment x) && containment x=containment y) ||
      rewrite_boundary x=Some y || rewrite_boundary y=Some x))
let check_window (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x=get_sort y &&
  S.sequence_sort (get_sort x) &&
  (rewrite_window x=Some y || rewrite_window y=Some x)

let value (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a) (t:token)
  : GTot (Q.seq a) =
  match t with
  | Plain p -> E.value v el p
  | Residual xs ps rs -> Q.semantic_replace (E.word v el xs) (E.word v el ps) (E.word v el rs)
  | Tail x -> Q.drop (v x) 1
let rec word (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a) (xs:list token)
  : GTot (Q.seq a) =
  match xs with [] -> [] | x::rest -> Q.concat (value v el x) (word v el rest)
let rec mark (#a:eqtype) (c:a) (xs:Q.seq a) : Q.seq bool =
  match xs with [] -> [] | x::rest -> (x=c)::mark c rest
let rec mask_value (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (c:expr) (m:mask) : GTot (Q.seq bool) (decreases m) =
  match m with
  | Opaque e -> mark (el c) (v e)
  | Join xs -> mask_values v el integer c xs
  | Window m i n -> Q.extract (mask_value v el integer c m) (integer i) (integer n)
and mask_values (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (c:expr) (xs:list mask) : GTot (Q.seq bool) (decreases xs) =
  match xs with
  | [] -> []
  | x::rest -> Q.concat (mask_value v el integer c x) (mask_values v el integer c rest)
let model = E.model

let logical_not (x:expr) =
  App (S.decl Z3.Ast.Tags.op_not "not" [bool_sort] bool_sort) [x]
let rewrite_prefix (e:expr) : option expr =
  match C.boolean_view e with
  | C.Prefix x y ->
    (match S.view y with
     | S.Replace source p r ->
       if source = x && r = x then
         (match G.evaluate 16 p with
          | Some [_] ->
            Some (B.junction false
              [logical_not (C.predicate C.op_contains x p); C.predicate C.op_prefix p x])
          | _ -> None)
       else None
     | _ -> None)
  | _ -> None
let check_prefix (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x=bool_sort && get_sort y=bool_sort &&
  (rewrite_prefix x=Some y || rewrite_prefix y=Some x)
let rewrite_suffix (e:expr) : option expr =
  match C.boolean_view e with
  | C.Suffix y x ->
    (match S.view y with
     | S.Replace source p r ->
       if source=x && G.evaluate 16 r=Some [] then
         (match G.evaluate 16 p with
          | Some [_] ->
            Some (B.junction false
              [logical_not (C.predicate C.op_contains x p); C.predicate C.op_prefix p x])
          | _ -> None)
       else None
     | _ -> None)
  | _ -> None
let check_suffix (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x=bool_sort && get_sort y=bool_sort &&
  (rewrite_suffix x=Some y || rewrite_suffix y=Some x)
let prefix_model (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) : GTot prop =
  model v el integer boolean /\
  (forall e. get_sort e == bool_sort ==> boolean (logical_not e) == not (boolean e))

let rewrite_length (e:expr) : option expr =
  match C.integer_view e with
  | C.Length x ->
    (match S.view x with
     | S.Replace source p r ->
       (match G.evaluate 16 p, G.evaluate 16 r with
        | Some ps, Some rs ->
          if L.length ps = L.length rs then Some (C.length source) else None
        | _, _ -> None)
     | _ -> None)
  | _ -> None
let check_length (x y:expr) =
  get_sort x=S.int_sort && get_sort y=S.int_sort &&
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y &&
  (rewrite_length x=Some y || rewrite_length y=Some x)

val lemma_normalize (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (fuel:nat) (e:expr)
  : Lemma (requires model v el integer boolean)
          (ensures word v el (normalize fuel e)==v e)
val lemma_clear (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (fuel:nat) (c e:expr)
  : Lemma (requires model v el integer boolean)
          (ensures mask_value v el integer c (clear fuel c e)==mark (el c) (v e))
val lemma_check_values (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model v el integer boolean /\ check x y)
          (ensures (S.sequence_sort (get_sort x) ==> v x==v y) /\
                   (get_sort x==bool_sort ==> boolean x==boolean y))
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (Q.seq a)))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (el:expr -> GTot a) (integer:expr -> GTot int) (x y:expr)
  : Lemma (requires check x y /\
      model (S.typed_sequence sigma i rho sequence_project) el integer
            (C.typed_boolean sigma i rho boolean_project) /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.sequence_sort s /\ sequence_project s u==sequence_project s v ==> u==v) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s==bool_sort /\ boolean_project s u==boolean_project s v ==> u==v))
    (ensures V.evaluate sigma i [] rho x==V.evaluate sigma i [] rho y)
val lemma_check_window_values (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v el integer boolean /\ H.model v el integer boolean /\
      check_window x y)
    (ensures v x==v y)
val lemma_check_window (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (Q.seq a)))
    (boolean:expr -> GTot bool) (el:expr -> GTot a) (integer:expr -> GTot int)
    (x y:expr)
  : Lemma (requires check_window x y /\
      model (S.typed_sequence sigma i rho sequence_project) el integer boolean /\
      H.model (S.typed_sequence sigma i rho sequence_project) el integer boolean /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.sequence_sort s /\ sequence_project s u==sequence_project s v ==> u==v))
    (ensures V.evaluate sigma i [] rho x==V.evaluate sigma i [] rho y)

val lemma_check_length_values (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v el integer boolean /\ check_length x y)
          (ensures integer x==integer y)
val lemma_check_length (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (project:(s:sort -> V.value base sigma s -> GTot int)) (x y:expr)
  : Lemma (requires check_length x y /\ model sequence el integer boolean /\
      (forall e. D.scoped [] e /\ get_sort e==S.int_sort ==>
        integer e==C.typed_integer sigma i rho project e) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s==S.int_sort /\ project s u==project s v ==> u==v))
    (ensures V.evaluate sigma i [] rho x==V.evaluate sigma i [] rho y)

val lemma_check_prefix_values (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires prefix_model v el integer boolean /\ check_prefix x y)
    (ensures boolean x==boolean y)
val lemma_check_prefix (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (el:expr -> GTot a) (integer:expr -> GTot int)
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool)) (x y:expr)
  : Lemma (requires check_prefix x y /\
      prefix_model sequence el integer (C.typed_boolean sigma i rho boolean_project) /\
      (forall (u v:V.value base sigma bool_sort).
        boolean_project bool_sort u==boolean_project bool_sort v ==> u==v))
    (ensures V.evaluate sigma i [] rho x==V.evaluate sigma i [] rho y)
val lemma_check_suffix_values (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires prefix_model v el integer boolean /\ check_suffix x y)
    (ensures boolean x==boolean y)
