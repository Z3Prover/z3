module Z3.Seq.EqualityDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module B = Z3.Seq.BoundaryDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

type piece = | Atom : expr -> piece | Element : expr -> piece
let rec elements (xs:list expr) : Tot (list piece) =
  match xs with [] -> [] | x::rest -> Element x :: elements rest
let rec pieces (fuel:nat) (e:expr) : Tot (list piece) (decreases %[fuel; 0]) =
  if fuel = 0 then [Atom e] else
  match G.literal e with
  | Some xs -> elements xs
  | None ->
    (match S.view e with
     | S.Empty -> []
     | S.Unit x -> [Element x]
     | S.Concat xs ->
       let out = pieces_many (fuel-1) xs in
       if L.length out <= 512 then out else [Atom e]
     | _ -> [Atom e])
and pieces_many (fuel:nat) (xs:list expr)
  : Tot (list piece) (decreases %[fuel; 1; xs]) =
  match xs with [] -> [] | x::rest -> L.append (pieces fuel x) (pieces_many fuel rest)

let rec strip (xs ys:list piece) : Tot (list piece & list piece) (decreases xs) =
  match xs, ys with
  | x::xt, y::yt -> if x = y then strip xt yt else xs,ys
  | _ -> xs,ys
let trim (xs ys:list piece) =
  let a,b = strip xs ys in
  let c,d = strip (L.rev a) (L.rev b) in
  L.rev c,L.rev d
let literal_key (e:expr) : option (int & int) =
  match S.number e with
  | Some n -> Some (0,n)
  | None ->
    (match e with
     | App f [] ->
       (match f.int_params with
        | [n] -> if G.valid_character n && e = G.character n then Some (1,n) else None
        | _ -> None)
     | _ -> None)
let different (x y:expr) =
  get_sort x = get_sort y &&
  (match literal_key x, literal_key y with
   | Some (k,n), Some (j,m) -> k = j && n <> m
   | _ -> false)

type condition =
  | Truth : bool -> condition
  | ElementEqual : expr -> expr -> condition
  | WordEqual : list piece -> list piece -> condition
  | Prefix : list piece -> list piece -> condition
  | Member : expr -> list piece -> condition
  | Contains : list piece -> list piece -> condition
  | Both : condition -> condition -> condition
  | Either : condition -> condition -> condition
  | Opaque : expr -> condition
let both (x y:condition) =
  match x,y with
  | Truth false,_ | _,Truth false -> Truth false
  | Truth true,_ -> y
  | _,Truth true -> x
  | _ -> Both x y
let either (x y:condition) =
  match x,y with
  | Truth true,_ | _,Truth true -> Truth true
  | Truth false,_ -> y
  | _,Truth false -> x
  | _ -> Either x y
let element_equal (x y:expr) =
  if x = y then Truth true
  else if different x y then Truth false else ElementEqual x y
let singleton_gap (before after x y:expr) =
  both (WordEqual [Atom before] [])
    (both (WordEqual [Atom after] []) (element_equal x y))
let rec equality (fuel:nat) (xs ys:list piece) : Tot condition =
  if fuel = 0 then WordEqual xs ys else
  let a,b = trim xs ys in
  match a,b with
  | [],[] -> Truth true
  | Element _::_,[] | [],Element _::_ -> Truth false
  | Element x::xt,Element y::yt ->
    let head = element_equal x y in
    if head = Truth false then head else both head (equality (fuel-1) xt yt)
  | [Element x],[Atom before;Element y;Atom after]
  | [Atom before;Element y;Atom after],[Element x] ->
    singleton_gap before after x y
  | [Atom before;Element x;Atom after],[Element y;Element z]
  | [Element y;Element z],[Atom before;Element x;Atom after] ->
    if different x y && different x z then Truth false else WordEqual a b
  | p::q::rest,r::s::tail ->
    if p=s && q=r then both (WordEqual [p;q] [r;s]) (equality (fuel-1) rest tail)
    else WordEqual a b
  | _ -> WordEqual a b
let rec prefix (fuel:nat) (xs ys:list piece) : Tot condition =
  if fuel = 0 then Prefix xs ys else
  let a,b = strip xs ys in
  match a,b with
  | [],_ -> Truth true
  | _,[] -> equality fuel a []
  | Element x::xt,Element y::yt ->
    let head = element_equal x y in
    if head = Truth false then head else both head (prefix (fuel-1) xt yt)
  | _ -> Prefix a b

let rec contains (fuel:nat) (xs ys:list expr) : Tot (option bool) =
  if fuel = 0 then None else
  match prefix 32 (elements ys) (elements xs) with
  | Truth true -> Some true
  | Truth false ->
    (match xs with [] -> Some false | _::rest -> contains (fuel-1) rest ys)
  | _ -> None

let rec prune (xs:list piece) (needle:expr) : Tot (list piece) =
  match xs with
  | [] -> []
  | Element x::rest ->
    if different x needle then prune rest needle else Element x::prune rest needle
  | Atom x::rest -> Atom x::prune rest needle
let member (xs:list piece) (needle:expr) =
  let rest = prune xs needle in
  if rest = [] then Truth false else Member needle rest
let rec contains_parts (fuel:nat) (xs ys:list piece) : Tot condition =
  if fuel = 0 then Contains xs ys else
  match xs with
  | [] -> equality 32 ys []
  | Element _::rest ->
    either (prefix 32 ys xs) (contains_parts (fuel-1) rest ys)
  | _ -> Contains xs ys
let contains_condition (xs ys:list piece) (e:expr) =
  match ys with
  | [] -> Truth true
  | Element needle::rest ->
    let out = member xs needle in
    if rest = [] || out = Truth false then out else Opaque e
  | _ -> contains_parts 32 xs ys

let element_equality (e:expr) : option (expr & expr) =
  match e with
  | App _ [x;y] ->
    if get_sort x = get_sort y && (get_sort x = S.int_sort || get_sort x = G.char_sort) &&
       e = C.equal x y then Some (x,y) else None
  | _ -> None
let rec normalize (fuel:nat) (e:expr) : Tot condition (decreases %[fuel; 0]) =
  if fuel = 0 then Opaque e else
  match C.boolean_view e with
  | C.Constant b -> Truth b
  | C.Equal x y -> equality 32 (pieces 32 x) (pieces 32 y)
  | C.Prefix x y -> prefix 32 (pieces 32 x) (pieces 32 y)
  | C.Contains x y ->
    (match G.evaluate 16 x, G.evaluate 16 y with
     | Some xs,Some ys ->
       (match contains 512 xs ys with Some b -> Truth b | _ -> Opaque e)
     | _ -> contains_condition (pieces 32 x) (pieces 32 y) e)
  | _ ->
    (match element_equality e with
     | Some (x,y) -> element_equal x y
     | None ->
       (match B.boolean_view e with
        | B.Junction true xs -> normalize_many (fuel-1) xs
        | B.Junction false xs -> normalize_any (fuel-1) xs
        | _ -> Opaque e))
and normalize_many (fuel:nat) (xs:list expr) : Tot condition (decreases %[fuel; 1; xs]) =
  match xs with
  | [] -> Truth true
  | x::rest ->
    let head = normalize fuel x in
    if head = Truth false then head else both head (normalize_many fuel rest)
and normalize_any (fuel:nat) (xs:list expr) : Tot condition (decreases %[fuel; 1; xs]) =
  match xs with
  | [] -> Truth false
  | x::rest ->
    let head = normalize fuel x in
    if head = Truth true then head else either head (normalize_any fuel rest)
let rec same (x y:condition) : Tot bool (decreases x) =
  match x,y with
  | Truth a,Truth b -> a = b
  | ElementEqual a b,ElementEqual c d -> (a=c && b=d) || (a=d && b=c)
  | WordEqual a b,WordEqual c d -> (a=c && b=d) || (a=d && b=c)
  | Prefix a b,Prefix c d -> a=c && b=d
  | Member a b,Member c d -> a=c && b=d
  | Contains a b,Contains c d -> a=c && b=d
  | Both a b,Both c d -> same a c && same b d
  | Either a b,Either c d -> same a c && same b d
  | Opaque a,Opaque b -> a=b
  | _ -> false
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y &&
  get_sort x = bool_sort && get_sort y = bool_sort &&
  same (normalize 16 x) (normalize 16 y)

let value (#a:Type) (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a) (p:piece)
  : GTot (Q.seq a) =
  match p with Atom e -> sequence e | Element e -> [element e]
let rec word (#a:Type) (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (xs:list piece) : GTot (Q.seq a) =
  match xs with [] -> [] | x::rest -> Q.concat (value sequence element x) (word sequence element rest)
let rec meaning (#a:eqtype) (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (boolean:expr -> GTot bool) (c:condition) : GTot bool =
  match c with
  | Truth b -> b
  | ElementEqual x y -> element x = element y
  | WordEqual xs ys -> word sequence element xs = word sequence element ys
  | Prefix xs ys -> Q.semantic_prefix (word sequence element xs) (word sequence element ys)
  | Member x xs -> Q.semantic_contains (word sequence element xs) [element x]
  | Contains xs ys -> Q.semantic_contains (word sequence element xs) (word sequence element ys)
  | Both x y -> meaning sequence element boolean x && meaning sequence element boolean y
  | Either x y -> meaning sequence element boolean x || meaning sequence element boolean y
  | Opaque e -> boolean e
let model (#a:eqtype) (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) : GTot prop =
  G.model sequence element integer boolean /\
  (forall e. boolean e == B.boolean_meaning integer boolean e) /\
  (forall e x y. element_equality e == Some (x,y) ==>
    boolean e == (element x = element y)) /\
  (forall x y. different x y ==> element x <> element y)

val lemma_normalize (#a:eqtype) (sequence:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (e:expr)
  : Lemma (requires model sequence element integer boolean)
          (ensures meaning sequence element boolean (normalize fuel e) == boolean e)
val lemma_check_values (#a:eqtype) (sequence:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model sequence element integer boolean /\ check x y)
          (ensures boolean x == boolean y)
val lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (project:(s:sort -> V.value base sigma s -> GTot bool)) (x y:expr)
  : Lemma (requires check x y /\ model sequence element integer boolean /\
      (forall e. D.scoped [] e /\ get_sort e == bool_sort ==>
        boolean e == C.typed_boolean sigma i rho project e) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == bool_sort /\ project s u == project s v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)

let real_numeral (e:expr) : option (int & pos) =
  match e with
  | App f [] ->
    if f.decl_name<>"Real" || f.domain<>[] || f.range<>SortApp RealSymbol [] ||
       f.interp<>Some op_num_rational then None
    else (match f.int_params with [n;d] -> if d>0 then Some (n,d) else None | _ -> None)
  | _ -> None
let real_different (x y:expr) =
  match real_numeral x,real_numeral y with
  | Some (n,d),Some (m,k) -> n*k<>m*d
  | _,_ -> false
let real_units_different (e:expr) =
  match C.boolean_view e with
  | C.Equal x y ->
    (match S.view x,S.view y with S.Unit a,S.Unit b -> real_different a b | _,_ -> false)
  | _ -> false
let check_real (x y:expr) =
  get_sort x=bool_sort && get_sort y=bool_sort &&
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y &&
  ((real_units_different x && y=C.truth false) || (real_units_different y && x=C.truth false))

open FStar.Real
let real_model (#a:eqtype) (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (project:a -> GTot real) : GTot prop =
  model sequence element integer boolean /\
  (forall (e:expr) (n:int) (d:pos).
    real_numeral e=Some (n,d) ==> project (element e)==of_int n /. of_int d)
val lemma_check_real_values (#a:eqtype) (sequence:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (project:a -> GTot real) (x y:expr)
  : Lemma (requires real_model sequence element integer boolean project /\ check_real x y)
    (ensures boolean x==boolean y)
