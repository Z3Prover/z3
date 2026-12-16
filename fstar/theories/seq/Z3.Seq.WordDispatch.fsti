module Z3.Seq.WordDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module P = Z3.Seq.PredicateDispatch
module G = Z3.Seq.GroundDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let word_sort (s:sort) =
  s = G.string_sort || s = SortApp SeqSymbol [S.int_sort]
type piece =
  | Chunk : expr -> piece
  | Letter : expr -> piece
let rec expand (fuel:nat) (e:expr) : Tot (option (list piece)) (decreases %[fuel; 0]) =
  if fuel = 0 || not (word_sort (get_sort e)) then None else
  match G.literal e with
  | Some xs -> Some (L.map Letter xs)
  | None ->
    (match S.view e with
     | S.Empty -> Some []
     | S.Unit x -> Some [Letter x]
     | S.Concat xs -> expand_many (fuel - 1) xs
     | _ -> Some [Chunk e])
and expand_many (fuel:nat) (xs:list expr)
  : Tot (option (list piece)) (decreases %[fuel; 1; xs]) =
  match xs with
  | [] -> Some []
  | x :: rest ->
    (match expand fuel x, expand_many fuel rest with
     | Some a, Some b ->
       if L.length a + L.length b <= 512 then Some (Q.concat a b) else None
     | _, _ -> None)
let character_code (e:expr) : option int =
  match e with
  | App f [] ->
    (match f.int_params with
     | [n] -> if G.valid_character n && e = G.character n then Some n else None
     | _ -> None)
  | _ -> None
let compare_elements (x y:expr) : option bool =
  if get_sort x <> get_sort y then None
  else if x = y then Some true
  else if get_sort x = S.int_sort then
    (match S.number x, S.number y with Some a, Some b -> Some (a = b) | _, _ -> None)
  else
    (match character_code x, character_code y with
     | Some a, Some b -> Some (a = b)
     | _, _ -> None)
type condition =
  | Constant : bool -> condition
  | ElementEqual : expr -> expr -> condition
  | WordEqual : list piece -> list piece -> condition
  | WordPrefix : list piece -> list piece -> condition
  | Both : condition -> condition -> condition
  | Opaque : expr -> condition
let both (x y:condition) =
  match x, y with
  | Constant false, _ | _, Constant false -> Constant false
  | Constant true, _ -> y
  | _, Constant true -> x
  | _, _ -> Both x y
let element_condition (x y:expr) =
  match compare_elements x y with Some b -> Constant b | _ -> ElementEqual x y
let unsnoc (xs:list piece) =
  match Q.reverse xs with
  | [] -> None
  | x :: rest -> Some (Q.reverse rest, x)
let rec strip_suffix (fuel:nat) (xs ys:list piece)
  : Tot (list piece & list piece) (decreases fuel) =
  if fuel = 0 then xs, ys else
  match unsnoc xs, unsnoc ys with
  | Some (a, x), Some (b, y) ->
    if x = y then strip_suffix (fuel - 1) a b else xs, ys
  | _, _ -> xs, ys
let rec equal_words (fuel:nat) (xs ys:list piece) : Tot condition (decreases fuel) =
  if xs = ys then Constant true else if fuel = 0 then WordEqual xs ys else
  match xs, ys with
  | Letter _ :: _, [] | [], Letter _ :: _ -> Constant false
  | Letter x :: a, Letter y :: b ->
    both (element_condition x y) (equal_words (fuel - 1) a b)
  | Chunk x :: a, Chunk y :: b ->
    if x = y then equal_words (fuel - 1) a b else WordEqual xs ys
  | _, _ -> WordEqual xs ys
let equality (xs ys:list piece) =
  let a, b = strip_suffix 512 xs ys in equal_words 512 a b
let rec prefix_words (fuel:nat) (xs ys:list piece) : Tot condition (decreases fuel) =
  if xs = ys then Constant true else if fuel = 0 then WordPrefix xs ys else
  match xs, ys with
  | [], _ -> Constant true
  | Letter _ :: _, [] -> Constant false
  | Letter x :: a, Letter y :: b ->
    both (element_condition x y) (prefix_words (fuel - 1) a b)
  | Chunk x :: a, Chunk y :: b ->
    if x = y then prefix_words (fuel - 1) a b else WordPrefix xs ys
  | _, _ -> WordPrefix xs ys
let rec normalize (fuel:nat) (e:expr) : Tot condition (decreases fuel) =
  if fuel = 0 then Opaque e else
  match C.boolean_view e with
  | C.Constant b -> Constant b
  | C.Equal x y ->
    (match expand 16 x, expand 16 y with
     | Some a, Some b -> equality a b
     | _, _ -> Opaque e)
  | C.Prefix x y ->
    (match expand 16 x, expand 16 y with
     | Some a, Some b -> prefix_words 512 a b
     | _, _ -> Opaque e)
  | _ ->
    (match P.logic_view e with
     | P.ElementEqual x y -> element_condition x y
     | P.Both x y -> both (normalize (fuel - 1) x) (normalize (fuel - 1) y)
     | _ -> Opaque e)
let rec agree (fuel:nat) (x y:condition) : Tot bool (decreases fuel) =
  if x = y then true else if fuel = 0 then false else
  match x, y with
  | ElementEqual a b, ElementEqual c d -> a = d && b = c
  | WordEqual a b, WordEqual c d -> a = d && b = c
  | Both a b, Both c d ->
    (agree (fuel - 1) a c && agree (fuel - 1) b d) ||
    (agree (fuel - 1) a d && agree (fuel - 1) b c)
  | _, _ -> false
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  (if word_sort (get_sort x) then Some? (expand 16 x) && expand 16 x = expand 16 y
   else get_sort x = bool_sort && agree 32 (normalize 16 x) (normalize 16 y))
let piece_value (word:expr -> GTot (list int)) (element:expr -> GTot int) (x:piece) =
  match x with Chunk e -> word e | Letter e -> [element e]
let rec denote (word:expr -> GTot (list int)) (element:expr -> GTot int) (xs:list piece)
  : GTot (list int) =
  match xs with [] -> [] | x :: rest -> Q.concat (piece_value word element x) (denote word element rest)
let rec value (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (boolean:expr -> GTot bool) (x:condition) : GTot bool =
  match x with
  | Constant b -> b
  | ElementEqual a b -> element a = element b
  | WordEqual a b -> denote word element a = denote word element b
  | WordPrefix a b -> Q.semantic_prefix (denote word element a) (denote word element b)
  | Both a b -> value word element boolean a && value word element boolean b
  | Opaque e -> boolean e
let model (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) : GTot prop =
  G.model word element integer boolean /\
  (forall e. boolean e == P.logic_meaning element boolean e) /\
  (forall e. get_sort e == S.int_sort ==> element e == integer e) /\
  (forall n. G.valid_character n ==> element (G.character n) == n)

val lemma_expand (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (e:expr) (xs:list piece)
  : Lemma (requires model word element integer boolean /\ expand fuel e == Some xs)
    (ensures word e == denote word element xs)
val lemma_compare_elements (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (x y:expr) (b:bool)
  : Lemma (requires model word element integer boolean /\ compare_elements x y == Some b)
    (ensures (element x = element y) == b)
val lemma_normalize (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (e:expr)
  : Lemma (requires model word element integer boolean)
    (ensures boolean e == value word element boolean (normalize fuel e))
val lemma_check_values (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model word element integer boolean /\ check x y)
    (ensures (word_sort (get_sort x) ==> word x == word y) /\
      (get_sort x == bool_sort ==> boolean x == boolean y))
val lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool)
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (list int)))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool)) (x y:expr)
  : Lemma (requires check x y /\ model word element integer boolean /\
      (forall e. D.scoped [] e /\ word_sort (get_sort e) ==>
        word e == S.typed_sequence sigma i rho sequence_project e) /\
      (forall e. D.scoped [] e /\ get_sort e == bool_sort ==>
        boolean e == C.typed_boolean sigma i rho boolean_project e) /\
      (forall (s:sort) (u v:V.value base sigma s).
        word_sort s /\ sequence_project s u == sequence_project s v ==> u == v) /\
      (forall (u v:V.value base sigma bool_sort).
        boolean_project bool_sort u == boolean_project bool_sort v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
