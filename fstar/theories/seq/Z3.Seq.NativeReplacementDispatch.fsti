module Z3.Seq.NativeReplacementDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module W = Z3.Seq.WordDispatch
module Q = Z3.Seq.Semantics
module R = Z3.Seq.ReplacementLaws
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let op_seq_replace_all = 447
let all_expr (s:sort) (a b c:expr) =
  App (S.decl op_seq_replace_all "str.replace_all"
    [s; s; s] s) [a; b; c]
let all_view (e:expr) =
  match e with
  | App _ [a; b; c] ->
    let s = get_sort e in
    if W.word_sort s && get_sort a = s && get_sort b = s && get_sort c = s &&
       e = all_expr s a b c then Some (a, b, c) else None
  | _ -> None

type term =
  | Nil
  | Raw : expr -> term
  | Element : expr -> term
  | Append : term -> term -> term
  | First : term -> term -> term -> term
  | Every : term -> term -> term -> term
let rec collapse (xs:list term) : term =
  match xs with [] -> Nil | x :: rest -> Append x (collapse rest)
let rec term_size (x:term) : nat =
  match x with
  | Nil | Raw _ | Element _ -> 1
  | Append a b -> 1 + term_size a + term_size b
  | First a b c | Every a b c -> 1 + term_size a + term_size b + term_size c
let bounded (xs:list term) =
  if term_size (collapse xs) <= 512 then Some xs else None
let embed (x:W.piece) = match x with W.Chunk e -> Raw e | W.Letter e -> Element e

type prefix_result =
  | Found : list term -> prefix_result
  | Miss
  | Unknown
let rec match_prefix (fuel:nat) (pat source:list term)
  : Tot prefix_result (decreases fuel) =
  match pat with
  | [] -> Found source
  | p :: ps ->
    if fuel = 0 then Unknown else
    (match source with
     | [] -> (match p with Element _ -> Miss | _ -> Unknown)
     | x :: xs ->
       if p = x then match_prefix (fuel - 1) ps xs else
       (match p, x with
        | Element a, Element b ->
          (match W.compare_elements a b with
           | Some true -> match_prefix (fuel - 1) ps xs
           | Some false -> Miss
           | None -> Unknown)
        | _, _ -> Unknown))
let first_residual (source pat rep:list term) =
  [First (collapse source) (collapse pat) (collapse rep)]
let all_residual (source pat rep:list term) =
  [Every (collapse source) (collapse pat) (collapse rep)]
let rec first_scan (fuel:nat) (source pat rep:list term)
  : Tot (list term) (decreases fuel) =
  if fuel = 0 then first_residual source pat rep else
  match match_prefix 512 pat source with
  | Found rest -> Q.concat rep rest
  | Miss ->
    (match source with
     | [] -> []
     | Element x :: rest -> Element x :: first_scan (fuel - 1) rest pat rep
     | _ -> first_residual source pat rep)
  | Unknown -> first_residual source pat rep
let rec letters (xs:list term) : bool =
  match xs with [] -> true | Element _ :: rest -> letters rest | _ -> false
let rec all_scan (fuel:nat) (source pat rep:list term)
  : Tot (list term) (decreases fuel) =
  if fuel = 0 then all_residual source pat rep else
  match match_prefix 512 pat source with
  | Found rest -> Q.concat rep (all_scan (fuel - 1) rest pat rep)
  | Miss ->
    (match source with
     | [] -> []
     | Element x :: rest -> Element x :: all_scan (fuel - 1) rest pat rep
     | _ -> all_residual source pat rep)
  | Unknown -> all_residual source pat rep
let all_normalize (source pat rep:list term) =
  if pat = [] || pat = rep || source = [] then source
  else if letters pat then all_scan 512 source pat rep
  else all_residual source pat rep

let rec normalize (fuel:nat) (e:expr)
  : Tot (option (list term)) (decreases %[fuel; 0]) =
  if fuel = 0 || not (W.word_sort (get_sort e)) then None else
  match all_view e with
  | Some (a, b, c) ->
    (match normalize (fuel - 1) a, normalize (fuel - 1) b, normalize (fuel - 1) c with
     | Some x, Some y, Some z -> bounded (all_normalize x y z)
     | _, _, _ -> None)
  | None ->
    (match S.view e with
     | S.Concat es -> normalize_many (fuel - 1) es
     | S.Replace a b c ->
       (match normalize (fuel - 1) a, normalize (fuel - 1) b, normalize (fuel - 1) c with
        | Some x, Some y, Some z -> bounded (first_scan 512 x y z)
        | _, _, _ -> None)
     | _ ->
       (match W.expand 16 e with Some xs -> bounded (L.map embed xs) | None -> None))
and normalize_many (fuel:nat) (es:list expr)
  : Tot (option (list term)) (decreases %[fuel; 1; es]) =
  match es with
  | [] -> Some []
  | e :: rest ->
    (match normalize fuel e, normalize_many fuel rest with
     | Some a, Some b -> bounded (Q.concat a b)
     | _, _ -> None)
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  W.word_sort (get_sort x) &&
  Some? (normalize 16 x) && normalize 16 x = normalize 16 y

let rec denote (word:expr -> GTot (list int)) (element:expr -> GTot int) (x:term)
  : GTot (list int) =
  match x with
  | Nil -> []
  | Raw e -> word e
  | Element e -> [element e]
  | Append a b -> Q.concat (denote word element a) (denote word element b)
  | First a b c -> Q.replace (denote word element a) (denote word element b) (denote word element c)
  | Every a b c -> R.replace_all (denote word element a) (denote word element b) (denote word element c)
let value (word:expr -> GTot (list int)) (element:expr -> GTot int) (xs:list term) =
  denote word element (collapse xs)
let all_meaning (word:expr -> GTot (list int)) (e:expr) : GTot (list int) =
  match all_view e with
  | Some (a, b, c) -> R.replace_all (word a) (word b) (word c)
  | None -> word e
let model (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) : GTot prop =
  W.model word element integer boolean /\ (forall e. word e == all_meaning word e)

val lemma_normalize (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (e:expr) (xs:list term)
  : Lemma (requires model word element integer boolean /\ normalize fuel e == Some xs)
    (ensures word e == value word element xs)
val lemma_check_values (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model word element integer boolean /\ check x y)
    (ensures word x == word y)
val lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool)
    (project:(s:sort -> V.value base sigma s -> GTot (list int))) (x y:expr)
  : Lemma (requires check x y /\ model word element integer boolean /\
      (forall e. D.scoped [] e /\ W.word_sort (get_sort e) ==>
        word e == S.typed_sequence sigma i rho project e) /\
      (forall (s:sort) (u v:V.value base sigma s).
        W.word_sort s /\ project s u == project s v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
