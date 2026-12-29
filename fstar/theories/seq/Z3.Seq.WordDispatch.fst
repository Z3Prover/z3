module Z3.Seq.WordDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module P = Z3.Seq.PredicateDispatch
module G = Z3.Seq.GroundDispatch
module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites
module F = Z3.Seq.PredicateLaws
module K = Z3.Seq.WordLaws
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let rec lemma_denote_concat (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (xs ys:list piece)
  : Lemma (denote word element (Q.concat xs ys) ==
      Q.concat (denote word element xs) (denote word element ys)) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_denote_concat word element rest ys;
    W.lemma_concat_assoc (piece_value word element x)
      (denote word element rest) (denote word element ys)

let rec lemma_letters (word:expr -> GTot (list int)) (element:expr -> GTot int) (xs:list expr)
  : Lemma (denote word element (L.map Letter xs) == G.denote element xs) =
  match xs with [] -> () | _ :: rest -> lemma_letters word element rest

let rec lemma_expand (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (e:expr) (xs:list piece)
  : Lemma (requires model word element integer boolean /\ expand fuel e == Some xs)
    (ensures word e == denote word element xs)
    (decreases %[fuel; 0]) =
  match G.literal e with
  | Some ys -> lemma_letters word element ys
  | None ->
    (match S.view e with
     | S.Empty | S.Unit _ -> ()
     | S.Concat es -> lemma_expand_many word element integer boolean (fuel - 1) es xs
     | _ -> W.lemma_concat_empty_r (word e))
and lemma_expand_many (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (es:list expr) (xs:list piece)
  : Lemma (requires model word element integer boolean /\ expand_many fuel es == Some xs)
    (ensures S.concat_values word es == denote word element xs)
    (decreases %[fuel; 1; es]) =
  match es with
  | [] -> ()
  | e :: rest ->
    (match expand fuel e, expand_many fuel rest with
     | Some a, Some b ->
       lemma_expand word element integer boolean fuel e a;
       lemma_expand_many word element integer boolean fuel rest b;
       lemma_denote_concat word element a b
     | _, _ -> ())

let lemma_compare_elements (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (x y:expr) (b:bool) =
  if x = y then () else if get_sort x = S.int_sort then (
    assert (S.model word element integer);
    match S.number x, S.number y with
    | Some a, Some c ->
      assert (integer x == a);
      assert (integer y == c)
    | _, _ -> ())
  else match character_code x, character_code y with
  | Some a, Some c ->
    assert (x == G.character a /\ y == G.character c);
    assert (element x == a /\ element y == c)
  | _, _ -> ()

let lemma_both (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (boolean:expr -> GTot bool) (a b:condition)
  : Lemma (value word element boolean (both a b) ==
      (value word element boolean a && value word element boolean b)) =
  match a, b with Constant _, _ | _, Constant _ -> () | _, _ -> ()

let lemma_element_condition (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model word element integer boolean)
    (ensures value word element boolean (element_condition x y) == (element x = element y)) =
  match compare_elements x y with
  | Some b -> lemma_compare_elements word element integer boolean x y b
  | None -> ()

let lemma_unsnoc (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (xs rest:list piece) (x:piece)
  : Lemma (requires unsnoc xs == Some (rest, x))
    (ensures denote word element xs ==
      Q.concat (denote word element rest) (piece_value word element x)) =
  match Q.reverse xs with
  | [] -> ()
  | last :: tail ->
    W.lemma_reverse_reverse xs;
    assert (xs == Q.concat (Q.reverse tail) [last]);
    lemma_denote_concat word element rest [x];
    W.lemma_concat_empty_r (piece_value word element x)

let rec lemma_strip_suffix (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (fuel:nat) (xs ys:list piece)
  : Lemma (let a, b = strip_suffix fuel xs ys in
      (denote word element xs = denote word element ys) ==
      (denote word element a = denote word element b))
    (decreases fuel) =
  if fuel = 0 then () else
  match unsnoc xs, unsnoc ys with
  | Some (a, x), Some (b, y) ->
    if x = y then (
      lemma_unsnoc word element xs a x;
      lemma_unsnoc word element ys b y;
      K.lemma_cancel_suffix (denote word element a) (denote word element b)
        (piece_value word element x);
      lemma_strip_suffix word element (fuel - 1) a b)
  | _, _ -> ()

let rec lemma_equal_words (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (xs ys:list piece)
  : Lemma (requires model word element integer boolean)
    (ensures value word element boolean (equal_words fuel xs ys) ==
      (denote word element xs = denote word element ys))
    (decreases fuel) =
  if xs = ys || fuel = 0 then () else
  match xs, ys with
  | Letter x :: a, Letter y :: b ->
    lemma_equal_words word element integer boolean (fuel - 1) a b;
    lemma_element_condition word element integer boolean x y;
    lemma_both word element boolean (element_condition x y) (equal_words (fuel - 1) a b)
  | Chunk x :: a, Chunk y :: b ->
    if x = y then (
      K.lemma_cancel_prefix (word x) (denote word element a) (denote word element b);
      lemma_equal_words word element integer boolean (fuel - 1) a b)
  | _, _ -> ()

let lemma_equality (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (xs ys:list piece)
  : Lemma (requires model word element integer boolean)
    (ensures value word element boolean (equality xs ys) ==
      (denote word element xs = denote word element ys)) =
  let a, b = strip_suffix 512 xs ys in
  lemma_strip_suffix word element 512 xs ys;
  lemma_equal_words word element integer boolean 512 a b

let rec lemma_prefix_words (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (xs ys:list piece)
  : Lemma (requires model word element integer boolean)
    (ensures value word element boolean (prefix_words fuel xs ys) ==
      Q.semantic_prefix (denote word element xs) (denote word element ys))
    (decreases fuel) =
  if xs = ys then (
    Q.lemma_semantic_prefix (denote word element xs) (denote word element xs);
    W.lemma_prefix_reflexive (denote word element xs))
  else if fuel = 0 then () else
  match xs, ys with
  | Letter x :: a, Letter y :: b ->
    lemma_prefix_words word element integer boolean (fuel - 1) a b;
    lemma_element_condition word element integer boolean x y;
    K.lemma_prefix_cons (element x) (element y) (denote word element a) (denote word element b);
    lemma_both word element boolean (element_condition x y) (prefix_words (fuel - 1) a b)
  | Chunk x :: a, Chunk y :: b ->
    if x = y then (
      F.lemma_prefix_common (word x) (denote word element a) (denote word element b);
      lemma_prefix_words word element integer boolean (fuel - 1) a b)
  | _, _ -> ()

let rec lemma_normalize (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (e:expr)
  : Lemma (requires model word element integer boolean)
    (ensures boolean e == value word element boolean (normalize fuel e))
    (decreases fuel) =
  if fuel = 0 then () else
  match C.boolean_view e with
  | C.Constant _ -> ()
  | C.Equal x y ->
    (match expand 16 x, expand 16 y with
     | Some a, Some b ->
       lemma_expand word element integer boolean 16 x a;
       lemma_expand word element integer boolean 16 y b;
       lemma_equality word element integer boolean a b
     | _, _ -> ())
  | C.Prefix x y ->
    (match expand 16 x, expand 16 y with
     | Some a, Some b ->
       lemma_expand word element integer boolean 16 x a;
       lemma_expand word element integer boolean 16 y b;
       lemma_prefix_words word element integer boolean 512 a b
     | _, _ -> ())
  | _ ->
    (match P.logic_view e with
     | P.ElementEqual x y -> lemma_element_condition word element integer boolean x y
     | P.Both x y ->
       lemma_normalize word element integer boolean (fuel - 1) x;
       lemma_normalize word element integer boolean (fuel - 1) y;
       lemma_both word element boolean (normalize (fuel - 1) x) (normalize (fuel - 1) y)
     | _ -> ())

let rec lemma_agree (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (x y:condition)
  : Lemma (requires agree fuel x y)
    (ensures value word element boolean x == value word element boolean y)
    (decreases fuel) =
  if x = y || fuel = 0 then () else
  match x, y with
  | Both a b, Both c d ->
    if agree (fuel - 1) a c && agree (fuel - 1) b d then (
      lemma_agree word element boolean (fuel - 1) a c;
      lemma_agree word element boolean (fuel - 1) b d)
    else (
      lemma_agree word element boolean (fuel - 1) a d;
      lemma_agree word element boolean (fuel - 1) b c)
  | _, _ -> ()

let lemma_check_values (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (x y:expr) =
  if word_sort (get_sort x) then (
    match expand 16 x, expand 16 y with
    | Some a, Some b ->
      lemma_expand word element integer boolean 16 x a;
      lemma_expand word element integer boolean 16 y b
    | _, _ -> ())
  else (
    lemma_normalize word element integer boolean 16 x;
    lemma_normalize word element integer boolean 16 y;
    lemma_agree word element boolean 32 (normalize 16 x) (normalize 16 y))

#push-options "--fuel 1 --ifuel 0"
let lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool)
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (list int)))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool)) (x y:expr) =
  lemma_check_values word element integer boolean x y;
  if word_sort (get_sort x) then () else ()
#pop-options
