module Z3.Seq.NativeReplacementDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module W = Z3.Seq.WordDispatch
module Q = Z3.Seq.Semantics
module R = Z3.Seq.ReplacementLaws
module A = Z3.Seq.Rewrites
module P = Z3.Seq.PredicateLaws
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let rec lemma_value_concat (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (xs ys:list term)
  : Lemma (value word element (Q.concat xs ys) ==
      Q.concat (value word element xs) (value word element ys)) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_value_concat word element rest ys;
    A.lemma_concat_assoc (denote word element x)
      (value word element rest) (value word element ys)

let lemma_singleton (word:expr -> GTot (list int)) (element:expr -> GTot int) (x:term)
  : Lemma (value word element [x] == denote word element x) =
  A.lemma_concat_empty_r (denote word element x)

let rec lemma_embed (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (xs:list W.piece)
  : Lemma (value word element (L.map embed xs) == W.denote word element xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    (match x with W.Chunk _ | W.Letter _ -> ());
    lemma_embed word element rest

let lemma_prefix_shared (p s t:list int)
  : Lemma (Q.is_prefix (Q.concat p s) (Q.concat p t) == Q.is_prefix s t) =
  P.lemma_prefix_common p s t;
  Q.lemma_semantic_prefix (Q.concat p s) (Q.concat p t);
  Q.lemma_semantic_prefix s t

let match_meaning (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (pat source:list term) (r:prefix_result) : GTot prop =
  match r with
  | Found rest -> value word element source ==
      Q.concat (value word element pat) (value word element rest)
  | Miss -> not (Q.is_prefix (value word element pat) (value word element source))
  | Unknown -> True

let rec lemma_match (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (pat source:list term)
  : Lemma (requires model word element integer boolean)
    (ensures match_meaning word element pat source (match_prefix fuel pat source))
    (decreases fuel) =
  match pat with
  | [] -> ()
  | p :: ps ->
    if fuel > 0 then (
      match source with
      | [] -> (match p with Element _ -> () | _ -> ())
      | x :: xs ->
        if p = x then (
          lemma_match word element integer boolean (fuel - 1) ps xs;
          lemma_prefix_shared (denote word element p) (value word element ps) (value word element xs);
          match match_prefix (fuel - 1) ps xs with
          | Found rest ->
            A.lemma_concat_assoc (denote word element p)
              (value word element ps) (value word element rest)
          | _ -> ())
        else match p, x with
        | Element a, Element b ->
          (match W.compare_elements a b with
           | Some true ->
             W.lemma_compare_elements word element integer boolean a b true;
             lemma_match word element integer boolean (fuel - 1) ps xs;
             lemma_prefix_shared [element a] (value word element ps) (value word element xs);
             (match match_prefix (fuel - 1) ps xs with
              | Found rest ->
                A.lemma_concat_assoc [element a] (value word element ps) (value word element rest)
              | _ -> ())
           | Some false -> W.lemma_compare_elements word element integer boolean a b false
           | None -> ())
        | _, _ -> ())

let rec lemma_first (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (source pat rep:list term)
  : Lemma (requires model word element integer boolean)
    (ensures value word element (first_scan fuel source pat rep) ==
      Q.replace (value word element source) (value word element pat) (value word element rep))
    (decreases fuel) =
  if fuel = 0 then
    lemma_singleton word element (First (collapse source) (collapse pat) (collapse rep))
  else (
    lemma_match word element integer boolean 512 pat source;
    match match_prefix 512 pat source with
    | Found rest ->
      R.lemma_replace_prefix (value word element pat) (value word element rest) (value word element rep);
      lemma_value_concat word element rep rest
    | Miss ->
      (match source with
       | [] -> ()
       | Element _ :: rest -> lemma_first word element integer boolean (fuel - 1) rest pat rep
       | _ -> lemma_singleton word element (First (collapse source) (collapse pat) (collapse rep)))
    | Unknown -> lemma_singleton word element (First (collapse source) (collapse pat) (collapse rep)))

let lemma_letters_nonempty (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (pat:list term)
  : Lemma (requires letters pat /\ pat <> []) (ensures value word element pat <> []) =
  match pat with [] -> () | Element _ :: _ -> () | _ -> ()

let rec lemma_all (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (source pat rep:list term)
  : Lemma (requires model word element integer boolean /\ letters pat /\ pat <> [])
    (ensures value word element (all_scan fuel source pat rep) ==
      R.replace_all (value word element source) (value word element pat) (value word element rep))
    (decreases fuel) =
  lemma_letters_nonempty word element pat;
  if fuel = 0 then
    lemma_singleton word element (Every (collapse source) (collapse pat) (collapse rep))
  else (
    lemma_match word element integer boolean 512 pat source;
    match match_prefix 512 pat source with
    | Found rest ->
      R.lemma_all_prefix (value word element pat) (value word element rest) (value word element rep);
      lemma_all word element integer boolean (fuel - 1) rest pat rep;
      lemma_value_concat word element rep (all_scan (fuel - 1) rest pat rep)
    | Miss ->
      (match source with
       | [] -> R.lemma_all_empty_source (value word element pat) (value word element rep)
       | Element _ :: rest ->
         (match value word element pat with [] -> () | _ :: _ -> ());
         lemma_all word element integer boolean (fuel - 1) rest pat rep
       | _ -> lemma_singleton word element (Every (collapse source) (collapse pat) (collapse rep)))
    | Unknown -> lemma_singleton word element (Every (collapse source) (collapse pat) (collapse rep)))

let lemma_all_normalize (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (source pat rep:list term)
  : Lemma (requires model word element integer boolean)
    (ensures value word element (all_normalize source pat rep) ==
      R.replace_all (value word element source) (value word element pat) (value word element rep)) =
  if pat = [] then R.lemma_all_empty_pattern (value word element source) (value word element rep)
  else if pat = rep then R.lemma_all_identity (value word element source) (value word element pat)
  else if source = [] then R.lemma_all_empty_source (value word element pat) (value word element rep)
  else if letters pat then lemma_all word element integer boolean 512 source pat rep
  else lemma_singleton word element (Every (collapse source) (collapse pat) (collapse rep))

let rec lemma_normalize (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (e:expr) (xs:list term)
  : Lemma (requires model word element integer boolean /\ normalize fuel e == Some xs)
    (ensures word e == value word element xs)
    (decreases %[fuel; 0]) =
  match all_view e with
  | Some (a, b, c) ->
    (match normalize (fuel - 1) a, normalize (fuel - 1) b, normalize (fuel - 1) c with
     | Some x, Some y, Some z ->
       lemma_normalize word element integer boolean (fuel - 1) a x;
       lemma_normalize word element integer boolean (fuel - 1) b y;
       lemma_normalize word element integer boolean (fuel - 1) c z;
       lemma_all_normalize word element integer boolean x y z
     | _, _, _ -> ())
  | None ->
    (match S.view e with
     | S.Concat es -> lemma_normalize_many word element integer boolean (fuel - 1) es xs
     | S.Replace a b c ->
       (match normalize (fuel - 1) a, normalize (fuel - 1) b, normalize (fuel - 1) c with
        | Some x, Some y, Some z ->
          lemma_normalize word element integer boolean (fuel - 1) a x;
          lemma_normalize word element integer boolean (fuel - 1) b y;
          lemma_normalize word element integer boolean (fuel - 1) c z;
          lemma_first word element integer boolean 512 x y z;
          Q.lemma_semantic_replace (word a) (word b) (word c)
        | _, _, _ -> ())
     | _ ->
       (match W.expand 16 e with
        | Some ys ->
          W.lemma_expand word element integer boolean 16 e ys;
          lemma_embed word element ys
        | None -> ()))
and lemma_normalize_many (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (es:list expr) (xs:list term)
  : Lemma (requires model word element integer boolean /\ normalize_many fuel es == Some xs)
    (ensures S.concat_values word es == value word element xs)
    (decreases %[fuel; 1; es]) =
  match es with
  | [] -> ()
  | e :: rest ->
    (match normalize fuel e, normalize_many fuel rest with
     | Some a, Some b ->
       lemma_normalize word element integer boolean fuel e a;
       lemma_normalize_many word element integer boolean fuel rest b;
       lemma_value_concat word element a b
     | _, _ -> ())

let lemma_check_values (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (x y:expr) =
  match normalize 16 x, normalize 16 y with
  | Some a, Some b ->
    lemma_normalize word element integer boolean 16 x a;
    lemma_normalize word element integer boolean 16 y b
  | _, _ -> ()

#push-options "--fuel 1 --ifuel 0"
let lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool)
    (project:(s:sort -> V.value base sigma s -> GTot (list int))) (x y:expr) =
  lemma_check_values word element integer boolean x y
#pop-options
