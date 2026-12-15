module Z3.Seq.CharacterDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module K = Z3.Seq.Character
module V = Z3.Datatype.Value

let lemma_models (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e:expr)
  : Lemma (requires model v element integer boolean)
          (ensures G.model v element integer boolean /\ C.model v element integer boolean /\
                   S.model v element integer /\
                   v e == sequence_meaning v integer e /\
                   integer e == integer_meaning v element integer e /\
                   boolean e == boolean_meaning v boolean e /\
                   integer e == C.integer_meaning v integer e) = ()

let lemma_evaluate (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e:expr) (xs:list expr) =
  lemma_models v element integer boolean e;
  match view e with
  | FromCode i ->
    lemma_models v element integer boolean i;
    (match S.number i with
     | Some n ->
       if K.valid_code n then assert (element (G.character n) == n)
     | _ -> ())
  | _ -> G.lemma_evaluate v element integer boolean 16 e xs

let rec lemma_codes (element:expr -> GTot int) (xs:list expr) (ns:list int)
  : Lemma (requires (forall n. K.valid_code n ==> element (G.character n) == n) /\
                     codes xs == Some ns)
          (ensures G.denote element xs == ns) (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    (match code x, codes rest with
     | Some n, Some tail ->
       assert (x == G.character n /\ K.valid_code n);
       lemma_codes element rest tail
     | _ -> ())

let lemma_word_value (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e:expr) (xs:list int) =
  match evaluate e with
  | Some es ->
    lemma_evaluate v element integer boolean e es;
    lemma_codes element es xs
  | _ -> ()

let lemma_integer_value (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e:expr) (n:int) =
  lemma_models v element integer boolean e;
  match S.number e with
  | Some _ -> ()
  | _ ->
    (match view e with
     | CharacterCode c -> assert (c == G.character n /\ K.valid_code n)
     | ToCode x ->
       (match word_value x with
        | Some xs -> lemma_word_value v element integer boolean x xs
        | _ -> ())
     | _ -> ())

let lemma_boolean_value (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e:expr) (b:bool) =
  lemma_models v element integer boolean e;
  assert (boolean e == C.boolean_meaning v boolean e);
  match C.boolean_view e with
  | C.Constant _ -> ()
  | _ ->
    (match view e with
     | Less x y | LessEqual x y ->
       (match word_value x, word_value y with
        | Some xs, Some ys ->
          lemma_word_value v element integer boolean x xs;
          lemma_word_value v element integer boolean y ys
        | _ -> ())
     | Digit x ->
       (match word_value x with
        | Some xs -> lemma_word_value v element integer boolean x xs
        | _ -> ())
     | _ -> ())

let lemma_sequence_step (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e:expr) =
  lemma_models v element integer boolean e;
  match view e with
  | FromCode i ->
    (match view i with
     | CharacterCode c ->
       lemma_models v element integer boolean i;
       assert (get_sort c == G.char_sort);
       K.lemma_from_code (element c);
       assert (v (unit c) == S.meaning (S.view (unit c)) v element integer)
     | _ -> ())
  | _ -> ()

let rec lemma_normalize_boolean (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (e:expr)
  : Lemma (requires model v element integer boolean)
          (ensures boolean (normalize_boolean fuel e) == boolean e /\
                   get_sort (normalize_boolean fuel e) == get_sort e)
          (decreases fuel) =
  if fuel > 0 then (
    lemma_models v element integer boolean e;
    match boolean_value e with
    | Some b ->
      lemma_boolean_value v element integer boolean e b;
      assert (boolean (C.truth b) == C.boolean_meaning v boolean (C.truth b))
    | None ->
      (match view e with
       | LessEqual x y ->
         K.lemma_less_equal_dual (v x) (v y);
         lemma_models v element integer boolean (less y x);
         lemma_models v element integer boolean (negate (less y x));
         lemma_normalize_boolean v element integer boolean (fuel - 1) (negate (less y x))
       | Less x y ->
         if x = y then (
           K.lemma_less_self (v x);
           assert (boolean (C.truth false) == C.boolean_meaning v boolean (C.truth false)))
         else if S.view y = S.Empty then (
           K.lemma_less_empty (v x);
           assert (v y == S.meaning (S.view y) v element integer);
           assert (boolean (C.truth false) == C.boolean_meaning v boolean (C.truth false)))
         else if S.view x = S.Empty then (
           K.lemma_less_empty (v y);
           assert (v x == S.meaning (S.view x) v element integer);
           assert (boolean (C.equal x y) == C.boolean_meaning v boolean (C.equal x y));
           lemma_models v element integer boolean (negate (C.equal x y)))
       | Negate x ->
         lemma_normalize_boolean v element integer boolean (fuel - 1) x;
         let out = normalize_boolean (fuel - 1) x in
         (match C.boolean_view out with
          | C.Constant b ->
            assert (boolean out == C.boolean_meaning v boolean out);
            assert (boolean (C.truth (not b)) == C.boolean_meaning v boolean (C.truth (not b)))
          | _ -> lemma_models v element integer boolean (negate out))
       | _ -> ()))

let lemma_check_values (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (x y:expr) =
  if get_sort x = bool_sort then (
    lemma_normalize_boolean v element integer boolean 16 x;
    lemma_normalize_boolean v element integer boolean 16 y)
  else if get_sort x = S.int_sort then (
    match integer_value x with
    | Some n ->
      lemma_integer_value v element integer boolean x n;
      lemma_integer_value v element integer boolean y n
    | _ -> ())
  else (
    lemma_sequence_step v element integer boolean x;
    lemma_sequence_step v element integer boolean y;
    if sequence_step x <> sequence_step y then
      match evaluate (sequence_step x) with
      | Some xs ->
        lemma_evaluate v element integer boolean (sequence_step x) xs;
        lemma_evaluate v element integer boolean (sequence_step y) xs
      | _ -> ())

let lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (list int)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (element:expr -> GTot int) (x y:expr) =
  lemma_check_values (S.typed_sequence sigma i rho sequence_project) element
    (C.typed_integer sigma i rho integer_project)
    (C.typed_boolean sigma i rho boolean_project) x y
