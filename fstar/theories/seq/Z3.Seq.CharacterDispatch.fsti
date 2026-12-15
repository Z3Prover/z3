module Z3.Seq.CharacterDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module K = Z3.Seq.Character
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let less (x y:expr) =
  App (S.decl 429 "str.<" [G.string_sort; G.string_sort] bool_sort) [x; y]
let less_equal (x y:expr) =
  App (S.decl 430 "str.<=" [G.string_sort; G.string_sort] bool_sort) [x; y]
let digit (x:expr) = App (S.decl 431 "str.is_digit" [G.string_sort] bool_sort) [x]
let to_code (x:expr) = App (S.decl 432 "str.to_code" [G.string_sort] S.int_sort) [x]
let from_code (x:expr) = App (S.decl 433 "str.from_code" [S.int_sort] G.string_sort) [x]
let character_code (x:expr) = App (S.decl 434 "char.to_int" [G.char_sort] S.int_sort) [x]
let negate (x:expr) = App (S.decl 1 "not" [bool_sort] bool_sort) [x]
let unit (x:expr) = App (S.decl op_seq_unit "seq.unit" [G.char_sort] G.string_sort) [x]
type shape =
  | Less : expr -> expr -> shape
  | LessEqual : expr -> expr -> shape
  | Digit : expr -> shape
  | ToCode : expr -> shape
  | FromCode : expr -> shape
  | CharacterCode : expr -> shape
  | Negate : expr -> shape
  | Other
let view (e:expr) =
  match e with
  | App _ [x; y] ->
    if get_sort x <> G.string_sort || get_sort y <> G.string_sort then Other
    else if e = less x y then Less x y
    else if e = less_equal x y then LessEqual x y else Other
  | App _ [x] ->
    if get_sort x = G.string_sort && e = digit x then Digit x
    else if get_sort x = G.string_sort && e = to_code x then ToCode x
    else if get_sort x = S.int_sort && e = from_code x then FromCode x
    else if get_sort x = G.char_sort && e = character_code x then CharacterCode x
    else if get_sort x = bool_sort && e = negate x then Negate x else Other
  | _ -> Other
let code (e:expr) : option int =
  match e with
  | App f [] ->
    (match f.int_params with
     | [n] -> if K.valid_code n && e = G.character n then Some n else None
     | _ -> None)
  | _ -> None
let rec codes (xs:list expr) : Tot (option (list int)) (decreases xs) =
  match xs with
  | [] -> Some []
  | x :: rest ->
    (match code x, codes rest with Some n, Some ns -> Some (n :: ns) | _ -> None)
let evaluate (e:expr) : option (list expr) =
  match view e with
  | FromCode i ->
    (match S.number i with Some n -> Some (L.map G.character (K.from_code n)) | _ -> None)
  | _ -> G.evaluate 16 e
let word_value (e:expr) =
  match evaluate e with Some xs -> codes xs | _ -> None
let integer_value (e:expr) : option int =
  match S.number e with
  | Some n -> Some n
  | None ->
    (match view e with
     | CharacterCode c -> code c
     | ToCode x -> (match word_value x with Some xs -> Some (K.to_code xs) | _ -> None)
     | _ -> None)
let boolean_value (e:expr) : option bool =
  match C.boolean_view e with
  | C.Constant b -> Some b
  | _ ->
    (match view e with
     | Less x y ->
       (match word_value x, word_value y with
        | Some xs, Some ys -> Some (K.less xs ys) | _ -> None)
     | LessEqual x y ->
       (match word_value x, word_value y with
        | Some xs, Some ys -> Some (K.less_equal xs ys) | _ -> None)
     | Digit x -> (match word_value x with Some xs -> Some (K.is_digit xs) | _ -> None)
     | _ -> None)
let sequence_step (e:expr) =
  match view e with
  | FromCode i -> (match view i with CharacterCode c -> unit c | _ -> e)
  | _ -> e
let rec normalize_boolean (fuel:nat) (e:expr) : Tot expr (decreases fuel) =
  if fuel = 0 then e else
  match boolean_value e with
  | Some b -> C.truth b
  | None ->
    (match view e with
     | LessEqual x y -> normalize_boolean (fuel - 1) (negate (less y x))
     | Less x y ->
       if x = y || S.view y = S.Empty then C.truth false
       else if S.view x = S.Empty then negate (C.equal x y) else e
     | Negate x ->
       let out = normalize_boolean (fuel - 1) x in
       (match C.boolean_view out with C.Constant b -> C.truth (not b) | _ -> negate out)
     | _ -> e)
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  (if get_sort x = bool_sort then normalize_boolean 16 x = normalize_boolean 16 y
   else if get_sort x = S.int_sort then
     Some? (integer_value x) && integer_value x = integer_value y
   else if get_sort x = G.string_sort then
     let a, b = sequence_step x, sequence_step y in
     a = b || (Some? (evaluate a) && evaluate a = evaluate b)
   else false)

let sequence_meaning (v:expr -> GTot (list int)) (integer:expr -> GTot int)
    (e:expr) : GTot (list int) =
  match view e with FromCode i -> K.from_code (integer i) | _ -> v e
let integer_meaning (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (e:expr) : GTot int =
  match view e with
  | CharacterCode c -> element c
  | ToCode x -> K.to_code (v x)
  | _ -> integer e
let boolean_meaning (v:expr -> GTot (list int)) (boolean:expr -> GTot bool)
    (e:expr) : GTot bool =
  match view e with
  | Less x y -> K.less (v x) (v y)
  | LessEqual x y -> K.less_equal (v x) (v y)
  | Digit x -> K.is_digit (v x)
  | Negate x -> not (boolean x)
  | _ -> boolean e
let model (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) : GTot prop =
  G.model v element integer boolean /\
  (forall n. K.valid_code n ==> element (G.character n) == n) /\
  (forall c. get_sort c == G.char_sort ==> K.valid_code (element c)) /\
  (forall e. v e == sequence_meaning v integer e) /\
  (forall e. integer e == integer_meaning v element integer e) /\
  (forall e. boolean e == boolean_meaning v boolean e)

val lemma_evaluate (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e:expr) (xs:list expr)
  : Lemma (requires model v element integer boolean /\ evaluate e == Some xs)
          (ensures v e == G.denote element xs)
val lemma_word_value (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e:expr) (xs:list int)
  : Lemma (requires model v element integer boolean /\ word_value e == Some xs)
          (ensures v e == xs)
val lemma_integer_value (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e:expr) (n:int)
  : Lemma (requires model v element integer boolean /\ integer_value e == Some n)
          (ensures integer e == n)
val lemma_boolean_value (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e:expr) (b:bool)
  : Lemma (requires model v element integer boolean /\ boolean_value e == Some b)
          (ensures boolean e == b /\ get_sort e == bool_sort)
val lemma_sequence_step (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e:expr)
  : Lemma (requires model v element integer boolean)
          (ensures v (sequence_step e) == v e /\ get_sort (sequence_step e) == get_sort e)
val lemma_normalize_boolean (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (e:expr)
  : Lemma (requires model v element integer boolean)
          (ensures boolean (normalize_boolean fuel e) == boolean e /\
                   get_sort (normalize_boolean fuel e) == get_sort e)
val lemma_check_values (v:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model v element integer boolean /\ check x y)
          (ensures (get_sort x == G.string_sort ==> v x == v y) /\
                   (get_sort x == S.int_sort ==> integer x == integer y) /\
                   (get_sort x == bool_sort ==> boolean x == boolean y))
val lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (list int)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (element:expr -> GTot int) (x y:expr)
  : Lemma (requires check x y /\
      model (S.typed_sequence sigma i rho sequence_project) element
            (C.typed_integer sigma i rho integer_project)
            (C.typed_boolean sigma i rho boolean_project) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == G.string_sort /\ sequence_project s u == sequence_project s v ==> u == v) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == S.int_sort /\ integer_project s u == integer_project s v ==> u == v) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s == bool_sort /\ boolean_project s u == boolean_project s v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
