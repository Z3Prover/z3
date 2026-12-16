module Z3.Seq.DecimalDispatch

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module W = Z3.Seq.WordDispatch
module H = Z3.Seq.ConditionalDispatch
module E = Z3.Seq.ElementDispatch
module R = Z3.Seq.DecimalLaws
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let op_from_int = 443
let op_to_int = 444
let text (cs:list int) =
  if cs = [] then S.empty_expr G.string_sort
  else App { (S.decl G.op_string_literal "String" [] G.string_sort) with int_params=cs } []
let from_expr (n:expr) =
  App (S.decl op_from_int "str.from_int" [S.int_sort] G.string_sort) [n]
let to_expr (s:expr) =
  App (S.decl op_to_int "str.to_int" [G.string_sort] S.int_sort) [s]
let from_view (e:expr) =
  match e with
  | App _ [n] -> if get_sort n = S.int_sort && e = from_expr n then Some n else None
  | _ -> None
let to_view (e:expr) =
  match e with
  | App _ [s] -> if get_sort s = G.string_sort && e = to_expr s then Some s else None
  | _ -> None
let codes (e:expr) : option (list int) =
  if get_sort e <> G.string_sort then None else
  match G.literal e with
  | Some _ -> (match e with App f [] -> Some f.int_params | _ -> None)
  | None ->
    (match S.view e with
     | S.Empty -> Some []
     | S.Unit c -> (match W.character_code c with Some n -> Some [n] | _ -> None)
     | _ -> None)
let short (e:expr) =
  match codes e with
  | Some cs -> Q.len cs <= 1
  | None -> (match S.view e with S.At _ _ | S.Unit _ | S.Empty -> true | _ -> false)
let samples = [48; 49; 50; 51; 52; 53; 54; 55; 56; 57]
let disjunction (xs:list expr) =
  App (S.decl op_or "or" (L.map (fun _ -> bool_sort) xs) bool_sort) xs
let digit_tests (s:expr) (cs:list int) = L.map (fun c -> C.equal s (text [c])) cs
let digit_condition (s:expr) = disjunction (digit_tests s samples)
let less (x y:expr) =
  App (S.decl op_arith_lt "<" [S.int_sort; S.int_sort] bool_sort) [x; y]
let nonnegative (n:expr) = E.compare true n (C.numeral 0)
let unit (c:int) =
  App (S.decl op_seq_unit "seq.unit" [G.char_sort] G.string_sort) [G.character c]
let append_result (s:expr) (c:int) =
  let t = to_expr (unit c) in
  H.choose (C.equal s (text [])) t
    (H.choose (nonnegative t)
      (H.choose (nonnegative (to_expr s))
        (C.sum [S.multiply_expr (C.numeral 10) (to_expr s); t]) (C.numeral (-1))) t)
let literal_equality (n:expr) (cs:list int) =
  if cs = [] then less n (C.numeral 0)
  else let k = R.to_int cs in
    if k >= 0 && R.from_int k = cs then C.equal n (C.numeral k) else C.truth false

let rewrite_string (e:expr) =
  match from_view e with
  | None -> None
  | Some n ->
    (match S.number n with
     | Some k ->
       if k < 0 || k <= 2147483647 then
         let out = text (R.from_int k) in
         if codes out = Some (R.from_int k) then Some out else None
       else None
     | None ->
       (match to_view n with
        | Some s -> if short s then Some (H.choose (digit_condition s) s (text [])) else None
        | _ -> None))
let rewrite_integer (e:expr) =
  match to_view e with
  | None -> None
  | Some s ->
    (match codes s with
     | Some cs -> Some (C.numeral (R.to_int cs))
     | None ->
       (match from_view s with
        | Some n -> Some (H.choose (nonnegative n) n (C.numeral (-1)))
        | None ->
          (match S.view s with
           | S.Concat [a; b] ->
             (match codes a with
              | Some [48] -> Some (H.choose (C.equal b (text [])) (C.numeral 0) (to_expr b))
              | _ ->
                (match codes b with
                 | Some [c] -> if R.digit c then Some (append_result a c) else None
                 | _ -> None))
           | _ -> None)))
let rewrite_boolean (e:expr) =
  match e with
  | App _ [a; b] ->
    if get_sort a <> G.string_sort || get_sort b <> G.string_sort || e <> C.equal a b
    then None
    else (match from_view a, codes b with
      | Some n, Some cs -> Some (literal_equality n cs)
      | _, _ ->
        (match from_view b, codes a with
         | Some n, Some cs -> Some (literal_equality n cs)
         | _, _ -> None))
  | _ -> None
let rewrite (e:expr) =
  if get_sort e = G.string_sort then rewrite_string e
  else if get_sort e = S.int_sort then rewrite_integer e
  else if get_sort e = bool_sort then rewrite_boolean e else None
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  (get_sort x = G.string_sort || get_sort x = S.int_sort || get_sort x = bool_sort) &&
  (rewrite x = Some y || rewrite y = Some x ||
    (Some? (rewrite x) && rewrite x = rewrite y))

let rec any (boolean:expr -> GTot bool) (xs:list expr) : GTot bool =
  match xs with [] -> false | x :: rest -> boolean x || any boolean rest
let model (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) : GTot prop =
  W.model word element integer boolean /\
  (forall n. get_sort n == S.int_sort ==>
    word (from_expr n) == R.from_int (integer n)) /\
  (forall s. get_sort s == G.string_sort ==>
    integer (to_expr s) == R.to_int (word s)) /\
  (forall b x y. get_sort b == bool_sort /\
    get_sort x == G.string_sort /\ get_sort y == G.string_sort ==>
    word (H.choose b x y) == (if boolean b then word x else word y)) /\
  (forall b x y. get_sort b == bool_sort /\
    get_sort x == S.int_sort /\ get_sort y == S.int_sort ==>
    integer (H.choose b x y) == (if boolean b then integer x else integer y)) /\
  (forall x y. get_sort x == S.int_sort /\ get_sort y == S.int_sort ==>
    boolean (C.equal x y) == (integer x = integer y) /\
    boolean (E.compare true x y) == (integer x >= integer y) /\
    boolean (less x y) == (integer x < integer y)) /\
  (forall xs. L.for_all (fun x -> get_sort x = bool_sort) xs ==>
    boolean (disjunction xs) == any boolean xs)

val lemma_rewrite (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e out:expr)
  : Lemma (requires model word element integer boolean /\ rewrite e == Some out)
    (ensures (get_sort e == G.string_sort ==> word e == word out) /\
      (get_sort e == S.int_sort ==> integer e == integer out) /\
      (get_sort e == bool_sort ==> boolean e == boolean out))
val lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool)
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (list int)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool)) (x y:expr)
  : Lemma (requires check x y /\ model word element integer boolean /\
      (forall e. D.scoped [] e /\ get_sort e == G.string_sort ==>
        word e == S.typed_sequence sigma i rho sequence_project e) /\
      (forall e. D.scoped [] e /\ get_sort e == S.int_sort ==>
        integer e == C.typed_integer sigma i rho integer_project e) /\
      (forall e. D.scoped [] e /\ get_sort e == bool_sort ==>
        boolean e == C.typed_boolean sigma i rho boolean_project e) /\
      (forall (u v:V.value base sigma G.string_sort).
        sequence_project G.string_sort u == sequence_project G.string_sort v ==> u == v) /\
      (forall (u v:V.value base sigma S.int_sort).
        integer_project S.int_sort u == integer_project S.int_sort v ==> u == v) /\
      (forall (u v:V.value base sigma bool_sort).
        boolean_project bool_sort u == boolean_project bool_sort v ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
