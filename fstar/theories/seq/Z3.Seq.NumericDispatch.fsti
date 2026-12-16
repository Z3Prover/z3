module Z3.Seq.NumericDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module B = Z3.Seq.BoundaryDispatch
module H = Z3.Seq.ConditionalDispatch
module T = Z3.Seq.StringToInt
module BV = Z3.Bv.Syntax
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let rec encode (ds:list T.digit) : list int =
  match ds with [] -> [] | d::rest -> (48+d)::encode rest
let decimal (n:int) = encode (T.itos n)
let is_digit (c:int) = 48<=c && c<=57
let digit_value (c:int{is_digit c}) : T.digit = c-48
let parse (cs:list int) = T.stoi_core is_digit digit_value cs
let signed (w:pos) (n:nat) = if n<pow2 (w-1) then n else n-pow2 w
let signed_decimal (n:int) = if n<0 then 45::decimal (-n) else decimal n

let from_int (x:expr) =
  App (S.decl 443 "str.from_int" [S.int_sort] G.string_sort) [x]
let to_int (x:expr) =
  App (S.decl 444 "str.to_int" [G.string_sort] S.int_sort) [x]
let from_bv (negative:bool) (w:pos) (x:expr) =
  App (S.decl (if negative then 446 else 445)
    (if negative then "str.from_sbv" else "str.from_ubv") [BV.bv_sort w] G.string_sort) [x]
let unsigned_int (w:pos) (x:expr) =
  App { (S.decl BV.op_ubv2int "ubv_to_int" [BV.bv_sort w] S.int_sort) with int_params=[w] } [x]
let width (x:expr) : option pos =
  match get_sort x with
  | SortApp (BvSymbol w) [] -> if w>0 && w<=4096 then Some w else None
  | _ -> None
type conversion =
  | Decimal : expr -> conversion
  | Parsed : expr -> conversion
  | Unsigned : pos -> expr -> conversion
  | Signed : pos -> expr -> conversion
  | UnsignedInt : pos -> expr -> conversion
  | Other
let view (e:expr) =
  match e with
  | App _ [x] ->
    if get_sort x=S.int_sort && e=from_int x then Decimal x
    else if get_sort x=G.string_sort && e=to_int x then Parsed x
    else (match width x with
      | Some w ->
        if e=from_bv false w x then Unsigned w x
        else if e=from_bv true w x then Signed w x
        else if e=unsigned_int w x then UnsignedInt w x else Other
      | _ -> Other)
  | _ -> Other
let character (e:expr) : option int =
  match e with
  | App _ [] ->
    (match e with App f _ ->
       (match f.int_params with [n] ->
         if G.valid_character n && e=G.character n then Some n else None
        | _ -> None)
     | _ -> None)
  | _ -> None
let rec characters (es:list expr) : option (list int) =
  match es with
  | [] -> Some []
  | x::rest ->
    (match character x,characters rest with
     | Some c,Some cs -> Some (c::cs)
     | _ -> None)
let word (e:expr) =
  if get_sort e<>G.string_sort then None else
  match G.evaluate 16 e with
  | Some es -> if L.length es<=32 then characters es else None
  | _ -> None

type reduction =
  | StringValue : list int -> reduction
  | IntegerValue : int -> reduction
  | BooleanValue : bool -> reduction
  | RoundTrip : expr -> reduction
  | UnsignedTrip : pos -> expr -> reduction
  | EmptyTest : expr -> reduction
  | NumeralTest : expr -> int -> reduction
  | Unknown
let string_equality (x:expr) (cs:list int) =
  if cs=[] then EmptyTest x
  else let n=parse cs in
    if n>=0 && decimal n=cs then NumeralTest x n else BooleanValue false
let boolean_reduce (e:expr) =
  match C.boolean_view e with
  | C.Constant b -> BooleanValue b
  | C.Equal x y ->
    (match view x,word y with Decimal n,Some cs -> string_equality n cs | _ -> Unknown)
  | _ ->
    (match B.boolean_view e with
     | B.IntegerEqual x y -> (match S.number y with Some n -> NumeralTest x n | _ -> Unknown)
     | B.Compare B.Lt x y -> if S.zero y then EmptyTest x else Unknown
     | _ -> Unknown)
let small (n:int) = -1000000000<=n && n<=1000000000
let reduce (e:expr) : reduction =
  match view e with
  | Decimal x ->
    (match S.number x with Some n -> if small n then StringValue (decimal n) else Unknown | _ -> Unknown)
  | Unsigned w x | Signed w x ->
    (match BV.numeral x with
     | Some (_,n) -> if small n then StringValue
         (if Unsigned? (view e) then decimal n else signed_decimal (signed w n)) else Unknown
     | _ -> Unknown)
  | Parsed x ->
    (match view x with
     | Decimal n -> RoundTrip n
     | Unsigned w n -> UnsignedTrip w n
     | _ -> (match word x with Some cs -> IntegerValue (parse cs) | _ -> Unknown))
  | UnsignedInt w x -> UnsignedTrip w x
  | Other ->
    (match S.number e with
     | Some n -> IntegerValue n
     | _ ->
       (match word e with
        | Some cs -> StringValue cs
        | _ ->
          (match H.conditional e with
           | Some (condition,x,y) ->
             if get_sort e=S.int_sort && get_sort x=S.int_sort &&
                condition=B.relation B.Ge x (C.numeral 0) && S.number y=Some (-1)
             then RoundTrip x else boolean_reduce e
           | _ -> boolean_reduce e)))
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x=get_sort y &&
  (get_sort x=G.string_sort || get_sort x=S.int_sort || get_sort x=bool_sort) &&
  reduce x<>Unknown && reduce x=reduce y

type value =
  | String : list int -> value
  | Integer : int -> value
  | Boolean : bool -> value
  | Unspecified
let term_value (v:expr -> GTot (list int)) (integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (e:expr) : GTot value =
  if get_sort e=G.string_sort then String (v e)
  else if get_sort e=S.int_sort then Integer (integer e)
  else if get_sort e=bool_sort then Boolean (boolean e) else Unspecified
let reduction_value (integer:expr -> GTot int) (bits:expr -> GTot nat) (r:reduction) : GTot value =
  match r with
  | StringValue cs -> String cs
  | IntegerValue n -> Integer n
  | BooleanValue b -> Boolean b
  | RoundTrip x -> Integer (if integer x>=0 then integer x else -1)
  | UnsignedTrip _ x -> Integer (bits x)
  | EmptyTest x -> Boolean (integer x<0)
  | NumeralTest x n -> Boolean (integer x=n)
  | Unknown -> Unspecified
let primitive (v:expr -> GTot (list int)) (integer:expr -> GTot int)
    (bits:expr -> GTot nat) (e:expr) : GTot prop =
  match view e with
  | Decimal x -> v e==decimal (integer x)
  | Parsed x -> integer e==parse (v x)
  | Unsigned _ x -> v e==decimal (bits x)
  | Signed w x -> v e==signed_decimal (signed w (bits x))
  | UnsignedInt _ x -> integer e==bits x
  | Other -> True
let model (v:expr -> GTot (list int)) (el:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (bits:expr -> GTot nat) : GTot prop =
  G.model v el integer boolean /\ B.model v el integer boolean /\
  (forall n. G.valid_character n ==> el (G.character n)==n) /\
  (forall e w n. BV.numeral e==Some (w,n) ==> bits e==n) /\
  (forall (e:expr) (w:pos). width e==Some w ==> bits e<pow2 w) /\
  (forall e. primitive v integer bits e)

val lemma_decimal_parse (n:int)
  : Lemma (parse (decimal n)==(if n>=0 then n else -1))
val lemma_decimal_empty (n:int)
  : Lemma ((decimal n==[]) <==> n<0)
val lemma_decimal_canonical (n:int)
  : Lemma (decimal (parse (decimal n))==decimal n)
val lemma_decimal_injective (n:int) (m:nat)
  : Lemma ((decimal n==decimal m) <==> n==m)
val lemma_string_equality (n:int) (cs:list int)
  : Lemma ((decimal n=cs)==
      (if cs=[] then n<0 else let m=parse cs in if m>=0 && decimal m=cs then n=m else false))
val lemma_reduce (v:expr -> GTot (list int)) (el:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (bits:expr -> GTot nat) (e:expr)
  : Lemma (requires model v el integer boolean bits /\ reduce e<>Unknown)
          (ensures term_value v integer boolean e==reduction_value integer bits (reduce e))
val lemma_check_values (v:expr -> GTot (list int)) (el:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (bits:expr -> GTot nat) (x y:expr)
  : Lemma (requires model v el integer boolean bits /\ check x y)
          (ensures term_value v integer boolean x==term_value v integer boolean y)
val lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (list int)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (el:expr -> GTot int) (bits:expr -> GTot nat) (x y:expr)
  : Lemma (requires check x y /\
      model (S.typed_sequence sigma i rho sequence_project) el
            (C.typed_integer sigma i rho integer_project)
            (C.typed_boolean sigma i rho boolean_project) bits /\
      (forall (s:sort) (u v:V.value base sigma s).
        s==G.string_sort /\ sequence_project s u==sequence_project s v ==> u==v) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s==S.int_sort /\ integer_project s u==integer_project s v ==> u==v) /\
      (forall (s:sort) (u v:V.value base sigma s).
        s==bool_sort /\ boolean_project s u==boolean_project s v ==> u==v))
    (ensures V.evaluate sigma i [] rho x==V.evaluate sigma i [] rho y)

let zero_bits (w:pos) =
  App { (S.decl BV.op_numeral "bv" [] (BV.bv_sort w)) with int_params=[w;0] } []
let negate_bits (w:pos) (x:expr) =
  App { (S.decl BV.op_neg "bvneg" [BV.bv_sort w] (BV.bv_sort w)) with int_params=[w] } [x]
let signed_less (w:pos) (x y:expr) =
  App { (S.decl BV.op_slt "bvslt" [BV.bv_sort w;BV.bv_sort w] bool_sort) with int_params=[w] } [x;y]
let minus_word =
  App { (S.decl G.op_string_literal "String" [] G.string_sort) with int_params=[45] } []
let signed_result (w:pos) (x:expr) =
  H.choose (signed_less w x (zero_bits w))
    (S.concat_expr G.string_sort [minus_word;from_bv false w (negate_bits w x)])
    (from_bv false w x)
let signed_rewrite (e:expr) =
  match view e with Signed w x -> Some (signed_result w x) | _ -> None
let check_signed (x y:expr) =
  get_sort x=G.string_sort && get_sort y=G.string_sort &&
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y &&
  (signed_rewrite x=Some y || signed_rewrite y=Some x)
let signed_model (v:expr -> GTot (list int)) (el integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (bits:expr -> GTot nat) : GTot prop =
  model v el integer boolean bits /\ H.model v el integer boolean /\
  (forall (w:pos) x. width x=Some w ==>
    bits (negate_bits w x)==(pow2 w-bits x)%pow2 w) /\
  (forall (w:pos) x y. width x=Some w /\ width y=Some w ==>
    boolean (signed_less w x y)==(signed w (bits x)<signed w (bits y)))
val lemma_check_signed_values (v:expr -> GTot (list int)) (el integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (bits:expr -> GTot nat) (x y:expr)
  : Lemma (requires signed_model v el integer boolean bits /\ check_signed x y)
    (ensures v x==v y)
