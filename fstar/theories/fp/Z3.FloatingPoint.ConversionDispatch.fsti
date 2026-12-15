module Z3.FloatingPoint.ConversionDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module L = FStar.List.Tot
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module C = Z3.Semantics.Core
module A = Z3.Arith.Linear.Syntax
module B = Z3.Bv.Syntax
module F = Z3.FloatingPoint.RewriteDispatch
module V = Z3.FloatingPoint.Value
module E = Z3.FloatingPoint.Encoding

let dimensions (s:sort) : option (int & int) =
  match s with
  | SortApp (FloatSymbol e p) [] -> if E.format e p then Some (e, p) else None
  | _ -> None

let width (s:sort) : option pos =
  match s with
  | SortApp (BvSymbol w) [] -> if 0 < w && w <= 4096 then Some w else None
  | _ -> None

let opcode (f:func_decl) (args:list expr) : nat =
  if f.domain <> L.map get_sort args then 0
  else match f.interp, args with
  | Some 951, [s; e; p] ->
    (match dimensions f.range, width (get_sort s), width (get_sort e), width (get_sort p) with
     | Some (eb, sb), Some sw, Some ew, Some pw ->
       if f.int_params = [] && sw = 1 && ew = eb && pw + 1 = sb then 951 else 0
     | _, _, _, _ -> 0)
  | Some 952, [bits] ->
    (match dimensions f.range, width (get_sort bits) with
     | Some (eb, sb), Some w ->
       if f.int_params = [eb; sb] && w = eb + sb then 952 else 0
     | _, _ -> 0)
  | Some op, [rm; x] ->
    if 953 <= op && op <= 956 && get_sort rm = F.rounding_sort then
      (match dimensions f.range with
       | Some (eb, sb) ->
         if f.int_params = [eb; sb] &&
            (if op = 953 then get_sort x = A.real_s
             else if op = 954 || op = 955 then Some? (width (get_sort x))
             else Some? (dimensions (get_sort x))) then op else 0
       | _ -> 0)
    else if (op = 958 || op = 959) && Some? (dimensions (get_sort x)) &&
            get_sort rm = F.rounding_sort then
      (match width f.range with Some w -> if f.int_params = [w] then op else 0 | _ -> 0)
    else 0
  | Some 957, [rm; x; scale] ->
    (match dimensions f.range with
     | Some (eb, sb) ->
       if f.int_params = [eb; sb] && get_sort rm = F.rounding_sort &&
          get_sort x = A.real_s && get_sort scale = A.int_s then 957 else 0
     | _ -> 0)
  | Some 960, [x] ->
    (match dimensions (get_sort x), width f.range with
     | Some (eb, sb), Some w ->
       if f.int_params = [] && w = eb + sb then 960 else 0
     | _, _ -> 0)
  | Some 961, [x] ->
    if f.int_params = [] && f.range = A.real_s &&
       Some? (dimensions (get_sort x)) then 961 else 0
  | Some 962, [x] ->
    if f.int_params = [] && f.range = F.rounding_sort &&
       get_sort x = B.bv_sort 3 then 962 else 0
  | _, _ -> 0

let literal (e:expr) : option V.value =
  match F.literal e with
  | Some value -> Some value
  | None ->
    (match e with
     | App f [] ->
       (match f.interp, f.int_params, dimensions f.range with
        | Some 950, [bits], Some (eb, sb) ->
          if f.domain <> [] then None
          else (match E.decode eb sb bits with
                | Some (V.Finite negative rank normal) -> Some (V.Finite negative rank normal)
                | _ -> None)
        | _, _, _ -> None)
     | _ -> None)

let constant_mode (e:expr) : option int =
  match F.rounding_literal e with
  | Some mode -> Some mode
  | None ->
    (match e with
     | App f [x] ->
       if opcode f [x] = 962 then
         (match B.numeral x with
          | Some (w, n) -> if w = 3 && 0 <= n && n <= 4 then Some n else None
          | _ -> None)
       else None
     | _ -> None)

let from_bits (s:sort) (bits:int) : option V.value =
  match dimensions s with Some (e, p) -> E.decode e p bits | _ -> None

let exact (s:sort) (q:E.rational) : option V.value =
  match dimensions s with Some (e, p) -> E.exact e p q | _ -> None

let ratio (s:sort) (v:V.value) : option E.rational =
  match dimensions s with Some (e, p) -> E.ratio e p v | _ -> None

let fields (s:sort) (sign exponent fraction:int) : option V.value =
  match dimensions s with
  | Some (e, p) ->
    if 0 <= sign && sign <= 1 && 0 <= exponent && exponent < pow2 e &&
       0 <= fraction && fraction < pow2 (p - 1) then
      E.decode e p (sign * pow2 (e + p - 1) + exponent * pow2 (p - 1) + fraction)
    else None
  | _ -> None

let signed (w:pos) (n:int) : int = if n >= pow2 (w - 1) then n - pow2 w else n

let scale (q:E.rational) (exponent:int) : option E.rational =
  if exponent < -256 || exponent > 256 then None
  else let n, d = q in
    if exponent >= 0 then Some (n * pow2 exponent, d)
    else Some (n, d * pow2 (-exponent))

let rec constant_float (e:expr) : Tot (option V.value) (decreases e) =
  match literal e with
  | Some value -> Some value
  | None ->
    (match e with
     | App f [x] ->
       let op = opcode f [x] in
       if op = 952 then
         (match B.numeral x with Some (_, n) -> from_bits f.range n | _ -> None)
       else
         (match constant_float x with
          | Some value ->
            if F.opcode f [x] = 905 then Some (V.neg value)
            else if F.opcode f [x] = 906 then Some (V.absolute value)
            else None
          | _ -> None)
     | App f [x; y] ->
       let op = opcode f [x; y] in
       if 953 <= op && op <= 956 && Some? (constant_mode x) then
         if op = 953 then
           (match A.numeral y with Some q -> exact f.range q | _ -> None)
         else if op = 954 || op = 955 then
           (match B.numeral y with
            | Some (w, n) -> exact f.range ((if op = 954 then signed w n else n), 1)
            | _ -> None)
         else
           (match constant_float y with
            | Some (V.NaN) -> Some V.NaN
            | Some (V.Infinity n) -> Some (V.Infinity n)
            | Some (V.Zero n) -> Some (V.Zero n)
            | Some value ->
              (match ratio (get_sort y) value with Some q -> exact f.range q | _ -> None)
            | _ -> None)
       else
         (match constant_float x, constant_float y with
          | Some a, Some b -> E.minimum (F.opcode f [x; y]) a b
          | _, _ -> None)
     | App f [x; y; z] ->
       let op = opcode f [x; y; z] in
       if op = 951 then
         (match B.numeral x, B.numeral y, B.numeral z with
          | Some (_, a), Some (_, b), Some (_, c) -> fields f.range a b c
          | _, _, _ -> None)
       else if op = 957 && Some? (constant_mode x) then
         (match A.numeral y, A.numeral z with
          | Some q, Some (n, d) ->
            if d = 1 then
              (match scale q n with Some scaled -> exact f.range scaled | _ -> None)
            else None
          | _, _ -> None)
       else None
     | _ -> None)

let integer_bits (s:sort) (op:nat) (q:E.rational) : option int =
  let n, d = q in
  match width s with
  | Some w ->
    if n % d <> 0 then None
    else let value = n / d in
      if op = 958 && -pow2 (w - 1) <= value && value < pow2 (w - 1) then
        Some (if value < 0 then value + pow2 w else value)
      else if op = 959 && 0 <= value && value < pow2 w then Some value
      else None
  | _ -> None

let constant_bv (e:expr) : option int =
  match B.numeral e with
  | Some (_, n) -> Some n
  | None ->
    (match e with
     | App f [x] ->
       if opcode f [x] = 960 then
         (match dimensions (get_sort x), constant_float x with
          | Some (eb, sb), Some value -> E.encode eb sb value
          | _, _ -> None)
       else None
     | App f [rm; x] ->
       let op = opcode f [rm; x] in
       if (op = 958 || op = 959) && Some? (constant_mode rm) then
         (match constant_float x with
          | Some value ->
            (match ratio (get_sort x) value with Some q -> integer_bits f.range op q | _ -> None)
          | _ -> None)
       else None
     | _ -> None)

let constant_real (e:expr) : option E.rational =
  match A.numeral e with
  | Some q -> if get_sort e = A.real_s then Some q else None
  | None ->
    (match e with
     | App f [x] ->
       if opcode f [x] = 961 then
         (match constant_float x with Some value -> ratio (get_sort x) value | _ -> None)
       else None
     | _ -> None)

let constant_bool (e:expr) : option bool =
  if e = R.true_expr then Some true
  else if e = R.false_expr then Some false
  else match e with
  | App f [x] ->
    let op = F.opcode f [x] in
    if 912 <= op && op <= 918 then
      (match constant_float x with Some v -> Some (V.predicate op v) | _ -> None)
    else None
  | _ -> None

let choice (e:expr) : option (expr & expr & expr) =
  match e with
  | App f [c; x; y] ->
    if f = C.ite_decl (get_sort x) && get_sort c = bool_sort &&
       get_sort x = get_sort y then Some (c, x, y) else None
  | _ -> None

let directed (a b:expr) : bool =
  match a with
  | App f [x] ->
    let op = F.opcode f [x] in
    if 912 <= op && op <= 918 then
      (match choice x with
       | Some (c, yes, no) ->
         (match constant_float yes, constant_float no with
          | Some v, Some w ->
            V.predicate op v && not (V.predicate op w) &&
            (b = c || choice b = Some (c, R.true_expr, R.false_expr))
          | _, _ -> false)
       | _ -> false)
    else false
  | _ -> false

let constant_equal (a b:expr) : bool =
  let s = get_sort a in
  if F.floating_sort s then
    (match constant_float a, constant_float b with Some x, Some y -> x = y | _, _ -> false)
  else if s = bool_sort then
    (match constant_bool a, constant_bool b with Some x, Some y -> x = y | _, _ -> false)
  else if s = F.rounding_sort then
    (match constant_mode a, constant_mode b with Some x, Some y -> x = y | _, _ -> false)
  else if s = A.real_s then
    (match constant_real a, constant_real b with Some x, Some y -> x = y | _, _ -> false)
  else if Some? (width s) then
    (match constant_bv a, constant_bv b with Some x, Some y -> x = y | _, _ -> false)
  else false

let check (a b:expr) : bool =
  get_sort a = get_sort b && Some? (arguments_budget 256 [a; b]) &&
  D.scoped [] a && D.scoped [] b &&
  (constant_equal a b || directed a b || directed b a)

noeq type interpretation = {
  base: F.interpretation;
  bits: expr -> GTot int;
  real_value: expr -> GTot FStar.Real.real;
  rounded: sort -> int -> E.rational -> GTot V.value;
}

val number (m:interpretation) (e:expr) : GTot V.value
val word (m:interpretation) (e:expr) : GTot int
val mode (m:interpretation) (e:expr) : GTot int
val truth (m:interpretation) (e:expr) : GTot bool
val real_number (m:interpretation) (e:expr) : GTot FStar.Real.real

let equivalent (m:interpretation) (a b:expr) : prop =
  let s = get_sort a in
  if F.floating_sort s then number m a == number m b
  else if s = bool_sort then truth m a == truth m b
  else if s = F.rounding_sort then mode m a == mode m b
  else if s = A.real_s then real_number m a == real_number m b
  else word m a == word m b

val lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures equivalent m a b)
