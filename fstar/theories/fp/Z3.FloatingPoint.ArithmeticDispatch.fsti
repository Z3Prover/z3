module Z3.FloatingPoint.ArithmeticDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module L = FStar.List.Tot
module D = Z3.Ast.Scope
module F = Z3.FloatingPoint.RewriteDispatch
module V = Z3.FloatingPoint.Value

let opcode (f:func_decl) (args:list expr) : nat =
  if f.domain <> L.map get_sort args || f.int_params <> [] ||
     not (F.floating_sort f.range) then 0
  else match f.interp, args with
  | Some op, [x; y] ->
    if op = 929 && get_sort x = f.range && get_sort y = f.range then op
    else if (op = 927 || op = 928) &&
            get_sort x = F.rounding_sort && get_sort y = f.range then op
    else 0
  | Some op, [rm; x; y] ->
    if 922 <= op && op <= 925 && get_sort rm = F.rounding_sort &&
       get_sort x = f.range && get_sort y = f.range then op else 0
  | Some op, [rm; x; y; z] ->
    if op = 926 && get_sort rm = F.rounding_sort && get_sort x = f.range &&
       get_sort y = f.range && get_sort z = f.range then op else 0
  | _, _ -> 0

let special_add (rm:int) (x y:V.value) : option V.value =
  match x, y with
  | V.NaN, _ | _, V.NaN -> Some V.NaN
  | V.Infinity a, V.Infinity b ->
    Some (if a = b then V.Infinity a else V.NaN)
  | V.Infinity a, _ | _, V.Infinity a -> Some (V.Infinity a)
  | V.Zero a, V.Zero b -> Some (V.Zero (if a = b then a else rm = 3))
  | _, _ -> None

let special_mul (x y:V.value) : option V.value =
  match x, y with
  | V.NaN, _ | _, V.NaN -> Some V.NaN
  | V.Infinity _, V.Zero _ | V.Zero _, V.Infinity _ -> Some V.NaN
  | V.Infinity a, _ -> Some (V.Infinity (a <> V.sign y))
  | _, V.Infinity b -> Some (V.Infinity (V.sign x <> b))
  | V.Zero a, _ -> Some (V.Zero (a <> V.sign y))
  | _, V.Zero b -> Some (V.Zero (V.sign x <> b))
  | _, _ -> None

let special_div (x y:V.value) : option V.value =
  match x, y with
  | V.NaN, _ | _, V.NaN -> Some V.NaN
  | V.Infinity _, V.Infinity _ | V.Zero _, V.Zero _ -> Some V.NaN
  | V.Infinity a, _ -> Some (V.Infinity (a <> V.sign y))
  | _, V.Infinity b -> Some (V.Zero (V.sign x <> b))
  | _, V.Zero b -> Some (V.Infinity (V.sign x <> b))
  | V.Zero a, _ -> Some (V.Zero (a <> V.sign y))
  | _, _ -> None

let special_rem (x y:V.value) : option V.value =
  match x, y with
  | V.NaN, _ | _, V.NaN | V.Infinity _, _ | _, V.Zero _ -> Some V.NaN
  | _, V.Infinity _ -> Some x
  | V.Zero a, _ -> Some (V.Zero a)
  | _, _ -> None

let special_unary (op:nat) (x:V.value) : option V.value =
  if op = 927 then
    match x with
    | V.NaN -> Some V.NaN
    | V.Infinity true | V.Finite true _ _ -> Some V.NaN
    | V.Infinity false -> Some (V.Infinity false)
    | V.Zero a -> Some (V.Zero a)
    | _ -> None
  else if op = 928 then
    match x with V.Finite _ _ _ -> None | _ -> Some x
  else None

let special_binary (op:nat) (rm:int) (x y:V.value) : option V.value =
  if op = 922 then special_add rm x y
  else if op = 923 then special_add rm x (V.neg y)
  else if op = 924 then special_mul x y
  else if op = 925 then special_div x y
  else if op = 929 then special_rem x y
  else None

let special_fma (rm:int) (x y z:V.value) : option V.value =
  if V.is_nan x || V.is_nan y || V.is_nan z then Some V.NaN
  else match special_mul x y with
  | Some product -> special_add rm product z
  | None -> None

let rec constant_float (e:expr) : Tot (option V.value) (decreases e) =
  match F.literal e with
  | Some value -> Some value
  | None ->
    match e with
    | App f [x] ->
      (match constant_float x with
       | Some value ->
         if F.opcode f [x] = 905 then Some (V.neg value)
         else if F.opcode f [x] = 906 then Some (V.absolute value)
         else None
       | _ -> None)
    | App f [x; y] ->
      let op = opcode f [x; y] in
      if op = 927 || op = 928 then
        (match F.rounding_literal x, constant_float y with
         | Some _, Some value -> special_unary op value
         | _, _ -> None)
      else if op = 929 then
        (match constant_float x, constant_float y with
         | Some a, Some b -> special_binary op 0 a b
         | _, _ -> None)
      else None
    | App f [rm; x; y] ->
      let op = opcode f [rm; x; y] in
      (match F.rounding_literal rm, constant_float x, constant_float y with
       | Some mode, Some a, Some b -> special_binary op mode a b
       | _, _, _ -> None)
    | App f [rm; x; y; z] ->
      if opcode f [rm; x; y; z] = 926 then
        (match F.rounding_literal rm, constant_float x, constant_float y, constant_float z with
         | Some mode, Some a, Some b, Some c -> special_fma mode a b c
         | _, _, _, _ -> None)
      else None
    | _ -> None

let directed (a b:expr) : bool =
  match a with
  | App f [rm; x; y] ->
    if opcode f [rm; x; y] = 923 then
      (match b with
       | App g [mode; u; App h [v]] ->
         opcode g [mode; u; App h [v]] = 922 && mode = rm && u = x &&
         v = y && F.opcode h [v] = 905
       | _ -> false)
    else false
  | App f [rm; x; y; z] ->
    opcode f [rm; x; y; z] = 926 &&
    (F.literal x = Some V.NaN || F.literal y = Some V.NaN || F.literal z = Some V.NaN) &&
    F.literal b = Some V.NaN
  | _ -> false

let constant_equal (a b:expr) : bool =
  match constant_float a, constant_float b with
  | Some x, Some y -> x = y
  | _, _ -> false

let check (a b:expr) : bool =
  F.floating_sort (get_sort a) && get_sort a = get_sort b &&
  Some? (arguments_budget 256 [a; b]) && D.scoped [] a && D.scoped [] b &&
  (constant_equal a b || directed a b || directed b a)

(* Finite rounding is deliberately unconstrained, not approximated by a
   rewrite conclusion. Subtraction shares addition's primitive semantics. *)
noeq type interpretation = {
  base: F.interpretation;
  finite_unary: nat -> sort -> int -> V.value -> GTot V.value;
  finite_binary: nat -> sort -> int -> V.value -> V.value -> GTot V.value;
  finite_fma: sort -> int -> V.value -> V.value -> V.value -> GTot V.value;
}

val number (m:interpretation) (e:expr) : GTot V.value
let equivalent (m:interpretation) (a b:expr) : prop = number m a == number m b
val lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures equivalent m a b)
