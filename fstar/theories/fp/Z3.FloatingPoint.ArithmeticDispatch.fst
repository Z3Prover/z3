module Z3.FloatingPoint.ArithmeticDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --using_facts_from '* -Z3.FloatingPoint.ArithmeticDispatch.special_add -Z3.FloatingPoint.ArithmeticDispatch.special_mul -Z3.FloatingPoint.ArithmeticDispatch.special_div -Z3.FloatingPoint.ArithmeticDispatch.special_rem -Z3.FloatingPoint.ArithmeticDispatch.special_unary -Z3.FloatingPoint.ArithmeticDispatch.special_fma'"

open Z3.Ast.Syntax
module F = Z3.FloatingPoint.RewriteDispatch
module V = Z3.FloatingPoint.Value

let choose (result:option V.value) (fallback:V.value) : V.value =
  match result with Some value -> value | None -> fallback

let mode (m:interpretation) (e:expr) : GTot int =
  match F.rounding_literal e with Some value -> value | None -> m.base.rounding e

let unary (m:interpretation) (op:nat) (s:sort) (rm:int) (x:V.value) : GTot V.value =
  choose (special_unary op x) (m.finite_unary op s rm x)

let binary (m:interpretation) (op:nat) (s:sort) (rm:int) (x y:V.value) : GTot V.value =
  choose (special_binary op rm x y)
    (m.finite_binary (if op = 923 then 922 else op) s rm x (if op = 923 then V.neg y else y))

let fused (m:interpretation) (s:sort) (rm:int) (x y z:V.value) : GTot V.value =
  choose (special_fma rm x y z) (m.finite_fma s rm x y z)

let rec number (m:interpretation) (e:expr) : GTot V.value (decreases e) =
  match F.literal e with
  | Some value -> value
  | None ->
    match e with
    | App f [x] ->
      if F.opcode f [x] = 905 then V.neg (number m x)
      else if F.opcode f [x] = 906 then V.absolute (number m x)
      else F.number m.base e
    | App f [x; y] ->
      let op = opcode f [x; y] in
      if op = 927 || op = 928 then unary m op f.range (mode m x) (number m y)
      else if op = 929 then binary m op f.range 0 (number m x) (number m y)
      else F.number m.base e
    | App f [rm; x; y] ->
      let op = opcode f [rm; x; y] in
      if 922 <= op && op <= 925 then
        binary m op f.range (mode m rm) (number m x) (number m y)
      else F.number m.base e
    | App f [rm; x; y; z] ->
      if opcode f [rm; x; y; z] = 926 then
        fused m f.range (mode m rm) (number m x) (number m y) (number m z)
      else F.number m.base e
    | _ -> F.number m.base e

let lemma_literal (m:interpretation) (e:expr)
  : Lemma (match F.literal e with Some value -> number m e == value | None -> True) =
  ()

let rec lemma_constant (m:interpretation) (e:expr)
  : Lemma (match constant_float e with Some value -> number m e == value | None -> True)
    (decreases e) =
  match e with
  | App _ [x] -> lemma_constant m x
  | App _ [x; y] -> lemma_constant m x; lemma_constant m y
  | App _ [rm; x; y] -> lemma_constant m x; lemma_constant m y
  | App _ [rm; x; y; z] ->
    lemma_constant m x; lemma_constant m y; lemma_constant m z
  | _ -> ()

let lemma_sub (m:interpretation) (a b:expr)
  : Lemma (requires directed a b /\ (match a with App _ [_; _; _] -> True | _ -> False))
          (ensures equivalent m a b) =
  match a, b with
  | App _ [rm; x; y], App _ [mode; u; App _ [v]] -> ()
  | _, _ -> ()

#push-options "--using_facts_from '* -Z3.FloatingPoint.ArithmeticDispatch.special_add -Z3.FloatingPoint.ArithmeticDispatch.special_mul -Z3.FloatingPoint.ArithmeticDispatch.special_div -Z3.FloatingPoint.ArithmeticDispatch.special_rem -Z3.FloatingPoint.ArithmeticDispatch.special_unary'"
let lemma_nan_fma (m:interpretation) (a b:expr)
  : Lemma (requires directed a b /\ (match a with App _ [_; _; _; _] -> True | _ -> False))
          (ensures equivalent m a b) =
  match a with
  | App _ [rm; x; y; z] ->
    lemma_literal m x; lemma_literal m y; lemma_literal m z; lemma_literal m b
  | _ -> ()
#pop-options

let lemma_directed (m:interpretation) (a b:expr)
  : Lemma (requires directed a b) (ensures equivalent m a b) =
  match a with
  | App _ [_; _; _] -> lemma_sub m a b
  | App _ [_; _; _; _] -> lemma_nan_fma m a b
  | _ -> ()

let lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures equivalent m a b) =
  if constant_equal a b then (
    lemma_constant m a;
    lemma_constant m b)
  else if directed a b then lemma_directed m a b
  else lemma_directed m b a
