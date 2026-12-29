module Z3.FloatingPoint.RewriteDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module R = Z3.Proof.Clause
module V = Z3.FloatingPoint.Value

let rec number (m:interpretation) (e:expr) : GTot V.value (decreases e) =
  match literal e with
  | Some v -> v
  | None ->
    (match e with
     | App f [a] ->
       let op = opcode f [a] in
       if op = 905 then V.neg (number m a)
       else if op = 906 then V.absolute (number m a)
       else m.floating e
     | App f [a; b] ->
       let op = opcode f [a; b] in
       if op = 919 || op = 920 then
         let x = number m a in
         let y = number m b in
         if V.is_nan x then y else if V.is_nan y then x else m.floating e
       else m.floating e
     | _ -> m.floating e)

let mode (m:interpretation) (e:expr) : GTot int =
  match rounding_literal e with Some n -> n | None -> m.rounding e

let truth (m:interpretation) (e:expr) : GTot bool =
  if e = R.true_expr then true
  else if e = R.false_expr then false
  else match e with
  | App f [a] ->
    let op = opcode f [a] in
    if 912 <= op && op <= 918 then V.predicate op (number m a) else m.boolean e
  | App f [a; b] ->
    let op = opcode f [a; b] in
    if 907 <= op && op <= 911 then V.comparison op (number m a) (number m b)
    else if f = R.eq_decl (get_sort a) && get_sort a = get_sort b then
      if floating_sort (get_sort a) then number m a = number m b
      else if get_sort a = rounding_sort then mode m a = mode m b
      else m.boolean e
    else m.boolean e
  | _ -> m.boolean e

let rec lemma_constant_float (m:interpretation) (e:expr)
  : Lemma (match constant_float e with Some v -> number m e == v | None -> True)
    (decreases e) =
  match e with
  | App f [a] -> lemma_constant_float m a
  | _ -> ()

let lemma_constant_bool (m:interpretation) (e:expr)
  : Lemma (match constant_bool e with Some v -> truth m e == v | None -> True) =
  match e with
  | App f [a] -> lemma_constant_float m a
  | App f [a; b] ->
    lemma_constant_float m a;
    lemma_constant_float m b
  | _ -> ()

let lemma_literal (m:interpretation) (e:expr)
  : Lemma (match literal e with Some v -> number m e == v | None -> True) =
  ()

let lemma_directed (m:interpretation) (a b:expr)
  : Lemma (requires directed a b /\ get_sort a == get_sort b)
          (ensures equivalent m a b) =
  match a with
  | App f [x] ->
    (match x with
     | App g [y] ->
       if opcode f [x] = 905 then V.lemma_neg_twice (number m y)
       else V.lemma_absolute_twice (number m y)
     | _ -> ())
  | App f [x; y] ->
    let op = opcode f [x; y] in
    lemma_literal m x;
    lemma_literal m y;
    if op = 919 || op = 920 then ()
    else if literal x = Some V.NaN || literal y = Some V.NaN then (
      V.lemma_nan_comparison op (number m x);
      V.lemma_nan_comparison op (number m y))
    else if (op = 907 || op = 909) && x = y then
      V.lemma_less_self (number m x)
    else ()
  | _ -> ()

let lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures equivalent m a b) =
  if constant_equal a b then (
    lemma_constant_float m a;
    lemma_constant_float m b;
    lemma_constant_bool m a;
    lemma_constant_bool m b)
  else if directed a b then lemma_directed m a b
  else lemma_directed m b a
