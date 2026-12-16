module Z3.FloatingPoint.IntegerDispatch

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module V = Z3.FloatingPoint.Value
module R = Z3.Proof.Clause
module T = Z3.Ast.Tags

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let integer (m:interpretation) (e:expr) : GTot int =
  match e with
  | App f [] ->
    (match f.int_params with [n;d] -> if d = 1 && e = numeral n then n else m.integer_atom e
     | _ -> m.integer_atom e)
  | _ -> m.integer_atom e
let number (m:interpretation) (e:expr) : GTot V.value =
  match integer_cast e with
  | Some (rm,x) -> round_integer rm (integer m x)
  | _ -> m.floating_atom e
let rec truth (m:interpretation) (e:expr) : GTot bool (decreases e) =
  if e = R.false_expr then false
  else if e = R.true_expr then true
  else match e with
  | App f [x] ->
    if f = boolean_decl T.op_not then not (truth m x)
    else if f = predicate_decl 913 then V.predicate 913 (number m x)
    else if f = predicate_decl 915 then V.predicate 915 (number m x)
    else m.boolean_atom e
  | App f [x;y] ->
    if f = boolean_decl T.op_or then truth m x || truth m y
    else if f = boolean_decl T.op_and then truth m x && truth m y
    else if f = R.eq_decl A.int_s then integer m x = integer m y
    else if f = comparison_decl true then integer m x >= integer m y
    else if f = comparison_decl false then integer m x <= integer m y
    else m.boolean_atom e
  | _ -> m.boolean_atom e

let overflow_value (rm:nat) (n:int) : bool =
  if rm <= 1 then n >= 16 || n <= -16
  else if rm = 2 then n >= 16 else if rm = 3 then n <= -16 else false
let lemma_round_classification (rm:nat) (n:int)
  : Lemma (V.predicate 913 (round_integer rm n) == overflow_value rm n /\
           V.predicate 915 (round_integer rm n) == (n <> 0 && not (overflow_value rm n))) = ()
let lemma_numeral (m:interpretation) (n:int)
  : Lemma (integer m (numeral n) == n) = ()
let lemma_comparison (m:interpretation) (x:expr) (n:int) (up:bool)
  : Lemma (truth m (App (comparison_decl up) [x;numeral n]) ==
           (if up then integer m x >= n else integer m x <= n)) =
  lemma_numeral m n
let lemma_overflow (m:interpretation) (rm:nat) (x:expr)
  : Lemma (truth m (overflow rm x) == overflow_value rm (integer m x)) =
  lemma_comparison m x 16 true; lemma_comparison m x (-16) false
let lemma_not_value (m:interpretation) (x:expr)
  : Lemma (truth m (negate x) == not (truth m x)) = ()
let lemma_and_value (m:interpretation) (x y:expr)
  : Lemma (truth m (App (boolean_decl T.op_and) [x;y]) == (truth m x && truth m y)) = ()
let lemma_equal_value (m:interpretation) (x y:expr)
  : Lemma (truth m (App (R.eq_decl A.int_s) [x;y]) == (integer m x = integer m y)) = ()
let lemma_normal (m:interpretation) (rm:nat) (x:expr)
  : Lemma (truth m (normal rm x) == (integer m x <> 0 && not (overflow_value rm (integer m x)))) =
  let equality = App (R.eq_decl A.int_s) [x;numeral 0] in
  lemma_numeral m 0; lemma_overflow m rm x;
  lemma_equal_value m x (numeral 0);
  lemma_not_value m equality; lemma_not_value m (overflow rm x);
  lemma_and_value m (negate equality) (negate (overflow rm x))
let lemma_predicate (m:interpretation) (f:func_decl) (x:expr)
  : Lemma (requires f == predicate_decl 913 \/ f == predicate_decl 915)
          (ensures truth m (App f [x]) ==
                   (if f = predicate_decl 913 then V.predicate 913 (number m x)
                    else V.predicate 915 (number m x))) = ()
let lemma_rewrite (m:interpretation) (a b:expr)
  : Lemma (requires rewrite a == Some b) (ensures truth m a == truth m b) =
  match a with
  | App f [x] ->
    (match integer_cast x with
     | Some (rm,i) ->
       lemma_round_classification rm (integer m i);
       lemma_predicate m f x;
       if f = predicate_decl 913 then lemma_overflow m rm i else lemma_normal m rm i
     | _ -> ())
  | _ -> ()
let lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures truth m a == truth m b) =
  if rewrite a = Some b then lemma_rewrite m a b else lemma_rewrite m b a
