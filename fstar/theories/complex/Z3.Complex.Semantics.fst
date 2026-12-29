module Z3.Complex.Semantics

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module C = Z3.Complex
module E = Z3.Arith.Polynomial
module ID = FStar.IndefiniteDescription
module L = FStar.List.Tot
module R = Z3.Proof.Clause
module X = Z3.Complex.Syntax

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

let default_interpretation () : GTot interpretation =
  { real_atom = (fun _ -> 0.0R); complex_atom = (fun _ -> C.zero);
    boolean_atom = (fun _ -> false); quotient = C.quotient_model (fun _ -> 0.0R) }

let rec nodes (e:expr) : Tot pos (decreases e) =
  match e with App _ args -> 1 + argument_nodes args | Quantifier _ _ _ body -> 1 + nodes body | _ -> 1
and argument_nodes (args:list expr) : Tot nat (decreases args) =
  match args with [] -> 0 | a :: rest -> nodes a + argument_nodes rest

let lemma_unary_nodes (f:func_decl) (a:expr)
  : Lemma (nodes a < nodes (App f [a])) =
  assert_norm (nodes (App f [a]) == 1 + nodes a)

let lemma_binary_nodes (f:func_decl) (a b:expr)
  : Lemma (nodes a < nodes (App f [a; b]) /\ nodes b < nodes (App f [a; b])) =
  assert_norm (nodes (App f [a; b]) == 1 + nodes a + nodes b)

let lemma_ternary_nodes (f:func_decl) (a b c:expr)
  : Lemma (nodes a < nodes (App f [a; b; c]) /\
           nodes b < nodes (App f [a; b; c]) /\
           nodes c < nodes (App f [a; b; c])) =
  assert_norm (nodes (App f [a; b; c]) == 1 + nodes a + nodes b + nodes c)

let rec real_value (m:interpretation) (e:expr) : GTot real (decreases %[(nodes e <: int); 0]) =
  if get_sort e <> X.real_s then m.real_atom e
  else match A.numeral e with
  | Some (n, d) -> of_int n /. of_int d
  | None ->
    (match e with
     | App f args ->
       assert_norm (nodes (App f args) == 1 + argument_nodes args);
       (match A.operation_of f args with
        | Some A.Add -> E.numeric_sum (real_arguments m args)
        | Some A.Mul -> E.numeric_product (real_arguments m args)
        | Some A.Sub -> E.numeric_subtract (real_arguments m args)
        | Some A.Div ->
          (match args with
           | [a; b] -> lemma_binary_nodes f a b; m.quotient.apply (real_value m a) (real_value m b)
           | _ -> m.real_atom e)
        | _ ->
          (match args with
           | [z] ->
             lemma_unary_nodes f z;
             if X.projection_parts e = Some (false, z) then (complex_value m z).C.re
             else if X.projection_parts e = Some (true, z) then (complex_value m z).C.im
             else m.real_atom e
           | [c; t; u] ->
             lemma_ternary_nodes f c t u;
             if f = X.ite_decl X.real_s then
               (if truth m c then real_value m t else real_value m u)
             else m.real_atom e
           | _ -> m.real_atom e))
     | _ -> m.real_atom e)

and real_arguments (m:interpretation) (args:list expr) : GTot (list real) (decreases %[(argument_nodes args <: int); 1]) =
  match args with
  | [] -> []
  | a :: rest ->
    assert_norm (argument_nodes (a :: rest) == nodes a + argument_nodes rest);
    real_value m a :: real_arguments m rest

and complex_value (m:interpretation) (e:expr) : GTot C.number (decreases %[(nodes e <: int); 2]) =
  if get_sort e = X.real_s then C.embed (real_value m e)
  else match e with
  | App f [a; b] ->
    lemma_binary_nodes f a b;
    if X.make_parts e = Some (a, b) then { C.re = real_value m a; im = real_value m b }
    else
      (match X.binary_parts e with
       | Some (o, x, y) ->
         let z = complex_value m a in
         let w = complex_value m b in
         if x = a && y = b then
           (match o with X.Add -> C.add z w | X.Subtract -> C.subtract z w |
                         X.Multiply -> C.multiply z w | X.Divide -> C.divide m.quotient z w)
         else m.complex_atom e
       | None -> m.complex_atom e)
  | App f [a] ->
    lemma_unary_nodes f a;
    if f = X.negative_decl && get_sort a = X.complex_s
    then C.negate (complex_value m a) else m.complex_atom e
  | App f [c; t; u] ->
    lemma_ternary_nodes f c t u;
    if f = X.ite_decl X.complex_s then
      (if truth m c then complex_value m t else complex_value m u)
    else m.complex_atom e
  | _ -> m.complex_atom e

and truth (m:interpretation) (e:expr) : GTot bool (decreases %[(nodes e <: int); 3]) =
  if e = R.true_expr then true else if e = R.false_expr then false
  else match e with
  | App f [a; b] ->
    lemma_binary_nodes f a b;
    if f = R.and_decl [a; b] then truth m a && truth m b
    else if f = R.eq_decl X.real_s && get_sort a = X.real_s && get_sort b = X.real_s
    then ID.strong_excluded_middle (real_value m a == real_value m b)
    else if f = R.eq_decl X.complex_s && get_sort a = X.complex_s && get_sort b = X.complex_s
    then ID.strong_excluded_middle (complex_value m a == complex_value m b)
    else m.boolean_atom e
  | App f [c; t; u] ->
    lemma_ternary_nodes f c t u;
    if f = X.ite_decl bool_sort then (if truth m c then truth m t else truth m u)
    else m.boolean_atom e
  | _ -> m.boolean_atom e

let lemma_make (m:interpretation) (a b:expr) = ()

let lemma_projection (m:interpretation) (imaginary:bool) (e:expr) =
  if imaginary then () else ()

let lemma_part (m:interpretation) (imaginary:bool) (e:expr) =
  if get_sort e = X.real_s then ()
  else match X.make_parts e with
  | Some (a, b) ->
    (match e with App _ [_; _] -> () | _ -> ());
    lemma_make m a b
  | None -> lemma_projection m imaginary e

let lemma_real_binary (m:interpretation) (o:X.operation) (a b:expr) =
  assert_norm (A.same_sort X.real_s [a; b]);
  assert_norm (L.map get_sort [a; b] == [X.real_s; X.real_s]);
  assert_norm (L.length [a; b] == 2);
  assert (real_arguments m [] == []);
  assert (real_arguments m [b] == [real_value m b]);
  assert (real_arguments m [a; b] == [real_value m a; real_value m b]);
  assert (E.numeric_sum [] == 0.0R);
  assert (E.numeric_product [] == 1.0R);
  match o with X.Add -> () | X.Subtract -> () | X.Multiply -> () | X.Divide -> ()

let lemma_real_negative (m:interpretation) (a:expr) =
  assert_norm (A.same_sort X.real_s [a]);
  assert_norm (L.map get_sort [a] == [X.real_s]);
  assert (real_arguments m [] == []);
  assert (real_arguments m [a] == [real_value m a])

let lemma_binary (m:interpretation) (e a b:expr) (o:X.operation) =
  match e with App _ [_; _] -> () | _ -> ()

let lemma_negative (m:interpretation) (e:expr) = ()

let lemma_real_equality (m:interpretation) (a b:expr) = ()
let lemma_complex_equality (m:interpretation) (a b:expr) = ()
let lemma_conjunction (m:interpretation) (a b:expr) = ()
