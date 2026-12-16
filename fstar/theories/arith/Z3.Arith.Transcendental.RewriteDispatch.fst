module Z3.Arith.Transcendental.RewriteDispatch

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module T = Z3ArithTranscendentals

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

let rec nodes (e:expr) : Tot pos (decreases e) =
  match e with App _ args -> 1 + argument_nodes args | Quantifier _ _ _ body -> 1 + nodes body | _ -> 1
and argument_nodes (args:list expr) : Tot nat (decreases args) =
  match args with [] -> 0 | a :: rest -> nodes a + argument_nodes rest

let rec value (m:interpretation) (e:expr) : GTot real (decreases (nodes e)) =
  if get_sort e <> A.real_s then m.atom e
  else match A.numeral e with
  | Some (n, d) -> of_int n /. of_int d
  | None ->
    (match e with
     | App f [x] ->
       assert_norm (nodes (App f [x]) == 1 + nodes x);
       (match operation_of f with
        | Some o -> if get_sort x = A.real_s then meaning m o (value m x) else m.atom e
        | None -> m.atom e)
     | App f [x; y] ->
       assert_norm (nodes (App f [x; y]) == 1 + nodes x + nodes y);
       if get_sort x <> A.real_s || get_sort y <> A.real_s then m.atom e
       else if f = division_decl then m.quotient.apply (value m x) (value m y)
       else if f = arithmetic_decl Add then value m x +. value m y
       else if f = arithmetic_decl Subtract then value m x -. value m y
       else if f = arithmetic_decl Multiply then value m x *. value m y
       else m.atom e
     | App f [] -> if f = pi_decl then m.basis.T.pi else m.atom e
     | _ -> m.atom e)

let lemma_number (m:interpretation) (n:int)
  : Lemma (value m (number n) == of_int n) =
  assert_norm (get_sort (number n) == A.real_s /\ A.numeral (number n) == Some (n, 1))

let lemma_operation (o:operation)
  : Lemma (operation_of (declaration o) == Some o) =
  match o with Exp -> () | Log -> () | Sin -> () | Cos -> () | Tan -> ()
let lemma_read (f:func_decl) (o:operation)
  : Lemma (requires operation_of f == Some o) (ensures f == declaration o) = ()
let lemma_unary (m:interpretation) (o:operation) (x:expr)
  : Lemma (requires get_sort x == A.real_s)
          (ensures value m (unary o x) == meaning m o (value m x)) =
  lemma_operation o;
  assert_norm (get_sort (unary o x) == A.real_s /\ A.numeral (unary o x) == None)
let lemma_division (m:interpretation) (x y:expr)
  : Lemma (requires get_sort x == A.real_s /\ get_sort y == A.real_s)
          (ensures value m (division x y) == m.quotient.apply (value m x) (value m y)) =
  assert_norm (get_sort (division x y) == A.real_s /\ A.numeral (division x y) == None)
let lemma_binary (m:interpretation) (o:arithmetic) (x y:expr)
  : Lemma (requires get_sort x == A.real_s /\ get_sort y == A.real_s)
          (ensures value m (binary o x y) == arithmetic_meaning o (value m x) (value m y)) =
  match o with Add -> () | Subtract -> () | Multiply -> ()
let lemma_angles (m:interpretation)
  : Lemma (value m pi_term == m.basis.T.pi /\
           value m half_pi == m.basis.T.pi /. 2.0R /\
           value m two_pi == 2.0R *. m.basis.T.pi) =
  assert_norm (A.numeral pi_term == None /\ A.numeral half == Some (1, 2));
  lemma_number m 2;
  lemma_binary m Multiply half pi_term;
  lemma_binary m Multiply (number 2) pi_term

let lemma_contract (m:interpretation) (a b:expr) =
  match a with
  | App f [x] ->
    (match operation_of f with
     | None -> ()
     | Some o ->
       lemma_read f o;
       lemma_unary m o x;
       lemma_number m 0;
       lemma_number m 1;
       match o with
       | Exp -> T.lemma_exp_zero m.basis
       | Sin | Cos -> T.lemma_trig_zero m.basis m.quotient
       | Log ->
         if x = number 1 then T.lemma_ln_one m.basis m.outside_log
         else (match x with
           | App g [y] ->
             lemma_unary m Exp y;
             T.lemma_ln_exp m.basis m.outside_log (value m y)
           | _ -> ())
       | Tan ->
         if x = number 0 then T.lemma_trig_zero m.basis m.quotient
         else (
           lemma_unary m Sin x;
           lemma_unary m Cos x;
           lemma_division m (unary Sin x) (unary Cos x);
           T.lemma_tan_expansion m.basis m.quotient (value m x)))
  | _ -> ()

let lemma_angle_contract (m:interpretation) (a b:expr)
  : Lemma (requires angle_contract a == Some b) (ensures value m a == value m b) =
  lemma_angles m;
  lemma_number m 0;
  lemma_number m 1;
  lemma_number m (-1);
  T.lemma_trig_zero m.basis m.quotient;
  T.lemma_trig_pi m.basis;
  T.lemma_trig_half_pi m.basis;
  T.lemma_trig_period m.basis 0.0R;
  assert (m.quotient.apply 0.0R (0.0R -. 1.0R) == 0.0R);
  match a with
  | App f [x] ->
    (match operation_of f with
     | Some o -> lemma_read f o; lemma_unary m o x
     | None -> ())
  | _ -> ()

let lemma_period_contract (m:interpretation) (a b:expr)
  : Lemma (requires period_contract a == Some b) (ensures value m a == value m b) =
  lemma_angles m;
  match a with
  | App f [x] ->
    (match operation_of f with
     | Some o ->
       lemma_read f o;
       lemma_unary m o x;
       lemma_binary m Subtract x two_pi;
       lemma_unary m o (binary Subtract x two_pi);
       let y = value m x -. 2.0R *. m.basis.T.pi in
       assert (y +. 2.0R *. m.basis.T.pi == value m x);
       (match o with
        | Sin | Cos -> T.lemma_trig_period m.basis y
        | Tan -> T.lemma_tan_period m.basis m.quotient y
        | _ -> ())
     | None -> ())
  | _ -> ()

let lemma_phase_contract (m:interpretation) (a b:expr)
  : Lemma (requires phase_contract a == Some b) (ensures value m a == value m b) =
  lemma_angles m;
  match a with
  | App f [x] ->
    (match operation_of f with
     | Some o ->
       lemma_read f o;
       lemma_unary m o x;
       let rest = binary Subtract x half_pi in
       lemma_binary m Subtract x half_pi;
       lemma_unary m Sin rest;
       lemma_unary m Cos rest;
       lemma_number m (-1);
       lemma_binary m Multiply (number (-1)) (unary Sin rest);
       let y = value m x -. m.basis.T.pi /. 2.0R in
       assert (y +. m.basis.T.pi /. 2.0R == value m x);
       T.lemma_trig_phase m.basis y
     | None -> ())
  | _ -> ()

#push-options "--fuel 0 --ifuel 0"
let lemma_forward (m:interpretation) (a b:expr)
  : Lemma (requires forward a b) (ensures value m a == value m b) =
  if contract a = Some b then lemma_contract m a b
  else if angle_contract a = Some b then lemma_angle_contract m a b
  else if period_contract a = Some b then lemma_period_contract m a b
  else lemma_phase_contract m a b
let lemma_check (m:interpretation) (a b:expr) =
  if forward a b then lemma_forward m a b else lemma_forward m b a
#pop-options
