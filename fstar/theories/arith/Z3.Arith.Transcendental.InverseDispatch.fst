module Z3.Arith.Transcendental.InverseDispatch

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module C = Z3.Complex
module F = FStar.Math.Pow
module P = Z3.Arith.Real.Power
module S = FStar.Math.Sqrt
module T = Z3ArithTranscendentals
module X = Z3.Arith.Transcendental.RewriteDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

let rec nodes (e:expr) : Tot pos (decreases e) =
  match e with App _ args -> 1 + argument_nodes args | Quantifier _ _ _ body -> 1 + nodes body | _ -> 1
and argument_nodes (args:list expr) : Tot nat (decreases args) =
  match args with [] -> 0 | a :: rest -> nodes a + argument_nodes rest

let rec value (m:interpretation) (e:expr) : GTot real (decreases (nodes e)) =
  if get_sort e <> A.real_s then m.base.X.atom e
  else match A.numeral e with
  | Some (n, d) -> of_int n /. of_int d
  | None ->
    (match e with
     | App f [x] ->
       assert_norm (nodes (App f [x]) == 1 + nodes x);
       if get_sort x <> A.real_s then m.base.X.atom e
       else (match operation_of f with
        | Some o -> meaning m o (value m x)
        | None ->
          (match X.operation_of f with
           | Some o -> X.meaning m.base o (value m x)
           | None -> if f = negation_decl then 0.0R -. value m x else m.base.X.atom e))
     | App f [x; y] ->
       assert_norm (nodes (App f [x; y]) == 1 + nodes x + nodes y);
       if get_sort x <> A.real_s || get_sort y <> A.real_s then m.base.X.atom e
       else if f = X.division_decl then m.base.X.quotient.apply (value m x) (value m y)
       else if f = X.arithmetic_decl X.Add then value m x +. value m y
       else if f = X.arithmetic_decl X.Subtract then value m x -. value m y
       else if f = X.arithmetic_decl X.Multiply then value m x *. value m y
       else if f = power_decl then P.power m.power_classifier (value m x) (value m y)
       else m.base.X.atom e
     | App f [] -> if f = X.pi_decl then m.base.X.basis.T.pi else m.base.X.atom e
     | _ -> m.base.X.atom e)

#push-options "--using_facts_from 'Prims FStar.Real FStar.Pervasives FStar.Pervasives.Native Z3.Ast.Syntax Z3.Ast.Tags Z3.Arith.Linear.Syntax Z3.Arith.Transcendental.InverseDispatch Z3.Arith.Transcendental.RewriteDispatch'"
let lemma_fraction (m:interpretation) (n:int) (d:pos)
  : Lemma (get_sort (fraction n d) == A.real_s /\
           value m (fraction n d) == of_int n /. of_int d) =
  assert (d > 0);
  assert (get_sort (fraction n d) == A.real_s /\ A.numeral (fraction n d) == Some (n, d))
let lemma_number (m:interpretation) (n:int)
  : Lemma (get_sort (X.number n) == A.real_s /\ value m (X.number n) == of_int n) =
  lemma_fraction m n 1
let lemma_numeral_value (m:interpretation) (e:expr) (n:int) (d:pos)
  : Lemma (requires get_sort e == A.real_s /\ A.numeral e == Some (n, d))
          (ensures value m e == of_int n /. of_int d) = ()
let lemma_operation (o:operation)
  : Lemma (operation_of (declaration o) == Some o) =
  match o with Asin -> () | Acos -> () | Atan -> () | Sinh -> () | Cosh -> ()
             | Tanh -> () | Asinh -> () | Acosh -> () | Atanh -> ()
let lemma_unary (m:interpretation) (o:operation) (x:expr)
  : Lemma (requires get_sort x == A.real_s)
          (ensures get_sort (unary o x) == A.real_s /\
                   value m (unary o x) == meaning m o (value m x)) =
  lemma_operation o;
  assert_norm (get_sort (unary o x) == A.real_s /\ A.numeral (unary o x) == None)
let lemma_old_operation (o:X.operation{o == X.Exp \/ o == X.Log \/ o == X.Sin \/ o == X.Cos \/ o == X.Tan})
  : Lemma (operation_of (X.declaration o) == None /\
           X.operation_of (X.declaration o) == Some o) =
  match o with X.Exp -> () | X.Log -> () | X.Sin -> () | X.Cos -> () | X.Tan -> ()
let lemma_old_unary (m:interpretation)
  (o:X.operation{o == X.Exp \/ o == X.Log \/ o == X.Sin \/ o == X.Cos \/ o == X.Tan}) (x:expr)
  : Lemma (requires get_sort x == A.real_s)
          (ensures value m (X.unary o x) == X.meaning m.base o (value m x)) =
  lemma_old_operation o;
  assert_norm (get_sort (X.unary o x) == A.real_s /\ A.numeral (X.unary o x) == None)
let lemma_negate (m:interpretation) (x:expr)
  : Lemma (requires get_sort x == A.real_s)
          (ensures value m (negate x) == 0.0R -. value m x) =
  assert_norm (get_sort (negate x) == A.real_s /\ A.numeral (negate x) == None /\
               operation_of negation_decl == None /\ X.operation_of negation_decl == None)
let lemma_binary (m:interpretation) (o:X.arithmetic) (x y:expr)
  : Lemma (requires get_sort x == A.real_s /\ get_sort y == A.real_s)
          (ensures get_sort (X.binary o x y) == A.real_s /\
                   value m (X.binary o x y) == X.arithmetic_meaning o (value m x) (value m y)) =
  assert_norm (get_sort (X.binary o x y) == A.real_s /\ A.numeral (X.binary o x y) == None);
  match o with X.Add -> () | X.Subtract -> () | X.Multiply -> ()
let lemma_division (m:interpretation) (x y:expr)
  : Lemma (requires get_sort x == A.real_s /\ get_sort y == A.real_s)
          (ensures get_sort (X.division x y) == A.real_s /\
                   value m (X.division x y) == m.base.X.quotient.apply (value m x) (value m y)) =
  assert_norm (get_sort (X.division x y) == A.real_s /\ A.numeral (X.division x y) == None)

#push-options "--fuel 0 --ifuel 0 --using_facts_from 'Prims FStar.Real'"
let lemma_fraction_product (a b:real) (d:real{d >. 0.0R})
  : Lemma (a /. d *. b == a *. b /. d) = ()
let lemma_negative_ratio (n:int) (d:pos)
  : Lemma (of_int (-n) /. of_int d == 0.0R -. of_int n /. of_int d) = ()
let lemma_unit_square (x:real{0.0R -. 1.0R <=. x /\ x <=. 1.0R})
  : Lemma (1.0R -. x *. x >=. 0.0R) = ()
let lemma_complement (p:real) (k:nat{k <= 6})
  : Lemma (of_int (6 - k) *. p /. 12.0R == p /. 2.0R -. of_int k *. p /. 12.0R) =
  assert (of_int (6 - k) == 6.0R -. of_int k)
let lemma_ratio_domains (n:int) (d:pos)
  : Lemma (
      (-d <= n /\ n <= d ==> 0.0R -. 1.0R <=. of_int n /. of_int d /\
                             of_int n /. of_int d <=. 1.0R) /\
      (-d < n /\ n < d ==> 0.0R -. 1.0R <. of_int n /. of_int d /\
                           of_int n /. of_int d <. 1.0R) /\
      (n >= d ==> of_int n /. of_int d >=. 1.0R) /\
      (n > 0 ==> of_int n /. of_int d >. 0.0R)) =
  assert (of_int d >. 0.0R)
#pop-options

let lemma_pi (m:interpretation)
  : Lemma (get_sort X.pi_term == A.real_s /\ value m X.pi_term == m.base.X.basis.T.pi) =
  assert_norm (get_sort X.pi_term == A.real_s /\ A.numeral X.pi_term == None);
  assert (value m X.pi_term == m.base.X.basis.T.pi)
#push-options "--fuel 0 --ifuel 0"
let lemma_pi_multiple (m:interpretation) (n:int) (d:pos)
  : Lemma (get_sort (pi_multiple n d) == A.real_s /\
           value m (pi_multiple n d) == of_int n *. m.base.X.basis.T.pi /. of_int d) =
  lemma_pi m;
  lemma_fraction m n d;
  lemma_binary m X.Multiply (fraction n d) X.pi_term;
  lemma_fraction_product (of_int n) m.base.X.basis.T.pi (of_int d)
#pop-options
let lemma_root (m:interpretation) (x:expr)
  : Lemma (requires get_sort x == A.real_s)
          (ensures get_sort (root x) == A.real_s /\
                   value m (root x) == P.power m.power_classifier (value m x) (1.0R /. 2.0R)) =
  lemma_fraction m 1 2;
  assert_norm (get_sort (root x) == A.real_s /\ A.numeral (root x) == None)
#pop-options

#push-options "--fuel 0 --ifuel 0 --using_facts_from 'Prims FStar.Real Z3.Arith.Real.Power FStar.Math.Pow FStar.Math.Sqrt'"
let lemma_power_half (c:P.classifier) (x:real{x >=. 0.0R})
  : Lemma (P.power c x (1.0R /. 2.0R) == S.sqrt x) =
  if x == 0.0R then (P.zero_base c (1.0R /. 2.0R); S.sqrt_zero ())
  else (P.positive_base c x (1.0R /. 2.0R); F.pow_half x)
#pop-options

let lemma_square_root (m:interpretation) (x:expr)
  : Lemma (requires get_sort x == A.real_s /\ value m x >=. 0.0R)
          (ensures get_sort (root x) == A.real_s /\
                   value m (root x) == S.sqrt (value m x)) =
  lemma_root m x;
  lemma_power_half m.power_classifier (value m x)

#push-options "--using_facts_from 'Prims FStar.Real FStar.Pervasives FStar.Pervasives.Native Z3.Ast.Syntax Z3.Ast.Tags Z3.Arith.Linear.Syntax Z3.Arith.Transcendental.InverseDispatch Z3.Arith.Transcendental.RewriteDispatch'"
let lemma_negative_argument (m:interpretation) (e x:expr)
  : Lemma (requires negative_argument e == Some x)
          (ensures get_sort e == A.real_s /\ get_sort x == A.real_s /\
                   value m e == 0.0R -. value m x) =
  match e with
  | App f [y] -> lemma_negate m y
  | App f [c; y] ->
    lemma_number m (-1);
    lemma_binary m X.Multiply c y
  | _ ->
    (match A.numeral e with
     | Some (n, d) ->
       lemma_numeral_value m e n d;
       lemma_fraction m (-n) d;
       lemma_negative_ratio n d
     | _ -> ())

let lemma_numeral_domains (m:interpretation) (e:expr)
  : Lemma (ensures
      (unit_numeral e ==> 0.0R -. 1.0R <=. value m e /\ value m e <=. 1.0R) /\
      (strict_unit_numeral e ==> 0.0R -. 1.0R <. value m e /\ value m e <. 1.0R) /\
      (acosh_numeral e ==> value m e >=. 1.0R)) =
  match A.numeral e with
  | Some (n, d) ->
    if get_sort e = A.real_s then (
      lemma_numeral_value m e n d;
      lemma_ratio_domains n d)
  | _ -> ()
#pop-options

#push-options "--fuel 0 --ifuel 0"
let lemma_inverse_constants (m:interpretation) (o:operation) (x b:expr)
  : Lemma (requires
      (o == Asin \/ o == Acos \/ o == Atan) /\
      (x == X.number 0 \/ x == X.number 1 \/ x == X.number (-1) \/
       (o =!= Atan /\ (x == fraction 1 2 \/ x == fraction (-1) 2))) /\
      contract (unary o x) == Some b)
    (ensures value m (unary o x) == value m b) =
  lemma_number m 0; lemma_number m 1; lemma_number m (-1);
  lemma_fraction m 0 1; lemma_fraction m 1 1; lemma_fraction m (-1) 1;
  lemma_fraction m 1 2; lemma_fraction m (-1) 2;
  lemma_operation o;
  lemma_unary m o x;
  lemma_pi_multiple m 1 2; lemma_pi_multiple m (-1) 2;
  lemma_pi_multiple m 1 6; lemma_pi_multiple m (-1) 6;
  lemma_pi_multiple m 1 3; lemma_pi_multiple m 2 3;
  lemma_pi_multiple m 1 4; lemma_pi_multiple m (-1) 4;
  lemma_pi m;
  (match o with
   | Asin -> T.lemma_inverse_trig_zero m.base.X.basis m.base.X.principal m.base.X.outside_asin;
             T.lemma_inverse_trig_special m.base.X.basis m.base.X.principal m.base.X.outside_asin
   | Acos -> T.lemma_inverse_trig_zero m.base.X.basis m.base.X.principal m.base.X.outside_acos;
             T.lemma_inverse_trig_special m.base.X.basis m.base.X.principal m.base.X.outside_acos
   | Atan -> T.lemma_inverse_trig_zero m.base.X.basis m.base.X.principal m.base.X.outside_asin;
             T.lemma_inverse_trig_special m.base.X.basis m.base.X.principal m.base.X.outside_asin
   | _ -> ())
#pop-options

let lemma_parity (m:interpretation) (o:operation) (x y:expr)
  : Lemma (requires negative_argument x == Some y /\
      (o == Asin \/ o == Atan \/ o == Sinh \/ o == Cosh \/ o == Tanh))
    (ensures value m (unary o x) ==
      value m (if o = Cosh then unary Cosh y else negate (unary o y))) =
  lemma_negative_argument m x y;
  lemma_unary m o x;
  lemma_unary m o y;
  lemma_negate m (unary o y);
  match o with
  | Asin -> T.lemma_asin_odd m.base.X.basis m.base.X.principal m.base.X.outside_asin (value m y)
  | Atan -> T.lemma_atan_odd m.base.X.basis m.base.X.principal (value m y)
  | _ -> T.lemma_hyperbolic_parity m.base.X.basis m.base.X.quotient (value m y)

let lemma_contract (m:interpretation) (a b:expr) =
  match a with
  | App f [x] ->
    (match operation_of f with
     | Some o ->
       assert (f == declaration o);
       lemma_unary m o x;
       lemma_number m 0; lemma_number m 1;
       (match o with
        | Asin | Acos | Atan ->
          if x = X.number 0 || x = X.number 1 || x = X.number (-1) ||
             (o <> Atan && (x = fraction 1 2 || x = fraction (-1) 2))
          then lemma_inverse_constants m o x b
          else (match negative_argument x with Some y -> lemma_parity m o x y | _ -> ())
        | Sinh | Cosh | Tanh ->
          if x = X.number 0
          then T.lemma_hyperbolic_zero m.base.X.basis m.base.X.quotient m.base.X.outside_acosh
          else (match negative_argument x with Some y -> lemma_parity m o x y | _ -> ())
        | Asinh | Acosh | Atanh ->
          T.lemma_hyperbolic_zero m.base.X.basis m.base.X.quotient m.base.X.outside_acosh;
          T.lemma_hyperbolic_zero m.base.X.basis m.base.X.quotient m.base.X.outside_atanh)
     | _ -> ())
  | _ -> ()

#push-options "--fuel 0 --ifuel 0"
let lemma_sin_acos_candidate (m:interpretation) (y:expr)
  : Lemma (requires get_sort y == A.real_s /\ T.unit_interval (value m y))
          (ensures value m (X.unary X.Sin (unary Acos y)) ==
            value m (root (X.binary X.Subtract (X.number 1) (X.binary X.Multiply y y)))) =
  lemma_unary m Acos y;
  lemma_old_unary m X.Sin (unary Acos y);
  lemma_number m 1;
  lemma_binary m X.Multiply y y;
  lemma_binary m X.Subtract (X.number 1) (X.binary X.Multiply y y);
  lemma_unit_square (value m y);
  lemma_square_root m (X.binary X.Subtract (X.number 1) (X.binary X.Multiply y y));
  T.lemma_sin_acos m.base.X.basis m.base.X.principal m.base.X.outside_acos (value m y)
#pop-options

#push-options "--fuel 0 --ifuel 0"
let lemma_composition (m:interpretation) (a b:expr) =
  match a with
  | App f [App g [y]] ->
    lemma_numeral_domains m y;
    if f = X.declaration X.Sin && g = declaration Asin then (
      lemma_unary m Asin y;
      lemma_old_unary m X.Sin (unary Asin y);
      T.lemma_inverse_trig_compositions m.base.X.basis m.base.X.principal m.base.X.outside_asin (value m y))
    else if f = X.declaration X.Cos && g = declaration Acos then (
      lemma_unary m Acos y;
      lemma_old_unary m X.Cos (unary Acos y);
      T.lemma_inverse_trig_compositions m.base.X.basis m.base.X.principal m.base.X.outside_acos (value m y))
    else if f = X.declaration X.Sin && g = declaration Acos then
      lemma_sin_acos_candidate m y
    else if f = X.declaration X.Tan then (
      lemma_unary m Atan y;
      lemma_old_unary m X.Tan (unary Atan y);
      T.lemma_tan_atan m.base.X.basis m.base.X.principal m.base.X.quotient (value m y))
    else if f = declaration Sinh then (
      lemma_unary m Asinh y; lemma_unary m Sinh (unary Asinh y);
      T.lemma_sinh_asinh m.base.X.basis (value m y))
    else if f = declaration Cosh then (
      lemma_unary m Acosh y; lemma_unary m Cosh (unary Acosh y);
      T.lemma_cosh_acosh m.base.X.basis m.base.X.outside_acosh (value m y))
    else (
      lemma_unary m Atanh y; lemma_unary m Tanh (unary Atanh y);
      T.lemma_tanh_atanh m.base.X.basis m.base.X.quotient m.base.X.outside_atanh (value m y))
  | _ -> ()
#pop-options

#push-options "--fuel 0 --ifuel 0 --using_facts_from 'Prims FStar.Real Z3.Complex'"
let lemma_quotient_self (q:C.quotient) (x:real{x =!= 0.0R})
  : Lemma (q.apply x x == 1.0R) =
  assert (q.apply x x == x /. x)
#pop-options

#push-options "--fuel 0 --ifuel 0"
let lemma_positive_root_ratio (m:interpretation) (x:expr) (n:int{n > 0}) (d:pos)
  : Lemma (requires get_sort x == A.real_s /\ A.numeral x == Some (n, d))
          (ensures value m (X.division (root x) (root x)) == 1.0R) =
  lemma_numeral_value m x n d;
  lemma_ratio_domains n d;
  lemma_root m x;
  P.positive_base m.power_classifier (value m x) (1.0R /. 2.0R);
  lemma_division m (root x) (root x);
  lemma_quotient_self m.base.X.quotient (value m (root x))
let lemma_root_quotient (m:interpretation) (a b:expr) =
  match a with
  | App f [App g [x; h]; y] ->
    (match A.numeral x with
     | Some (n, d) ->
       lemma_positive_root_ratio m x n d;
       lemma_number m 1
     | _ -> ())
  | _ -> ()
#pop-options

#push-options "--fuel 0 --ifuel 0"
let lemma_sine_table (m:interpretation) (k:nat{k <= 6})
  : Lemma (get_sort (sine_table k) == A.real_s /\
           value m (sine_table k) == T.sin m.base.X.basis (of_int k *. m.base.X.basis.T.pi /. 12.0R)) =
  lemma_number m 0; lemma_number m 1; lemma_number m 2;
  lemma_number m 3; lemma_number m 4; lemma_number m 6;
  lemma_fraction m 1 2;
  if k = 0 then T.lemma_trig_zero m.base.X.basis m.base.X.quotient
  else if k = 6 then T.lemma_trig_half_pi m.base.X.basis
  else (
    lemma_square_root m (X.number 2); lemma_square_root m (X.number 3);
    lemma_square_root m (X.number 6); lemma_square_root m X.half;
    lemma_binary m X.Subtract (root (X.number 6)) (root (X.number 2));
    lemma_binary m X.Add (root (X.number 6)) (root (X.number 2));
    lemma_division m (root (X.number 3)) (X.number 2);
    lemma_division m (X.binary X.Subtract (root (X.number 6)) (root (X.number 2))) (X.number 4);
    lemma_division m (X.binary X.Add (root (X.number 6)) (root (X.number 2))) (X.number 4);
    T.lemma_exact_sixths m.base.X.basis;
    T.lemma_exact_quarters m.base.X.basis;
    T.lemma_exact_twelfths m.base.X.basis)
#pop-options

#push-options "--fuel 0 --ifuel 0"
let lemma_angle_index (m:interpretation) (x:expr) (k:nat{k <= 6})
  : Lemma (requires angle_index x == Some k)
          (ensures get_sort x == A.real_s /\
            value m x == of_int k *. m.base.X.basis.T.pi /. 12.0R) =
  lemma_pi_multiple m 0 1; lemma_pi_multiple m 1 12; lemma_pi_multiple m 1 6;
  lemma_pi_multiple m 1 4; lemma_pi_multiple m 1 3; lemma_pi_multiple m 5 12;
  lemma_pi_multiple m 1 2
let lemma_cos_complement (b:T.analytic_basis) (x:real)
  : Lemma (T.cos b x == T.sin b (b.T.pi /. 2.0R -. x)) =
  T.lemma_trig_phase b (0.0R -. x);
  T.lemma_trig_negative b x
let lemma_angle_contract (m:interpretation) (a b:expr) =
  match a with
  | App f [x] ->
    (match angle_index x with
     | Some k ->
       lemma_angle_index m x k;
       lemma_sine_table m k;
       lemma_sine_table m (6 - k);
       lemma_complement m.base.X.basis.T.pi k;
       lemma_cos_complement m.base.X.basis (value m x);
       if f = X.declaration X.Sin then lemma_old_unary m X.Sin x
       else if f = X.declaration X.Cos then lemma_old_unary m X.Cos x
       else (
         lemma_old_unary m X.Tan x;
         lemma_division m (sine_table k) (sine_table (6 - k));
         T.lemma_tan_expansion m.base.X.basis m.base.X.quotient (value m x))
     | _ -> ())
  | _ -> ()
#pop-options

#push-options "--fuel 0 --ifuel 0 --using_facts_from 'Prims FStar.Real FStar.Pervasives FStar.Pervasives.Native Z3.Ast.Syntax Z3.Arith.Linear.Syntax Z3.Arith.Transcendental.InverseDispatch Z3.Arith.Transcendental.RewriteDispatch'"
let lemma_atan_argument (e x:expr)
  : Lemma (requires atan_argument e == Some x)
          (ensures get_sort x == A.real_s /\ e == unary Atan x) =
  match e with App _ [_] -> () | _ -> ()

let lemma_guarded_angle_shape (angle x offset:expr) (k:int)
  : Lemma (requires guarded_angle angle == Some (x, offset, k))
          (ensures get_sort x == A.real_s /\ pi_coefficient offset == Some k /\
                   (angle == X.binary X.Add (unary Atan x) offset \/
                    angle == X.binary X.Add offset (unary Atan x))) =
  match angle with
  | App _ [left; right] ->
    (match atan_argument left, pi_coefficient right with
     | Some _, Some _ -> lemma_atan_argument left x
     | _, _ -> lemma_atan_argument right x)
  | _ -> ()

let lemma_pi_coefficient (m:interpretation) (e:expr) (k:int)
  : Lemma (requires pi_coefficient e == Some k)
          (ensures get_sort e == A.real_s /\
                   value m e == of_int k *. m.base.X.basis.T.pi) =
  lemma_pi m;
  if e = X.pi_term then ()
  else match e with
  | App _ [n; p] ->
    lemma_numeral_value m n k 1;
    lemma_binary m X.Multiply n p
  | _ -> ()

let lemma_guarded_angle (m:interpretation) (angle x offset:expr) (k:int)
  : Lemma (requires guarded_angle angle == Some (x, offset, k))
          (ensures get_sort x == A.real_s /\ get_sort angle == A.real_s /\
                   get_sort offset == A.real_s /\
                   value m offset == of_int k *. m.base.X.basis.T.pi /\
                   value m angle == T.atan m.base.X.basis m.base.X.principal (value m x) +.
                                    of_int k *. m.base.X.basis.T.pi) =
  lemma_guarded_angle_shape angle x offset k;
  lemma_pi_coefficient m offset k;
  lemma_unary m Atan x;
  if angle = X.binary X.Add (unary Atan x) offset
  then lemma_binary m X.Add (unary Atan x) offset
  else lemma_binary m X.Add offset (unary Atan x)
#pop-options

let lemma_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x) >. 0.0R) =
  let a = T.atan b p x in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_atan_period (b:T.analytic_basis) (p:T.principal_basis b)
  (q:C.quotient) (x:real) (k:int)
  : Lemma (T.tan b q (T.atan b p x +. of_int k *. b.T.pi) == T.tan b q (T.atan b p x)) =
  lemma_atan_cos_positive b p x;
  T.lemma_tan_integer_pi_period b q (T.atan b p x) k

let lemma_half_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 2.0R) >. 0.0R) =
  let a = T.atan b p x /. 2.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_quarter_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 4.0R) >. 0.0R) =
  let a = T.atan b p x /. 4.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_eighth_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 8.0R) >. 0.0R) =
  let a = T.atan b p x /. 8.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_sixteenth_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 16.0R) >. 0.0R) =
  let a = T.atan b p x /. 16.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_thirtysecond_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 32.0R) >. 0.0R) =
  let a = T.atan b p x /. 32.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_sixtyfourth_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 64.0R) >. 0.0R) =
  let a = T.atan b p x /. 64.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_hundredtwentyeighth_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 128.0R) >. 0.0R) =
  let a = T.atan b p x /. 128.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_twohundredfiftysixth_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 256.0R) >. 0.0R) =
  let a = T.atan b p x /. 256.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_fivehundredtwelfth_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 512.0R) >. 0.0R) =
  let a = T.atan b p x /. 512.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_thousandtwentyfourth_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 1024.0R) >. 0.0R) =
  let a = T.atan b p x /. 1024.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_twothousandfortyeighth_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 2048.0R) >. 0.0R) =
  let a = T.atan b p x /. 2048.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_fourthousandninetysixth_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 4096.0R) >. 0.0R) =
  let a = T.atan b p x /. 4096.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_eightthousandonehundredninetysecond_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 8192.0R) >. 0.0R) =
  let a = T.atan b p x /. 8192.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_sixteenthousandthreehundredeightyfourth_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 16384.0R) >. 0.0R) =
  let a = T.atan b p x /. 16384.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_thirtytwothousandsevenhundredsixtyeighth_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 32768.0R) >. 0.0R) =
  let a = T.atan b p x /. 32768.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_sixtyfivethousandfivehundredthirtysixth_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 65536.0R) >. 0.0R) =
  let a = T.atan b p x /. 65536.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_onehundredthirtyonethousandseventysecond_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 131072.0R) >. 0.0R) =
  let a = T.atan b p x /. 131072.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_twohundredsixtytwothousandonehundredfortyfourth_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 262144.0R) >. 0.0R) =
  let a = T.atan b p x /. 262144.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_fivehundredtwentyfourthousandtwohundredeightyeighth_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 524288.0R) >. 0.0R) =
  let a = T.atan b p x /. 524288.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_onemillionfortyeightthousandfivehundredseventysixth_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 1048576.0R) >. 0.0R) =
  let a = T.atan b p x /. 1048576.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_twomillionninetyseventhousandonehundredfiftysecond_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 2097152.0R) >. 0.0R) =
  let a = T.atan b p x /. 2097152.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_fifth_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (T.atan b p x /. 5.0R) >. 0.0R) =
  let a = T.atan b p x /. 5.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_twothirds_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (2.0R *. T.atan b p x /. 3.0R) >. 0.0R) =
  let a = 2.0R *. T.atan b p x /. 3.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_threequarters_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (3.0R *. T.atan b p x /. 4.0R) >. 0.0R) =
  let a = 3.0R *. T.atan b p x /. 4.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_fourfifths_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (4.0R *. T.atan b p x /. 5.0R) >. 0.0R) =
  let a = 4.0R *. T.atan b p x /. 5.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_fivesixths_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (5.0R *. T.atan b p x /. 6.0R) >. 0.0R) =
  let a = 5.0R *. T.atan b p x /. 6.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_sixsevenths_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (6.0R *. T.atan b p x /. 7.0R) >. 0.0R) =
  let a = 6.0R *. T.atan b p x /. 7.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_seveneighths_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (7.0R *. T.atan b p x /. 8.0R) >. 0.0R) =
  let a = 7.0R *. T.atan b p x /. 8.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_eightninths_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (8.0R *. T.atan b p x /. 9.0R) >. 0.0R) =
  let a = 8.0R *. T.atan b p x /. 9.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_ninetenths_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (9.0R *. T.atan b p x /. 10.0R) >. 0.0R) =
  let a = 9.0R *. T.atan b p x /. 10.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_tenelevenths_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (10.0R *. T.atan b p x /. 11.0R) >. 0.0R) =
  let a = 10.0R *. T.atan b p x /. 11.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_eleventwelfths_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (11.0R *. T.atan b p x /. 12.0R) >. 0.0R) =
  let a = 11.0R *. T.atan b p x /. 12.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_twelvethirteenths_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (12.0R *. T.atan b p x /. 13.0R) >. 0.0R) =
  let a = 12.0R *. T.atan b p x /. 13.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_thirteenfourteenths_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (13.0R *. T.atan b p x /. 14.0R) >. 0.0R) =
  let a = 13.0R *. T.atan b p x /. 14.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

let lemma_fourteenfifteenths_atan_cos_positive (b:T.analytic_basis) (p:T.principal_basis b) (x:real)
  : Lemma (T.cos b (14.0R *. T.atan b p x /. 15.0R) >. 0.0R) =
  let a = 14.0R *. T.atan b p x /. 15.0R in
  T.lemma_trig_phase b a;
  b.T.law_upper_semicircle (a +. b.T.pi /. 2.0R);
  assert (T.cos b a >. 0.0R)

#push-options "--fuel 0 --ifuel 0 --using_facts_from 'Prims FStar.Real FStar.Pervasives FStar.Pervasives.Native Z3.Ast.Syntax Z3.Arith.Linear.Syntax Z3.Arith.Transcendental.InverseDispatch Z3.Arith.Transcendental.RewriteDispatch'"
let lemma_negative_angle_shape (angle base offset:expr) (k:int)
  : Lemma (requires negative_guarded_angle angle == Some (base, offset, k))
          (ensures negative_atan base /\ pi_coefficient offset == Some k /\
                   (angle == X.binary X.Add base offset \/ angle == X.binary X.Add offset base)) =
  match angle with
  | App _ [left; right] ->
    (match negative_atan left, pi_coefficient right with
     | true, Some _ -> ()
     | _, _ -> ())
  | _ -> ()

let lemma_negative_atan (m:interpretation) (e:expr)
  : Lemma (requires negative_atan e)
          (ensures get_sort e == A.real_s /\ T.cos m.base.X.basis (value m e) >. 0.0R) =
  match e with
  | App _ [n; inner] ->
    (match atan_argument inner with
     | Some x ->
       lemma_atan_argument inner x;
       lemma_numeral_value m n (-1) 1;
       lemma_unary m Atan x;
       lemma_binary m X.Multiply n inner;
       lemma_atan_cos_positive m.base.X.basis m.base.X.principal (value m x);
       T.lemma_trig_negative m.base.X.basis (value m inner)
     | _ -> ())
  | _ -> ()

let lemma_negative_guarded_angle (m:interpretation) (angle base offset:expr) (k:int)
  : Lemma (requires negative_guarded_angle angle == Some (base, offset, k))
          (ensures get_sort angle == A.real_s /\ get_sort offset == A.real_s /\
                   value m offset == of_int k *. m.base.X.basis.T.pi /\
                   value m angle == value m base +. of_int k *. m.base.X.basis.T.pi /\
                   T.cos m.base.X.basis (value m base) >. 0.0R) =
  lemma_negative_angle_shape angle base offset k;
  lemma_negative_atan m base;
  lemma_pi_coefficient m offset k;
  if angle = X.binary X.Add base offset
  then lemma_binary m X.Add base offset
  else lemma_binary m X.Add offset base

let lemma_fractional_angle_shape (angle base offset:expr) (k:int)
  : Lemma (requires fractional_guarded_angle angle == Some (base, offset, k))
          (ensures fractional_atan base /\ pi_coefficient offset == Some k /\
                   (angle == X.binary X.Add base offset \/ angle == X.binary X.Add offset base)) =
  match angle with
  | App _ [left; right] ->
    (match fractional_atan left, pi_coefficient right with
     | true, Some _ -> ()
     | _, _ -> ())
  | _ -> ()

let lemma_fractional_ratio_cos_positive (m:interpretation) (n:expr) (x:real)
  : Lemma (requires get_sort n == A.real_s /\
          (A.numeral n == Some (1, 5) \/
           A.numeral n == Some (2, 3) \/
           A.numeral n == Some (3, 4) \/
           A.numeral n == Some (4, 5) \/
           A.numeral n == Some (5, 6) \/
           A.numeral n == Some (6, 7) \/
           A.numeral n == Some (7, 8) \/
           A.numeral n == Some (8, 9) \/
           A.numeral n == Some (9, 10) \/
           A.numeral n == Some (10, 11) \/
           A.numeral n == Some (11, 12) \/
           A.numeral n == Some (12, 13) \/
           A.numeral n == Some (13, 14) \/
           A.numeral n == Some (14, 15)))
          (ensures T.cos m.base.X.basis
            (value m n *. T.atan m.base.X.basis m.base.X.principal x) >. 0.0R) =
  if A.numeral n = Some (1, 5) then (
    lemma_numeral_value m n 1 5;
    lemma_fifth_atan_cos_positive m.base.X.basis m.base.X.principal x)
  else if A.numeral n = Some (2, 3) then (
    lemma_numeral_value m n 2 3;
    lemma_twothirds_atan_cos_positive m.base.X.basis m.base.X.principal x)
  else if A.numeral n = Some (3, 4) then (
    lemma_numeral_value m n 3 4;
    lemma_threequarters_atan_cos_positive m.base.X.basis m.base.X.principal x)
  else if A.numeral n = Some (4, 5) then (
    lemma_numeral_value m n 4 5;
    lemma_fourfifths_atan_cos_positive m.base.X.basis m.base.X.principal x)
  else if A.numeral n = Some (5, 6) then (
    lemma_numeral_value m n 5 6;
    lemma_fivesixths_atan_cos_positive m.base.X.basis m.base.X.principal x)
  else if A.numeral n = Some (6, 7) then (
    lemma_numeral_value m n 6 7;
    lemma_sixsevenths_atan_cos_positive m.base.X.basis m.base.X.principal x)
  else if A.numeral n = Some (7, 8) then (
    lemma_numeral_value m n 7 8;
    lemma_seveneighths_atan_cos_positive m.base.X.basis m.base.X.principal x)
  else if A.numeral n = Some (8, 9) then (
    lemma_numeral_value m n 8 9;
    lemma_eightninths_atan_cos_positive m.base.X.basis m.base.X.principal x)
  else if A.numeral n = Some (9, 10) then (
    lemma_numeral_value m n 9 10;
    lemma_ninetenths_atan_cos_positive m.base.X.basis m.base.X.principal x)
  else if A.numeral n = Some (10, 11) then (
    lemma_numeral_value m n 10 11;
    lemma_tenelevenths_atan_cos_positive m.base.X.basis m.base.X.principal x)
  else if A.numeral n = Some (11, 12) then (
    lemma_numeral_value m n 11 12;
    lemma_eleventwelfths_atan_cos_positive m.base.X.basis m.base.X.principal x)
  else if A.numeral n = Some (12, 13) then (
    lemma_numeral_value m n 12 13;
    lemma_twelvethirteenths_atan_cos_positive m.base.X.basis m.base.X.principal x)
  else if A.numeral n = Some (13, 14) then (
    lemma_numeral_value m n 13 14;
    lemma_thirteenfourteenths_atan_cos_positive m.base.X.basis m.base.X.principal x)
  else (
    lemma_numeral_value m n 14 15;
    lemma_fourteenfifteenths_atan_cos_positive m.base.X.basis m.base.X.principal x)

let lemma_fractional_atan (m:interpretation) (e:expr)
  : Lemma (requires fractional_atan e)
          (ensures get_sort e == A.real_s /\ T.cos m.base.X.basis (value m e) >. 0.0R) =
  match e with
  | App _ [n; inner] ->
    (match atan_argument inner with
     | Some x ->
       lemma_atan_argument inner x;
       lemma_unary m Atan x;
       lemma_binary m X.Multiply n inner;
       if A.numeral n = Some (1, 2) then (
         lemma_numeral_value m n 1 2;
         lemma_half_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 4) then (
         lemma_numeral_value m n 1 4;
         lemma_quarter_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 8) then (
         lemma_numeral_value m n 1 8;
         lemma_eighth_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 16) then (
         lemma_numeral_value m n 1 16;
         lemma_sixteenth_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 32) then (
         lemma_numeral_value m n 1 32;
         lemma_thirtysecond_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 64) then (
         lemma_numeral_value m n 1 64;
         lemma_sixtyfourth_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 128) then (
         lemma_numeral_value m n 1 128;
         lemma_hundredtwentyeighth_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 256) then (
         lemma_numeral_value m n 1 256;
         lemma_twohundredfiftysixth_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 512) then (
         lemma_numeral_value m n 1 512;
         lemma_fivehundredtwelfth_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 1024) then (
         lemma_numeral_value m n 1 1024;
         lemma_thousandtwentyfourth_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 2048) then (
         lemma_numeral_value m n 1 2048;
         lemma_twothousandfortyeighth_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 4096) then (
         lemma_numeral_value m n 1 4096;
         lemma_fourthousandninetysixth_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 8192) then (
         lemma_numeral_value m n 1 8192;
         lemma_eightthousandonehundredninetysecond_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 16384) then (
         lemma_numeral_value m n 1 16384;
         lemma_sixteenthousandthreehundredeightyfourth_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 32768) then (
         lemma_numeral_value m n 1 32768;
         lemma_thirtytwothousandsevenhundredsixtyeighth_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 65536) then (
         lemma_numeral_value m n 1 65536;
         lemma_sixtyfivethousandfivehundredthirtysixth_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 131072) then (
         lemma_numeral_value m n 1 131072;
         lemma_onehundredthirtyonethousandseventysecond_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 262144) then (
         lemma_numeral_value m n 1 262144;
         lemma_twohundredsixtytwothousandonehundredfortyfourth_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 524288) then (
         lemma_numeral_value m n 1 524288;
         lemma_fivehundredtwentyfourthousandtwohundredeightyeighth_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 1048576) then (
         lemma_numeral_value m n 1 1048576;
         lemma_onemillionfortyeightthousandfivehundredseventysixth_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else if A.numeral n = Some (1, 2097152) then (
         lemma_numeral_value m n 1 2097152;
         lemma_twomillionninetyseventhousandonehundredfiftysecond_atan_cos_positive m.base.X.basis m.base.X.principal (value m x))
       else lemma_fractional_ratio_cos_positive m n (value m x)
     | _ -> ())
  | _ -> ()

let lemma_fractional_guarded_angle (m:interpretation) (angle base offset:expr) (k:int)
  : Lemma (requires fractional_guarded_angle angle == Some (base, offset, k))
          (ensures get_sort angle == A.real_s /\ get_sort offset == A.real_s /\
                   value m offset == of_int k *. m.base.X.basis.T.pi /\
                   value m angle == value m base +. of_int k *. m.base.X.basis.T.pi /\
                   T.cos m.base.X.basis (value m base) >. 0.0R) =
  lemma_fractional_angle_shape angle base offset k;
  lemma_fractional_atan m base;
  lemma_pi_coefficient m offset k;
  if angle = X.binary X.Add base offset
  then lemma_binary m X.Add base offset
  else lemma_binary m X.Add offset base
#pop-options

#push-options "--fuel 0 --ifuel 0"
let lemma_guarded_period (m:interpretation) (a b:expr) =
  match a with
  | App _ [angle] ->
    (match guarded_angle angle with
     | Some (x, offset, k) ->
       lemma_guarded_angle m angle x offset k;
       lemma_binary m X.Subtract angle offset;
       lemma_old_unary m X.Tan angle;
       lemma_old_unary m X.Tan (X.binary X.Subtract angle offset);
       lemma_atan_period m.base.X.basis m.base.X.principal m.base.X.quotient (value m x) k
     | _ ->
       (match negative_guarded_angle angle with
        | Some (base, offset, k) ->
          lemma_negative_guarded_angle m angle base offset k;
          lemma_binary m X.Subtract angle offset;
          lemma_old_unary m X.Tan angle;
          lemma_old_unary m X.Tan (X.binary X.Subtract angle offset);
          T.lemma_tan_integer_pi_period m.base.X.basis m.base.X.quotient (value m base) k
        | _ ->
          (match fractional_guarded_angle angle with
           | Some (base, offset, k) ->
             lemma_fractional_guarded_angle m angle base offset k;
             lemma_binary m X.Subtract angle offset;
             lemma_old_unary m X.Tan angle;
             lemma_old_unary m X.Tan (X.binary X.Subtract angle offset);
             T.lemma_tan_integer_pi_period m.base.X.basis m.base.X.quotient (value m base) k
           | _ -> ())))
  | _ -> ()

let lemma_forward (m:interpretation) (a b:expr)
  : Lemma (requires forward a b) (ensures value m a == value m b) =
  if contract a = Some b then lemma_contract m a b
  else if composition a = Some b then lemma_composition m a b
  else if root_quotient a = Some b then lemma_root_quotient m a b
  else if angle_contract a = Some b then lemma_angle_contract m a b
  else lemma_guarded_period m a b
let lemma_check (m:interpretation) (a b:expr) =
  if forward a b then lemma_forward m a b else lemma_forward m b a
#pop-options
