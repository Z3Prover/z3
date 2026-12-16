module Z3.Bv.Linear

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open Z3.Bv.Syntax
open FStar.List.Tot
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module M = FStar.Math.Lemmas
module P = Z3.Arith.Linear.Semantics
module R = Z3.Proof.Clause
module N = Z3.Bv.NarySubtraction

let rec lemma_subtraction_sum (w:pos) (xs:list (FStar.UInt.uint_t w))
  : Lemma (isum (word_integers w xs) == N.sum xs) (decreases xs) =
  match xs with [] -> () | _ :: rest -> lemma_subtraction_sum w rest

let lemma_subtraction_value (w:pos) (xs:list (FStar.UInt.uint_t w){Cons? xs})
  : Lemma (calculate Sub (word_integers w xs) % pow2 w == N.evaluate xs) =
  match xs with
  | x :: rest -> lemma_subtraction_sum w rest; N.lemma_fold_value x rest

let lemma_application (number:expr -> GTot int) (f:func_decl) (args:list expr) (w:pos) (op:operation)
  : Lemma (requires model number /\ D.scoped [] (App f args) /\ classify f args == Some (w, op))
          (ensures number (App f args) == calculate op (numbers args number) % pow2 w) =
  assert_norm (model number <==>
    (BV.add_model number /\
     (forall (g:func_decl) (xs:list expr) (q:pos) (oper:operation).
       D.scoped [] (App g xs) /\ classify g xs == Some (q, oper) ==>
       number (App g xs) == calculate oper (numbers xs number) % pow2 q)));
  let law : squash (forall (g:func_decl) (xs:list expr) (q:pos) (oper:operation).
    D.scoped [] (App g xs) /\ classify g xs == Some (q, oper) ==>
    number (App g xs) == calculate oper (numbers xs number) % pow2 q) = () in
  let at_f = FStar.Classical.Sugar.forall_elim f law in
  let at_args = FStar.Classical.Sugar.forall_elim args at_f in
  let at_width = FStar.Classical.Sugar.forall_elim w at_args in
  let _ = FStar.Classical.Sugar.forall_elim op at_width in ()

let rec lemma_append (xs ys:list (int & expr)) (number:expr -> GTot int)
  : Lemma (terms_value (xs @ ys) number == terms_value xs number + terms_value ys number)
          (decreases xs) =
  match xs with [] -> () | _ :: rest -> lemma_append rest ys number

let rec lemma_scale (k:int) (ms:list (int & expr)) (number:expr -> GTot int)
  : Lemma (terms_value (L.map (fun (c, e) -> (k * c, e)) ms) number == k * terms_value ms number)
          (decreases ms) =
  match ms with [] -> () | _ :: rest -> lemma_scale k rest number

let lemma_add (p q:form) (number:expr -> GTot int)
  : Lemma (value (add p q) number == value p number + value q number) =
  lemma_append p.terms q.terms number

let lemma_scaled (k:int) (p:form) (number:expr -> GTot int)
  : Lemma (value (scale k p) number == k * value p number) = (
  assert_norm (value (scale k p) number ==
    k * p.cst + terms_value (L.map (fun (c, e) -> (k * c, e)) p.terms) number);
  lemma_scale k p.terms number
); ()

let rec lemma_sum (ps:list form) (number:expr -> GTot int)
  : Lemma (value (sum ps) number == isum (values ps number))
          (decreases ps) =
  match ps with [] -> () | p :: rest -> lemma_sum rest number; lemma_add p (sum rest) number

let rec lemma_product (ps:list form) (p:form) (number:expr -> GTot int)
  : Lemma (requires product ps == Some p)
          (ensures value p number == iproduct (values ps number))
          (decreases ps) =
  match ps with
  | [] -> ()
  | q :: rest ->
    let r = Some?.v (product rest) in
    lemma_product rest r number;
    if q.terms = [] then lemma_scaled q.cst r number else lemma_scaled r.cst q number

let lemma_combine (op:operation) (ps:list form) (p:form) (number:expr -> GTot int)
  : Lemma (requires combine op ps == Some p)
          (ensures value p number == calculate op (values ps number)) =
  match op, ps with
  | Add, _ -> lemma_sum ps number
  | Mul, _ -> lemma_product ps p number
  | Neg, [q] -> lemma_scaled (-1) q number
  | Complement, [q] -> lemma_scaled (-1) q number; lemma_add (scale (-1) q) (constant (-1)) number
  | Sub, q :: rest ->
    lemma_sum rest number;
    lemma_scaled (-1) (sum rest) number;
    lemma_add q (scale (-1) (sum rest)) number
  | _, _ -> ()

let lemma_mul_residues (m:pos) (a b x y:int)
  : Lemma (requires a % m == x % m /\ b % m == y % m)
          (ensures (a * b) % m == (x * y) % m) =
  M.lemma_mod_mul_distr_l a b m;
  M.lemma_mod_mul_distr_r (a % m) b m;
  M.lemma_mod_mul_distr_l x y m;
  M.lemma_mod_mul_distr_r (x % m) y m

let rec lemma_sum_residues (m:pos) (xs ys:list int)
  : Lemma (requires residues m xs ys) (ensures isum xs % m == isum ys % m)
          (decreases xs) =
  match xs, ys with
  | x :: rest, y :: tail ->
    lemma_sum_residues m rest tail;
    BV.lemma_add_residues m x (isum rest) y (isum tail)
  | _, _ -> ()

let rec lemma_product_residues (m:pos) (xs ys:list int)
  : Lemma (requires residues m xs ys) (ensures iproduct xs % m == iproduct ys % m)
          (decreases xs) =
  match xs, ys with
  | x :: rest, y :: tail ->
    lemma_product_residues m rest tail;
    lemma_mul_residues m x (iproduct rest) y (iproduct tail)
  | _, _ -> ()

let lemma_calculate_residues (m:pos) (op:operation) (xs ys:list int)
  : Lemma (requires residues m xs ys)
          (ensures calculate op xs % m == calculate op ys % m) =
  match op, xs, ys with
  | Add, _, _ -> lemma_sum_residues m xs ys
  | Mul, _, _ -> lemma_product_residues m xs ys
  | Neg, [x], [y] -> lemma_mul_residues m (-1) x (-1) y
  | Complement, [x], [y] ->
    lemma_mul_residues m (-1) x (-1) y;
    BV.lemma_add_residues m (-x) (-1) (-y) (-1)
  | Sub, x :: rest, a :: tail ->
    lemma_sum_residues m rest tail;
    lemma_mul_residues m (-1) (isum rest) (-1) (isum tail);
    BV.lemma_add_residues m x (-isum rest) a (-isum tail)
  | _, _, _ -> ()

let lemma_projection (number:expr -> GTot int) (truth:expr -> GTot bool)
                     (w:pos) (e x:expr)
  : Lemma (requires BV.word_model number truth /\ D.scoped [] e /\ projection w e == Some x)
          (ensures D.scoped [] x /\ wide_enough w x /\ number e % pow2 w == number x % pow2 w) =
  match B.extract_parts e with
  | Some s ->
    BV.lemma_extract_parts number truth e s;
    assert (s.low == 0 /\ s.high + 1 >= w /\ x == s.operand);
    assert (s.source_width <= 4096 /\ s.high < s.source_width);
    assert (D.scoped [] x /\ wide_enough w x);
    assert_norm (pow2 0 == 1);
    BV.lemma_div_one (number s.operand);
    M.pow2_modulo_modulo_lemma_1 (number s.operand) w (s.high + 1)
  | _ ->
    let c = Some?.v (B.concat_parts e) in
    BV.lemma_concat_parts number truth e c;
    assert (c.right_width >= w /\ c.right_width <= 4096 /\ x == c.right);
    assert (get_sort c.right == B.bv_sort c.right_width);
    assert (D.scoped [] x /\ wide_enough w x);
    M.pow2_multiplication_modulo_lemma_1 (number c.left) w c.right_width;
    BV.lemma_add_residues (pow2 w) (number c.left * pow2 c.right_width) (number c.right)
                         0 (number c.right)

let rec lemma_reify (number:expr -> GTot int) (truth:expr -> GTot bool)
                    (fuel:nat) (w:pos) (e:expr) (p:form)
  : Lemma (requires model number /\ BV.word_model number truth /\ D.scoped [] e /\
                    normalize fuel w e == Some p)
          (ensures number e % pow2 w == value p number % pow2 w)
          (decreases %[fuel; 0]) =
  match B.numeral e with
  | Some _ -> ()
  | None ->
    (match projection w e with
     | Some x ->
       lemma_projection number truth w e x;
       lemma_reify number truth (fuel - 1) w x p
     | None -> (match e with
     | App f args ->
       (match classify f args with
        | Some (q, op) ->
          lemma_application number f args q op;
          let ps = Some?.v (normalize_args (fuel - 1) w args) in
          lemma_reify_args number truth (fuel - 1) w args ps;
          (match combine op ps with
           | Some result ->
             assert (p == result);
             lemma_combine op ps result number;
             M.pow2_modulo_modulo_lemma_1 (calculate op (numbers args number)) w q;
             lemma_calculate_residues (pow2 w) op (numbers args number) (values ps number); ()
           | None -> ())
        | None -> ())
     | _ -> ()))

and lemma_reify_args (number:expr -> GTot int) (truth:expr -> GTot bool)
                    (fuel:nat) (w:pos) (args:list expr) (ps:list form)
  : Lemma (requires model number /\ BV.word_model number truth /\ D.scoped_args [] args /\
                    normalize_args fuel w args == Some ps)
          (ensures residues (pow2 w) (numbers args number) (values ps number))
          (decreases %[fuel; 1; args]) =
  match args with
  | [] -> ()
  | e :: rest ->
    let p = Some?.v (normalize fuel w e) in
    let tail = Some?.v (normalize_args fuel w rest) in
    lemma_reify number truth fuel w e p;
    lemma_reify_args number truth fuel w rest tail

let rec lemma_insert (c:int) (e:expr) (ms:list (int & expr)) (number:expr -> GTot int)
  : Lemma (terms_value (P.insert c e ms) number == c * number e + terms_value ms number)
          (decreases ms) =
  match ms with [] -> () | (_, x) :: rest -> if e = x then () else lemma_insert c e rest number

let rec lemma_collect (ms acc:list (int & expr)) (number:expr -> GTot int)
  : Lemma (terms_value (P.collect ms acc) number == terms_value ms number + terms_value acc number)
          (decreases ms) =
  match ms with
  | [] -> ()
  | (c, e) :: rest -> lemma_insert c e acc number; lemma_collect rest (P.insert c e acc) number

let rec lemma_zeros (m:pos) (ms:list (int & expr)) (number:expr -> GTot int)
  : Lemma (requires zeros m ms) (ensures terms_value ms number % m == 0)
          (decreases ms) =
  match ms with
  | [] -> ()
  | (c, e) :: rest ->
    lemma_zeros m rest number;
    lemma_mul_residues m c (number e) 0 (number e);
    BV.lemma_add_residues m (c * number e) (terms_value rest number) 0 0

let lemma_zero (w:pos) (p:form) (number:expr -> GTot int)
  : Lemma (requires zero w p) (ensures value p number % pow2 w == 0) =
  lemma_collect p.terms [] number;
  lemma_zeros (pow2 w) (P.collect p.terms []) number;
  BV.lemma_add_residues (pow2 w) p.cst (terms_value p.terms number) 0 0

#push-options "--fuel 0 --ifuel 0"
private let lemma_equal_residues (m:pos) (a b x y:int)
  : Lemma (requires a % m == x % m /\ b % m == y % m /\ (x - y) % m == 0)
          (ensures a % m == b % m) =
  BV.lemma_add_residues m (x - y) y 0 y
#pop-options

let lemma_check_residues (number:expr -> GTot int) (truth:expr -> GTot bool) (w:pos) (a b:expr)
  : Lemma (requires model number /\ BV.word_model number truth /\
                    D.scoped [] a /\ D.scoped [] b /\ check_residues w a b)
          (ensures number a % pow2 w == number b % pow2 w) =
    let p = Some?.v (normalize 64 w a) in
    let q = Some?.v (normalize 64 w b) in
    lemma_reify number truth 64 w a p;
    lemma_reify number truth 64 w b q;
    lemma_scaled (-1) q number;
    lemma_add p (scale (-1) q) number;
    lemma_zero w (add p (scale (-1) q)) number;
    assert (value (add p (scale (-1) q)) number == value p number - value q number)
      by (FStar.Tactics.V2.smt_sync' 0 0);
    lemma_equal_residues (pow2 w) (number a) (number b) (value p number) (value q number)

let lemma_permuted_product (number:expr -> GTot int) (a b:expr)
  : Lemma (requires model number /\ D.scoped [] a /\ D.scoped [] b /\ permuted_product a b)
          (ensures get_sort a == get_sort b /\ number a == number b) =
  match a, b with
  | App f [x; y], App g [u; v] ->
    let w, _ = Some?.v (classify f [x; y]) in
    lemma_application number f [x; y] w Mul;
    lemma_application number g [u; v] w Mul
  | _, _ -> ()

let lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number /\ BV.word_model number truth /\ check a b)
          (ensures get_sort a == get_sort b /\ number a == number b) =
  match get_sort a with
  | SortApp (BvSymbol w) [] ->
    if check_residues w a b then (
      lemma_check_residues number truth w a b;
      M.small_mod (number a) (pow2 w);
      M.small_mod (number b) (pow2 w))
    else if permuted_product a b then lemma_permuted_product number a b
    else (
      let s = Some?.v (B.extract_parts a) in
      let t = Some?.v (B.extract_parts b) in
      lemma_check_residues number truth (s.high + 1) s.operand t.operand;
      assert (number a == (number s.operand / pow2 s.low) % pow2 (s.high - s.low + 1));
      assert (number b == (number t.operand / pow2 t.low) % pow2 (t.high - t.low + 1));
      M.pow2_modulo_division_lemma_1 (number s.operand) s.low (s.high + 1);
      M.pow2_modulo_division_lemma_1 (number t.operand) t.low (t.high + 1))
  | _ -> ()

#push-options "--fuel 3 --ifuel 1 --z3rlimit 10"
private let lemma_add_shape (f:func_decl) (args:list expr) (w:pos)
  : Lemma (requires classify f args == Some (w, Add))
          (ensures w <= 4096 /\ f.int_params == [w] /\ f.interp == Some B.op_add /\
                   f.range == B.bv_sort w /\ Cons? args /\
                   f.domain == width_sorts w args /\ sorts_match args f.domain) =
  match f.int_params, f.interp with
  | [_], Some _ -> ()
  | _, _ -> ()

private let rec lemma_argument_sorts (xs ys:list expr) (dom:list sort)
  : Lemma (requires L.map get_sort xs == L.map get_sort ys)
          (ensures sorts_match xs dom == sorts_match ys dom)
          (decreases xs) =
  match xs, ys, dom with
  | _ :: rest, _ :: rest', _ :: ds -> lemma_argument_sorts rest rest' ds
  | _, _, _ -> ()

private let lemma_hoist_leaf (number:expr -> GTot int) (truth:expr -> GTot bool) (e:expr)
  : Lemma (requires model number /\ BV.word_model number truth /\ BV.choice_model number truth /\
                    D.scoped [] e /\ D.scoped [] (hoist_leaf e))
          (ensures get_sort e == get_sort (hoist_leaf e) /\ number e == number (hoist_leaf e)) =
  if hoist_leaf e <> e then (
    let c, t, u = Some?.v (B.ite_parts e) in
    BV.lemma_ite_parts e c t u;
    match t, u with
    | App f [x; y], App g [x'; z] ->
      let w, _ = Some?.v (classify f [x; y]) in
      let choice = App (B.term_ite_decl (B.bv_sort w)) [c; y; z] in
      lemma_application number f [x; y] w Add;
      lemma_application number g [x'; z] w Add;
      BV.lemma_ite_parts choice c y z;
      lemma_application number f [x; choice] w Add;
      assert (number e == (if truth c then number t else number u));
      assert (number choice == (if truth c then number y else number z));
      if truth c then () else ()
    | _, _ -> ())

private let rec lemma_hoist (number:expr -> GTot int) (truth:expr -> GTot bool)
                           (fuel:nat) (e:expr)
  : Lemma (requires model number /\ BV.word_model number truth /\ BV.choice_model number truth /\
                    D.scoped [] e /\ D.scoped [] (hoist fuel e))
          (ensures get_sort e == get_sort (hoist fuel e) /\ number e == number (hoist fuel e))
          (decreases %[fuel; 0]) =
  if fuel > 0 then
    match e with
    | App f args ->
      (match classify f args with
       | Some (w, Add) ->
         let changed = hoist_args (fuel-1) args in
         lemma_hoist_args number truth (fuel-1) w args;
         lemma_application number f args w Add;
         lemma_add_shape f args w;
         lemma_argument_sorts args changed f.domain;
         assert (classify f changed == Some (w, Add));
         lemma_application number f changed w Add
       | _ -> lemma_hoist_leaf number truth e)
    | _ -> ()

and lemma_hoist_args (number:expr -> GTot int) (truth:expr -> GTot bool)
                     (fuel:nat) (w:pos) (args:list expr)
  : Lemma (requires model number /\ BV.word_model number truth /\ BV.choice_model number truth /\
                    D.scoped_args [] args /\ D.scoped_args [] (hoist_args fuel args))
          (ensures Cons? args == Cons? (hoist_args fuel args) /\
                   numbers args number == numbers (hoist_args fuel args) number /\
                   L.map get_sort args == L.map get_sort (hoist_args fuel args) /\
                   width_sorts w args == width_sorts w (hoist_args fuel args))
          (decreases %[fuel; 1; args]) =
  match args with
  | [] -> ()
  | e :: rest ->
    lemma_hoist number truth fuel e;
    lemma_hoist_args number truth fuel w rest

let lemma_check_choice (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number /\ BV.word_model number truth /\
                    BV.choice_model number truth /\ check_choice a b)
          (ensures get_sort a == get_sort b /\
                   (exists (w:pos). get_sort a == B.bv_sort w) /\ number a == number b) =
  lemma_hoist number truth 64 a;
  lemma_hoist number truth 64 b;
  lemma_check number truth (hoist 64 a) (hoist 64 b)
#pop-options

#push-options "--fuel 0 --ifuel 0 --z3rlimit 10"
let lemma_unit_zero (m:pos) (k inv y:int)
  : Lemma (requires (k * inv) % m == 1)
          (ensures (((k * y) % m == 0) <==> (y % m == 0))) =
  M.small_mod 1 m;
  if (k * y) % m = 0 then (
    lemma_mul_residues m inv (k * y) inv 0;
    lemma_mul_residues m (k * inv) y 1 y;
    assert (inv * (k * y) == (k * inv) * y))
  else if y % m = 0 then lemma_mul_residues m k y k 0
#pop-options

let lemma_scaled_zero (w:pos) (p q:form) (k:int) (number:expr -> GTot int)
  : Lemma (requires scaled_zero w p q k)
          (ensures ((value p number % pow2 w == 0) <==> (value q number % pow2 w == 0))) =
  let m = pow2 w in
  let inv = inverse_steps 12 m k 1 in
  let x = value p number in
  let y = value q number in
  lemma_scaled (-k) q number;
  lemma_add p (scale (-k) q) number;
  lemma_zero w (add p (scale (-k) q)) number;
  BV.lemma_add_residues m (x - k * y) (k * y) 0 (k * y);
  assert (x % m == (k * y) % m);
  lemma_unit_zero m k inv y

let lemma_equivalent_zero (w:pos) (p q:form) (number:expr -> GTot int)
  : Lemma (requires equivalent_zero w p q)
          (ensures ((value p number % pow2 w == 0) <==> (value q number % pow2 w == 0))) =
  let k = candidate (pow2 w) (P.collect p.terms []) (P.collect q.terms []) in
  if scaled_zero w p q 1 then lemma_scaled_zero w p q 1 number
  else if scaled_zero w p q (-1) then lemma_scaled_zero w p q (-1) number
  else if scaled_zero w p q k then lemma_scaled_zero w p q k number
  else lemma_scaled_zero w p q (-k) number

let lemma_equation_form (number:expr -> GTot int) (truth:expr -> GTot bool)
                       (w:pos) (a b:expr) (p:form)
  : Lemma (requires model number /\ BV.word_model number truth /\
                    D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w /\
                    equation_form w a b == Some p)
          (ensures ((number a == number b) <==> (value p number % pow2 w == 0))) =
  let x = Some?.v (normalize 64 w a) in
  let y = Some?.v (normalize 64 w b) in
  lemma_reify number truth 64 w a x;
  lemma_reify number truth 64 w b y;
  lemma_scaled (-1) y number;
  lemma_add x (scale (-1) y) number;
  lemma_mul_residues (pow2 w) (-1) (value y number) (-1) (number b);
  BV.lemma_add_residues (pow2 w) (value x number) (-value y number) (number a) (-number b);
  M.small_mod (number a) (pow2 w);
  M.small_mod (number b) (pow2 w);
  if value p number % pow2 w = 0 then
    BV.lemma_add_residues (pow2 w) (number a - number b) (number b) 0 (number b)

let lemma_check_equality (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number /\ BV.order_model number truth /\ check_equality a b)
          (ensures get_sort a == bool_sort /\ get_sort b == bool_sort /\ truth a == truth b) =
  let w, x, y = Some?.v (equation a) in
  let _, u, v = Some?.v (equation b) in
  let p = Some?.v (equation_form w x y) in
  let q = Some?.v (equation_form w u v) in
  lemma_equation_form number truth w x y p;
  lemma_equation_form number truth w u v q;
  if equivalent_zero w p q then lemma_equivalent_zero w p q number
  else lemma_equivalent_zero w q p number;
  assert (a == R.mk_eq_expr x y /\ b == R.mk_eq_expr u v)
