module Z3BvLinear

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3AstTheory
open Z3BvSyntax
open FStar.List.Tot
module B = Z3BvSyntax
module BV = Z3SortedBv
module D = Z3ExprScope
module L = FStar.List.Tot
module M = FStar.Math.Lemmas
module P = Z3LinearArithmeticTheory

type form = { cst:int; terms:list (int & expr) }
type operation =
  | Add
  | Mul
  | Neg
  | Complement
  | Sub

let constant (n:int) : form = { cst = n; terms = [] }
let atom (e:expr) : form = { cst = 0; terms = [(1, e)] }
let add (p q:form) : form = { cst = p.cst + q.cst; terms = p.terms @ q.terms }
let scale (k:int) (p:form) : form =
  { cst = k * p.cst; terms = L.map (fun (c, e) -> (k * c, e)) p.terms }

let multiply (p q:form) : option form =
  if p.terms = [] then Some (scale p.cst q)
  else if q.terms = [] then Some (scale q.cst p)
  else None

let rec sum (ps:list form) : Tot form (decreases ps) =
  match ps with [] -> constant 0 | p :: rest -> add p (sum rest)

let rec product (ps:list form) : Tot (option form) (decreases ps) =
  match ps with
  | [] -> Some (constant 1)
  | p :: rest -> (match product rest with Some q -> multiply p q | None -> None)

let rec isum (xs:list int) : Tot int (decreases xs) =
  match xs with [] -> 0 | x :: rest -> x + isum rest

let rec iproduct (xs:list int) : Tot int (decreases xs) =
  match xs with [] -> 1 | x :: rest -> x * iproduct rest

let calculate (op:operation) (xs:list int) : int =
  match op, xs with
  | Add, _ -> isum xs
  | Mul, _ -> iproduct xs
  | Neg, [x] -> -x
  | Complement, [x] -> -x - 1
  | Sub, [x; y] -> x - y
  | _, _ -> 0

let classify (f:func_decl) (args:list expr) : option (pos & operation) =
  match f.int_params, f.interp with
  | [w], Some tag ->
    if w <= 0 || w > 4096 || f.range <> B.bv_sort w ||
       f.domain <> L.map (fun _ -> B.bv_sort w) args || not (sorts_match args f.domain)
    then None
    else if Cons? args && tag = B.op_add then Some (w, Add)
    else if Cons? args && tag = B.op_mul then Some (w, Mul)
    else (match args with
         | [_] -> if tag = B.op_neg then Some (w, Neg)
                  else if tag = B.op_not then Some (w, Complement) else None
         | [_; _] -> if tag = B.op_sub then Some (w, Sub) else None
         | _ -> None)
  | _, _ -> None

let combine (op:operation) (ps:list form) : option form =
  match op, ps with
  | Add, _ -> Some (sum ps)
  | Mul, _ -> product ps
  | Neg, [p] -> Some (scale (-1) p)
  | Complement, [p] -> Some (add (scale (-1) p) (constant (-1)))
  | Sub, [p; q] -> Some (add p (scale (-1) q))
  | _, _ -> None

let wide_enough (w:pos) (e:expr) : bool =
  match get_sort e with
  | SortApp (BvSymbol q) [] -> q >= w && q <= 4096
  | _ -> false

let projection (w:pos) (e:expr) : option expr =
  match B.extract_parts e with
  | Some s -> if s.low = 0 && s.high + 1 >= w then Some s.operand else None
  | None ->
    (match B.concat_parts e with
     | Some c -> if c.right_width >= w then Some c.right else None
     | _ -> None)

let rec normalize (fuel:nat) (w:pos) (e:expr)
  : Tot (option form) (decreases %[fuel; 0]) =
  if fuel = 0 || not (wide_enough w e) then None
  else match B.numeral e with
  | Some (_, n) -> Some (constant n)
  | None ->
    (match projection w e with
     | Some x -> normalize (fuel - 1) w x
     | None -> (match e with
     | App f args ->
       (match classify f args with
        | Some (q, op) ->
          if q < w then None
          else (match normalize_args (fuel - 1) w args with
                | None -> None
                | Some ps ->
                  (match combine op ps with Some p -> Some p | None -> Some (atom e)))
        | None -> Some (atom e))
     | _ -> Some (atom e)))

and normalize_args (fuel:nat) (w:pos) (args:list expr)
  : Tot (option (list form)) (decreases %[fuel; 1; args]) =
  match args with
  | [] -> Some []
  | e :: rest ->
    (match normalize fuel w e, normalize_args fuel w rest with
     | Some p, Some ps -> Some (p :: ps)
     | _, _ -> None)

let rec zeros (modulus:pos) (ms:list (int & expr)) : Tot bool (decreases ms) =
  match ms with [] -> true | (c, _) :: rest -> c % modulus = 0 && zeros modulus rest

let zero (w:pos) (p:form) : bool =
  p.cst % pow2 w = 0 && zeros (pow2 w) (P.collect p.terms [])

let check_residues (w:pos) (a b:expr) : bool =
  match normalize 64 w a, normalize 64 w b with
  | Some p, Some q -> zero w (add p (scale (-1) q))
  | _, _ -> false

let check_slices (a b:expr) : bool =
  match B.extract_parts a, B.extract_parts b with
  | Some s, Some t ->
    s.high = t.high && s.low = t.low && check_residues (s.high + 1) s.operand t.operand
  | _, _ -> false

let check (a b:expr) : bool =
  if not (Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
          D.scoped [] a && D.scoped [] b) then false
  else match get_sort a with
       | SortApp (BvSymbol w) [] ->
         if w <= 0 || w > 4096 || get_sort b <> B.bv_sort w then false
         else check_residues w a b || check_slices a b
       | _ -> false

let rec numbers (args:list expr) (number:expr -> GTot int)
  : GTot (list int) (decreases args) =
  match args with [] -> [] | e :: rest -> number e :: numbers rest number

(* Primitive modular operator semantics, not an assumption about check or
   any rewrite schema. Unsupported subterms retain their expression identities. *)
let model (number:expr -> GTot int) : prop =
  BV.add_model number /\
  (forall (f:func_decl) (args:list expr) (w:pos) (op:operation).
    D.scoped [] (App f args) /\ classify f args == Some (w, op) ==>
    number (App f args) == calculate op (numbers args number) % pow2 w)

let rec terms_value (ms:list (int & expr)) (number:expr -> GTot int)
  : GTot int (decreases ms) =
  match ms with [] -> 0 | (c, e) :: rest -> c * number e + terms_value rest number

let value (p:form) (number:expr -> GTot int) : GTot int = p.cst + terms_value p.terms number

let rec values (ps:list form) (number:expr -> GTot int)
  : GTot (list int) (decreases ps) =
  match ps with [] -> [] | p :: rest -> value p number :: values rest number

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
  : Lemma (value (scale k p) number == k * value p number) =
  lemma_scale k p.terms number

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
  | Sub, [q; r] -> lemma_scaled (-1) r number; lemma_add q (scale (-1) r) number
  | _, _ -> ()

let lemma_mul_residues (m:pos) (a b x y:int)
  : Lemma (requires a % m == x % m /\ b % m == y % m)
          (ensures (a * b) % m == (x * y) % m) =
  M.lemma_mod_mul_distr_l a b m;
  M.lemma_mod_mul_distr_r (a % m) b m;
  M.lemma_mod_mul_distr_l x y m;
  M.lemma_mod_mul_distr_r (x % m) y m

let rec residues (m:pos) (xs ys:list int) : Tot bool (decreases xs) =
  match xs, ys with
  | [], [] -> true
  | x :: rest, y :: tail -> x % m = y % m && residues m rest tail
  | _, _ -> false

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
  | Sub, [x; y], [a; b] ->
    lemma_mul_residues m (-1) y (-1) b;
    BV.lemma_add_residues m x (-y) a (-b)
  | _, _, _ -> ()

let lemma_projection (number:expr -> GTot int) (truth:expr -> GTot bool)
                     (w:pos) (e x:expr)
  : Lemma (requires BV.word_model number truth /\ D.scoped [] e /\ projection w e == Some x)
          (ensures D.scoped [] x /\ wide_enough w x /\ number e % pow2 w == number x % pow2 w) =
  match B.extract_parts e with
  | Some s ->
    assert (number e == (number s.operand / pow2 s.low) % pow2 (s.high - s.low + 1));
    assert_norm (pow2 0 == 1);
    BV.lemma_div_one (number s.operand);
    M.pow2_modulo_modulo_lemma_1 (number s.operand) w (s.high + 1)
  | _ ->
    let c = Some?.v (B.concat_parts e) in
    assert (number e == number c.left * pow2 c.right_width + number c.right);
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
          let ps = Some?.v (normalize_args (fuel - 1) w args) in
          lemma_reify_args number truth (fuel - 1) w args ps;
          (match combine op ps with
           | Some result ->
             lemma_combine op ps result number;
             M.pow2_modulo_modulo_lemma_1 (calculate op (numbers args number)) w q;
             lemma_calculate_residues (pow2 w) op (numbers args number) (values ps number)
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
    BV.lemma_add_residues (pow2 w) (value p number - value q number) (value q number)
                         0 (value q number)

let lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number /\ BV.word_model number truth /\ check a b)
          (ensures get_sort a == get_sort b /\ number a == number b) =
  match get_sort a with
  | SortApp (BvSymbol w) [] ->
    if check_residues w a b then (
      lemma_check_residues number truth w a b;
      M.small_mod (number a) (pow2 w);
      M.small_mod (number b) (pow2 w))
    else (
      let s = Some?.v (B.extract_parts a) in
      let t = Some?.v (B.extract_parts b) in
      lemma_check_residues number truth (s.high + 1) s.operand t.operand;
      assert (number a == (number s.operand / pow2 s.low) % pow2 (s.high - s.low + 1));
      assert (number b == (number t.operand / pow2 t.low) % pow2 (t.high - t.low + 1));
      M.pow2_modulo_division_lemma_1 (number s.operand) s.low (s.high + 1);
      M.pow2_modulo_division_lemma_1 (number t.operand) t.low (t.high + 1))
  | _ -> ()
