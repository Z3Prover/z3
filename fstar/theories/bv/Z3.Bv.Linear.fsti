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
  | Sub, x :: rest -> x - isum rest
  | _, _ -> 0

let word_integers (w:pos) (xs:list (FStar.UInt.uint_t w)) : list int =
  L.map #(FStar.UInt.uint_t w) #int (fun x -> x) xs

val lemma_subtraction_value (w:pos) (xs:list (FStar.UInt.uint_t w){Cons? xs})
  : Lemma (calculate Sub (word_integers w xs) % pow2 w == N.evaluate xs)

let width_sorts (w:int) (args:list expr) : list sort =
  L.map (fun _ -> B.bv_sort w) args

let classify (f:func_decl) (args:list expr) : option (pos & operation) =
  match f.int_params, f.interp with
  | [w], Some tag ->
    if w <= 0 || w > 4096 || f.range <> B.bv_sort w ||
       f.domain <> width_sorts w args || not (sorts_match args f.domain)
    then None
    else if Cons? args && tag = B.op_add then Some (w, Add)
    else if Cons? args && tag = B.op_mul then Some (w, Mul)
    else if Cons? args && tag = B.op_sub then Some (w, Sub)
    else (match args with
         | [_] -> if tag = B.op_neg then Some (w, Neg)
                  else if tag = B.op_not then Some (w, Complement) else None
         | _ -> None)
  | _, _ -> None

let combine (op:operation) (ps:list form) : option form =
  match op, ps with
  | Add, _ -> Some (sum ps)
  | Mul, _ -> product ps
  | Neg, [p] -> Some (scale (-1) p)
  | Complement, [p] -> Some (add (scale (-1) p) (constant (-1)))
  | Sub, p :: rest -> Some (add p (scale (-1) (sum rest)))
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

let permuted_product (a b:expr) : bool =
  match a, b with
  | App f [x; y], App g [u; v] ->
    (match classify f [x; y], classify g [u; v] with
     | Some (w, Mul), Some (q, Mul) -> w = q && x = v && y = u
     | _, _ -> false)
  | _, _ -> false

let check (a b:expr) : bool =
  if not (Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
          D.scoped [] a && D.scoped [] b) then false
  else match get_sort a with
       | SortApp (BvSymbol w) [] ->
         if w <= 0 || w > 4096 || get_sort b <> B.bv_sort w then false
         else check_residues w a b || check_slices a b || permuted_product a b
       | _ -> false

let hoist_leaf (e:expr) : expr =
  match B.ite_parts e with
  | Some (c, t, u) ->
    (match t, u with
     | App f [x; y], App g [x'; z] ->
       (match classify f [x; y], classify g [x'; z] with
        | Some (w, Add), Some (q, Add) ->
          if w = q && x = x' && get_sort y = B.bv_sort w && get_sort z = B.bv_sort w then
            App f [x; App (B.term_ite_decl (B.bv_sort w)) [c; y; z]]
          else e
        | _, _ -> e)
     | _, _ -> e)
  | None -> e

let rec hoist (fuel:nat) (e:expr) : Tot expr (decreases %[fuel; 0]) =
  if fuel = 0 then e else
  match e with
  | App f args ->
    (match classify f args with
     | Some (_, Add) -> App f (hoist_args (fuel-1) args)
     | _ -> hoist_leaf e)
  | _ -> e

and hoist_args (fuel:nat) (args:list expr) : Tot (list expr) (decreases %[fuel; 1; args]) =
  match args with
  | [] -> []
  | e :: rest -> hoist fuel e :: hoist_args fuel rest

let check_choice (a b:expr) : bool =
  if not (Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
          D.scoped [] a && D.scoped [] b) then false
  else
    let x = hoist 64 a in let y = hoist 64 b in
    (x <> a || y <> b) && D.scoped [] x && D.scoped [] y &&
    get_sort a = get_sort x && get_sort b = get_sort y && check x y

let equation (e:expr) : option (pos & expr & expr) =
  match e with
  | App f [a; b] ->
    (match get_sort a with
     | SortApp (BvSymbol w) [] ->
       if w > 0 && w <= 4096 && get_sort b = B.bv_sort w &&
          f = R.eq_decl (B.bv_sort w) then Some (w, a, b) else None
     | _ -> None)
  | _ -> None

let equation_form (w:pos) (a b:expr) : option form =
  match normalize 64 w a, normalize 64 w b with
  | Some p, Some q -> Some (add p (scale (-1) q))
  | _, _ -> None

(* Twelve Newton rounds cover 4096 bits; acceptance still checks the inverse equation. *)
let rec inverse_steps (fuel:nat) (m:pos) (k x:int) : Tot int (decreases fuel) =
  if fuel = 0 then x % m
  else inverse_steps (fuel - 1) m k ((x * (2 - k * x)) % m)

let scaled_zero (w:pos) (p q:form) (k:int) : bool =
  let m = pow2 w in
  zero w (add p (scale (-k) q)) &&
  (k * inverse_steps 12 m k 1) % m = 1

let rec coefficient (e:expr) (ms:list (int & expr)) : Tot int (decreases ms) =
  match ms with [] -> 0 | (c, x) :: rest -> if e = x then c else coefficient e rest

let rec candidate (m:pos) (xs ys:list (int & expr)) : Tot int (decreases ys) =
  match ys with
  | [] -> 0
  | (c, e) :: rest ->
    if c % m = 1 then coefficient e xs
    else if c % m = m - 1 then -coefficient e xs
    else candidate m xs rest

let equivalent_zero (w:pos) (p q:form) : bool =
  let k = candidate (pow2 w) (P.collect p.terms []) (P.collect q.terms []) in
  scaled_zero w p q 1 || scaled_zero w p q (-1) ||
  scaled_zero w p q k || scaled_zero w p q (-k)

let check_equality (a b:expr) : bool =
  if not (Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
          D.scoped [] a && D.scoped [] b) then false
  else match equation a, equation b with
  | Some (w, x, y), Some (q, u, v) ->
    if w <> q then false
    else (match equation_form w x y, equation_form w u v with
          | Some p, Some r -> equivalent_zero w p r || equivalent_zero w r p
          | _, _ -> false)
  | _, _ -> false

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

val lemma_application (number:expr -> GTot int) (f:func_decl) (args:list expr) (w:pos) (op:operation)
  : Lemma (requires model number /\ D.scoped [] (App f args) /\ classify f args == Some (w, op))
          (ensures number (App f args) == calculate op (numbers args number) % pow2 w)

let rec terms_value (ms:list (int & expr)) (number:expr -> GTot int)
  : GTot int (decreases ms) =
  match ms with [] -> 0 | (c, e) :: rest -> c * number e + terms_value rest number

let value (p:form) (number:expr -> GTot int) : GTot int = p.cst + terms_value p.terms number

let rec values (ps:list form) (number:expr -> GTot int)
  : GTot (list int) (decreases ps) =
  match ps with [] -> [] | p :: rest -> value p number :: values rest number

val lemma_append (xs ys:list (int & expr)) (number:expr -> GTot int)
  : Lemma (terms_value (xs @ ys) number == terms_value xs number + terms_value ys number)


val lemma_scale (k:int) (ms:list (int & expr)) (number:expr -> GTot int)
  : Lemma (terms_value (L.map (fun (c, e) -> (k * c, e)) ms) number == k * terms_value ms number)


val lemma_add (p q:form) (number:expr -> GTot int)
  : Lemma (value (add p q) number == value p number + value q number)

val lemma_scaled (k:int) (p:form) (number:expr -> GTot int)
  : Lemma (value (scale k p) number == k * value p number)

val lemma_sum (ps:list form) (number:expr -> GTot int)
  : Lemma (value (sum ps) number == isum (values ps number))


val lemma_product (ps:list form) (p:form) (number:expr -> GTot int)
  : Lemma (requires product ps == Some p)
          (ensures value p number == iproduct (values ps number))


val lemma_combine (op:operation) (ps:list form) (p:form) (number:expr -> GTot int)
  : Lemma (requires combine op ps == Some p)
          (ensures value p number == calculate op (values ps number))

val lemma_mul_residues (m:pos) (a b x y:int)
  : Lemma (requires a % m == x % m /\ b % m == y % m)
          (ensures (a * b) % m == (x * y) % m)

let rec residues (m:pos) (xs ys:list int) : Tot bool (decreases xs) =
  match xs, ys with
  | [], [] -> true
  | x :: rest, y :: tail -> x % m = y % m && residues m rest tail
  | _, _ -> false

val lemma_sum_residues (m:pos) (xs ys:list int)
  : Lemma (requires residues m xs ys) (ensures isum xs % m == isum ys % m)


val lemma_product_residues (m:pos) (xs ys:list int)
  : Lemma (requires residues m xs ys) (ensures iproduct xs % m == iproduct ys % m)


val lemma_calculate_residues (m:pos) (op:operation) (xs ys:list int)
  : Lemma (requires residues m xs ys)
          (ensures calculate op xs % m == calculate op ys % m)

val lemma_projection (number:expr -> GTot int) (truth:expr -> GTot bool)
                     (w:pos) (e x:expr)
  : Lemma (requires BV.word_model number truth /\ D.scoped [] e /\ projection w e == Some x)
          (ensures D.scoped [] x /\ wide_enough w x /\ number e % pow2 w == number x % pow2 w)

val lemma_reify (number:expr -> GTot int) (truth:expr -> GTot bool)
                    (fuel:nat) (w:pos) (e:expr) (p:form)
  : Lemma (requires model number /\ BV.word_model number truth /\ D.scoped [] e /\
                    normalize fuel w e == Some p)
          (ensures number e % pow2 w == value p number % pow2 w)


val lemma_reify_args (number:expr -> GTot int) (truth:expr -> GTot bool)
                    (fuel:nat) (w:pos) (args:list expr) (ps:list form)
  : Lemma (requires model number /\ BV.word_model number truth /\ D.scoped_args [] args /\
                    normalize_args fuel w args == Some ps)
          (ensures residues (pow2 w) (numbers args number) (values ps number))


val lemma_insert (c:int) (e:expr) (ms:list (int & expr)) (number:expr -> GTot int)
  : Lemma (terms_value (P.insert c e ms) number == c * number e + terms_value ms number)


val lemma_collect (ms acc:list (int & expr)) (number:expr -> GTot int)
  : Lemma (terms_value (P.collect ms acc) number == terms_value ms number + terms_value acc number)


val lemma_zeros (m:pos) (ms:list (int & expr)) (number:expr -> GTot int)
  : Lemma (requires zeros m ms) (ensures terms_value ms number % m == 0)


val lemma_zero (w:pos) (p:form) (number:expr -> GTot int)
  : Lemma (requires zero w p) (ensures value p number % pow2 w == 0)

val lemma_check_residues (number:expr -> GTot int) (truth:expr -> GTot bool) (w:pos) (a b:expr)
  : Lemma (requires model number /\ BV.word_model number truth /\
                    D.scoped [] a /\ D.scoped [] b /\ check_residues w a b)
          (ensures number a % pow2 w == number b % pow2 w)

val lemma_permuted_product (number:expr -> GTot int) (a b:expr)
  : Lemma (requires model number /\ D.scoped [] a /\ D.scoped [] b /\ permuted_product a b)
          (ensures get_sort a == get_sort b /\ number a == number b)

val lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number /\ BV.word_model number truth /\ check a b)
          (ensures get_sort a == get_sort b /\ number a == number b)

val lemma_check_choice (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number /\ BV.word_model number truth /\
                    BV.choice_model number truth /\ check_choice a b)
          (ensures get_sort a == get_sort b /\
                   (exists (w:pos). get_sort a == B.bv_sort w) /\ number a == number b)

val lemma_unit_zero (m:pos) (k inv y:int)
  : Lemma (requires (k * inv) % m == 1)
          (ensures (((k * y) % m == 0) <==> (y % m == 0)))

val lemma_scaled_zero (w:pos) (p q:form) (k:int) (number:expr -> GTot int)
  : Lemma (requires scaled_zero w p q k)
          (ensures ((value p number % pow2 w == 0) <==> (value q number % pow2 w == 0)))

val lemma_equivalent_zero (w:pos) (p q:form) (number:expr -> GTot int)
  : Lemma (requires equivalent_zero w p q)
          (ensures ((value p number % pow2 w == 0) <==> (value q number % pow2 w == 0)))

val lemma_equation_form (number:expr -> GTot int) (truth:expr -> GTot bool)
                       (w:pos) (a b:expr) (p:form)
  : Lemma (requires model number /\ BV.word_model number truth /\
                    D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w /\
                    equation_form w a b == Some p)
          (ensures ((number a == number b) <==> (value p number % pow2 w == 0)))

val lemma_check_equality (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number /\ BV.order_model number truth /\ check_equality a b)
          (ensures get_sort a == bool_sort /\ get_sort b == bool_sort /\ truth a == truth b)
