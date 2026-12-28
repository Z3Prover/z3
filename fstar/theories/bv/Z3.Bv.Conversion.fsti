module Z3.Bv.Conversion

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open Z3.Bv.Syntax
open FStar.List.Tot
module A = Z3.Arith.Linear.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module K = Z3.Bv.Bitwise
module L = Z3.Bv.Linear
module P = Z3.Arith.Linear.Semantics
module R = Z3.Proof.Clause
module S = Z3.Bv.Signed
module Slice = Z3.Bv.Slice
module V = Z3.Datatype.Value

let cast (e:expr) : option (pos & expr) =
  match e with
  | App f [x] ->
    (match f.int_params with
     | [w] ->
       if w > 0 && w <= 4096 && f.interp = Some B.op_int2bv &&
          f.domain = [A.int_s] && f.range = B.bv_sort w && get_sort x = A.int_s
       then Some (w, x) else None
     | _ -> None)
  | _ -> None

let to_integer (e:expr) : option (bool & pos & expr) =
  match e with
  | App f [x] ->
    (match f.int_params with
     | [w] ->
       if w > 0 && w <= 4096 &&
          (f.interp = Some B.op_ubv2int || f.interp = Some B.op_sbv2int) &&
          f.domain = [B.bv_sort w] && f.range = A.int_s && get_sort x = B.bv_sort w
       then Some (f.interp = Some B.op_sbv2int, w, x) else None
     | _ -> None)
  | _ -> None

let signed_key (w:pos) (x:expr) : expr =
  App { decl_name = "sbv_to_int"; domain = [B.bv_sort w]; range = A.int_s;
        interp = Some B.op_sbv2int; int_params = [w] } [x]

(* Signed atoms denote mathematical signed values, not evaluations of freshly
   constructed expressions. All other atoms keep their original interpretation. *)
let atom_number (number:expr -> GTot int) (e:expr) : GTot int =
  match to_integer e with
  | Some (true, w, x) -> S.signed w (number x)
  | _ -> number e

let int_numeral (e:expr) : option int =
  if get_sort e <> A.int_s then None
  else match A.numeral e with Some (n, 1) -> Some n | _ -> None

let int_operation (e:expr) : option (A.operation & list expr) =
  match e with
  | App f args ->
    if f.range <> A.int_s then None
    else (match A.operation_of f args with
          | Some A.Add -> Some (A.Add, args)
          | Some A.Mul -> Some (A.Mul, args)
          | Some A.Sub -> Some (A.Sub, args)
          | _ -> None)
  | _ -> None

let int_calculate (op:A.operation) (xs:list int) : int =
  match op, xs with
  | A.Add, _ -> L.isum xs
  | A.Mul, _ -> L.iproduct xs
  | A.Sub, [x] -> -x
  | A.Sub, x :: rest -> x - L.isum rest
  | _, _ -> 0

let int_combine (op:A.operation) (ps:list L.form) : option L.form =
  match op, ps with
  | A.Add, _ -> Some (L.sum ps)
  | A.Mul, _ -> L.product ps
  | A.Sub, [p] -> Some (L.scale (-1) p)
  | A.Sub, p :: rest -> Some (L.add p (L.scale (-1) (L.sum rest)))
  | _, _ -> None

let extension (e:expr) : option (pos & bool & pos & expr) =
  match Slice.classify e with
  | Some (w, Slice.Extend signed q x) -> Some (w, signed, q, x)
  | _ -> None

let signed_tail (w:pos) (x t:expr) : bool =
  match int_operation t with
  | Some (op, [u; n]) ->
    to_integer u = Some (false, w, x) &&
    ((op = A.Add && int_numeral n = Some (-pow2 w)) ||
     (op = A.Sub && int_numeral n = Some (pow2 w)))
  | _ -> false

let signed_conditional (e:expr) : option (pos & expr) =
  match e with
  | App f [c; t; u] ->
    if f <> B.term_ite_decl A.int_s then None
    else (match to_integer u, Slice.bit_test c with
          | Some (false, w, x), Some a ->
            if a.Slice.width = w && a.Slice.argument = x && a.Slice.index = w - 1 && signed_tail w x t
            then Some (w, x) else None
          | _, _ -> None)
  | _ -> None

let signed_form (w:pos) (x:expr) : L.form =
  match B.numeral x with
  | Some (q, n) -> if q = w then L.constant (S.signed w n) else L.atom (signed_key w x)
  | None -> L.atom (signed_key w x)

let rec word_form (fuel:nat) (e:expr) : Tot (option L.form) (decreases fuel) =
  if fuel = 0 then None
  else match get_sort e with
  | SortApp (BvSymbol w) [] ->
    if w <= 0 || w > 4096 then None
    else (match B.numeral e with
          | Some (_, n) -> Some (L.constant n)
          | None ->
            (match B.concat_parts e with
             | Some c ->
               (match word_form (fuel - 1) c.left, word_form (fuel - 1) c.right with
                | Some p, Some q -> Some (L.add (L.scale (pow2 c.right_width) p) q)
                | _, _ -> None)
             | None ->
               (match extension e with
                | Some (_, false, _, x) -> word_form (fuel - 1) x
                | _ -> Some (L.atom e))))
  | _ -> None

let rec integer_form (fuel:nat) (e:expr)
  : Tot (option L.form) (decreases %[fuel; 0]) =
  if fuel = 0 || get_sort e <> A.int_s then None
  else match int_numeral e with
  | Some n -> Some (L.constant n)
  | None ->
    (match to_integer e with
     | Some (false, _, x) -> word_form (fuel - 1) x
     | Some (true, w, x) -> Some (signed_form w x)
     | None ->
       (match signed_conditional e with
        | Some (w, x) -> Some (signed_form w x)
        | None ->
          (match int_operation e with
           | Some (op, args) ->
             (match integer_forms (fuel - 1) args with
              | None -> None
              | Some ps ->
                (match int_combine op ps with Some p -> Some p | None -> Some (L.atom e)))
           | None -> Some (L.atom e))))

and integer_forms (fuel:nat) (args:list expr)
  : Tot (option (list L.form)) (decreases %[fuel; 1; args]) =
  match args with
  | [] -> Some []
  | x :: rest ->
    (match integer_form fuel x, integer_forms fuel rest with
     | Some p, Some ps -> Some (p :: ps)
     | _, _ -> None)

let rec modular_form (fuel:nat) (w:pos) (e:expr)
  : Tot (option L.form) (decreases %[fuel; 0]) =
  if fuel = 0 then None
  else if get_sort e = A.int_s then
    (match to_integer e with
     | Some (true, q, x) ->
       if q >= w then modular_form (fuel - 1) w x else integer_form (fuel - 1) e
     | _ -> integer_form (fuel - 1) e)
  else match get_sort e with
  | SortApp (BvSymbol q) [] ->
    if q <= 0 || q > 4096 then None
    else if q < w then word_form (fuel - 1) e
    else (match cast e with
          | Some (_, x) -> modular_form (fuel - 1) w x
          | None ->
            (match B.extract_parts e with
             | Some s ->
               if s.low = 0 then modular_form (fuel - 1) w s.operand
               else word_form (fuel - 1) e
             | None ->
               (match extension e with
                | Some (_, signed, n, x) ->
                  if n >= w then modular_form (fuel - 1) w x
                  else if signed then Some (signed_form n x) else word_form (fuel - 1) x
                | None ->
                  (match e with
                   | App f args ->
                     (match L.classify f args with
                      | Some (_, op) ->
                        (match modular_forms (fuel - 1) w args with
                         | None -> None
                         | Some ps ->
                           (match L.combine op ps with
                            | Some p -> Some p | None -> word_form (fuel - 1) e))
                      | None -> word_form (fuel - 1) e)
                   | _ -> word_form (fuel - 1) e))))
  | _ -> None

and modular_forms (fuel:nat) (w:pos) (args:list expr)
  : Tot (option (list L.form)) (decreases %[fuel; 1; args]) =
  match args with
  | [] -> Some []
  | x :: rest ->
    (match modular_form fuel w x, modular_forms fuel w rest with
     | Some p, Some ps -> Some (p :: ps)
     | _, _ -> None)

let difference (p q:L.form) : L.form = L.add p (L.scale (-1) q)
let exact_zero (p:L.form) : bool = p.L.cst = 0 && P.all_zero (P.collect p.L.terms [])
let same_form (p q:L.form) : bool = exact_zero (difference p q)

let numeric_form (e:expr) : option L.form =
  if get_sort e = A.int_s then integer_form 64 e else word_form 64 e

let equation_form (e:expr) : option L.form =
  match e with
  | App f [x; y] ->
    if f <> R.eq_decl (get_sort x) || get_sort x <> get_sort y then None
    else (match numeric_form x, numeric_form y with
          | Some p, Some q -> Some (difference p q)
          | _, _ -> None)
  | _ -> None

let impossible_equality (e:expr) : bool =
  match e with
  | App f [x; y] ->
    if f <> R.eq_decl A.int_s then false
    else (match to_integer x, int_numeral y with
          | Some (false, w, _), Some n -> n < 0 || n >= pow2 w
          | _, _ ->
            (match int_numeral x, to_integer y with
             | Some n, Some (false, w, _) -> n < 0 || n >= pow2 w
             | _, _ -> false))
  | _ -> false

let rec cast_arguments (w:pos) (xs ys:list expr) : Tot bool (decreases xs) =
  match xs, ys with
  | [], [] -> true
  | x :: rest, y :: tail -> cast y = Some (w, x) && cast_arguments w rest tail
  | _, _ -> false

let cast_product (a b:expr) : bool =
  match cast a, b with
  | Some (w, x), App f args ->
    (match int_operation x, L.classify f args with
     | Some (A.Mul, xs), Some (q, L.Mul) -> w = q && cast_arguments w xs args
     | _, _ -> false)
  | _, _ -> false

let upper_bound (w:pos) (e:expr) : int =
  match B.numeral e with
  | Some (q, n) -> if q = w then n else pow2 w - 1
  | None ->
    (match B.concat_parts e with
     | Some c ->
       (match B.numeral c.left with
        | Some (q, n) ->
          if c.left_width + c.right_width = w && q = c.left_width
          then (n + 1) * pow2 c.right_width - 1 else pow2 w - 1
        | None -> pow2 w - 1)
     | None ->
       (match extension e with
        | Some (q, false, n, _) -> if q = w then pow2 n - 1 else pow2 w - 1
        | _ -> pow2 w - 1))

let nonwrapping_binary (a b:expr) : bool =
  match to_integer a, b with
  | Some (false, w, App f [x; y]), App _ [u; v] ->
    to_integer u = Some (false, w, x) && to_integer v = Some (false, w, y) &&
    (match L.classify f [x; y], int_operation b with
     | Some (q, L.Add), Some (A.Add, _) ->
       q = w && upper_bound w x + upper_bound w y < pow2 w
     | Some (q, L.Mul), Some (A.Mul, _) ->
       q = w && upper_bound w x * upper_bound w y < pow2 w
     | _, _ -> false)
  | _, _ -> false

let check (a b:expr) : bool =
  if not (Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
          D.scoped [] a && D.scoped [] b && get_sort a = get_sort b)
  then false
  else match get_sort a with
  | SortApp (BvSymbol w) [] ->
    w > 0 && w <= 4096 &&
    (cast_product a b || cast_product b a ||
     (match modular_form 64 w a, modular_form 64 w b with
     | Some p, Some q -> L.zero w (difference p q)
     | _, _ -> false))
  | SortApp IntSymbol [] ->
    nonwrapping_binary a b || nonwrapping_binary b a ||
    (match integer_form 64 a, integer_form 64 b with
     | Some p, Some q -> same_form p q
     | _, _ -> false)
  | SortApp BoolSymbol [] ->
    (match equation_form a, equation_form b with
     | Some p, Some q -> same_form p q || same_form p (L.scale (-1) q)
     | _, _ -> (impossible_equality a && b = R.false_expr) ||
               (impossible_equality b && a = R.false_expr))
  | _ -> false

(* Each clause describes one primitive operator, not a rewrite/checker law. *)
let model (number:expr -> GTot int) (truth:expr -> GTot bool) : prop =
  (forall (e:expr) (w:pos) (x:expr). {:pattern (cast e); (number x); (pow2 w)}
    D.scoped [] e /\ cast e == Some (w, x) ==>
    number e == number x % pow2 w) /\
  (forall (e:expr) (signed:bool) (w:pos) (x:expr).
    D.scoped [] e /\ to_integer e == Some (signed, w, x) ==>
    number e == (if signed then S.signed w (number x) else number x)) /\
  (forall (e:expr) (n:int).
    D.scoped [] e /\ int_numeral e == Some n ==> number e == n) /\
  (forall (e:expr) (op:A.operation) (args:list expr).
    D.scoped [] e /\ int_operation e == Some (op, args) ==>
    number e == int_calculate op (L.numbers args number)) /\
  (forall (e:expr) (w q:pos) (signed:bool) (x:expr).
    D.scoped [] e /\ extension e == Some (w, signed, q, x) ==>
    number e == (if signed then S.signed q (number x) else number x) % pow2 w) /\
  (forall (c t u:expr).
    D.scoped [] c /\ D.scoped [] t /\ D.scoped [] u /\
    get_sort c == bool_sort /\ get_sort t == A.int_s /\ get_sort u == A.int_s ==>
    number (App (B.term_ite_decl A.int_s) [c; t; u]) ==
      (if truth c then number t else number u)) /\
  (forall (x y:expr).
    D.scoped [] x /\ D.scoped [] y /\ get_sort x == A.int_s /\ get_sort y == A.int_s ==>
    truth (R.mk_eq_expr x y) == (number x = number y))

let assumptions (number:expr -> GTot int) (truth:expr -> GTot bool) : prop =
  model number truth /\ BV.order_model number truth /\ L.model number /\
  Slice.guard_model number truth

val lemma_word_form (number:expr -> GTot int) (truth:expr -> GTot bool)
                    (fuel:nat) (e:expr) (p:L.form)
  : Lemma (requires assumptions number truth /\ D.scoped [] e /\ word_form fuel e == Some p)
          (ensures number e == L.value p (atom_number number))

val lemma_integer_form (number:expr -> GTot int) (truth:expr -> GTot bool)
                       (fuel:nat) (e:expr) (p:L.form)
  : Lemma (requires assumptions number truth /\ D.scoped [] e /\ integer_form fuel e == Some p)
          (ensures number e == L.value p (atom_number number))

val lemma_modular_form (number:expr -> GTot int) (truth:expr -> GTot bool)
                       (fuel:nat) (w:pos) (e:expr) (p:L.form)
  : Lemma (requires assumptions number truth /\ D.scoped [] e /\ modular_form fuel w e == Some p)
          (ensures number e % pow2 w == L.value p (atom_number number) % pow2 w)

val lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires assumptions number truth /\ check a b)
          (ensures D.scoped [] a /\ D.scoped [] b /\ get_sort a == get_sort b /\
                   (match get_sort a with
                    | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096
                    | SortApp IntSymbol [] | SortApp BoolSymbol [] -> True
                    | _ -> False) /\
                   (if get_sort a = bool_sort then truth a == truth b else number a == number b))

let integer_reflection (#base:sort -> Type0) (sigma:V.signature)
                       (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                       (project:(s:sort -> V.value base sigma s -> GTot int)) : prop =
  forall (x y:expr).
    D.scoped [] x /\ D.scoped [] y /\ get_sort x == A.int_s /\ get_sort y == A.int_s /\
    project (get_sort x) (V.evaluate sigma i [] rho x) ==
    project (get_sort y) (V.evaluate sigma i [] rho y) ==>
    V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y
