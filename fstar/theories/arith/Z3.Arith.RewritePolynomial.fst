module Z3.Arith.RewritePolynomial

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open FStar.Real
open FStar.List.Tot
module A = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope
module E = Z3.Arith.Polynomial
module L = FStar.List.Tot
module P = Z3.Arith.Linear.Semantics
module R = Z3.Arith.Syntax

#push-options "--using_facts_from 'Prims FStar.Real' --fuel 0 --ifuel 0"
let lemma_times_associative (a b c:real)
  : Lemma (a *. (b *. c) == (a *. b) *. c) = ()

let lemma_times_commutative (a b:real)
  : Lemma (a *. b == b *. a) = ()

let lemma_times_distributive (a b c:real)
  : Lemma (a *. (b +. c) == a *. b +. a *. c) = ()

let lemma_times_step (a b x y tail:real)
  : Lemma ((a *. b) *. (x *. y) +. a *. x *. tail ==
           a *. x *. (b *. y +. tail)) =
  lemma_times_associative a b (x *. y);
  lemma_times_associative b x y;
  lemma_times_commutative b x;
  lemma_times_associative x b y;
  lemma_times_associative a x (b *. y);
  lemma_times_distributive (a *. x) (b *. y) tail

let lemma_times_sum (a x y z:real)
  : Lemma (a *. x *. z +. y *. z == (a *. x +. y) *. z) =
  lemma_times_commutative (a *. x +. y) z;
  lemma_times_distributive z (a *. x) y;
  lemma_times_commutative z (a *. x);
  lemma_times_commutative z y

let lemma_product_congruence (a a' x x' tail:real)
  : Lemma (requires a == a' /\ x == x')
          (ensures a *. x +. tail == a' *. x' +. tail) = ()

let lemma_sum_congruence (head tail tail':real)
  : Lemma (requires tail == tail')
          (ensures head +. tail == head +. tail') = ()
#pop-options

#push-options "--fuel 0 --ifuel 1"
let rec lemma_monomial_append (xs ys:list expr) (rho:expr -> real)
  : Lemma (monomial (xs @ ys) rho == monomial xs rho *. monomial ys rho)
          (decreases xs) =
  match xs with
  | [] ->
    assert_norm ([] @ ys == ys);
    assert_norm (monomial [] rho == 1.0R)
  | x :: rest ->
    lemma_monomial_append rest ys rho;
    assert_norm ((x :: rest) @ ys == x :: (rest @ ys));
    assert_norm (monomial (x :: (rest @ ys)) rho ==
      rho x *. monomial (rest @ ys) rho);
    assert_norm (monomial (x :: rest) rho == rho x *. monomial rest rho);
    lemma_times_associative (rho x) (monomial rest rho) (monomial ys rho)
#pop-options

let rec lemma_remove (x:expr) (xs ys:list expr) (rho:expr -> real)
  : Lemma (requires R.remove_factor x xs == Some ys)
          (ensures monomial xs rho == rho x *. monomial ys rho)
          (decreases xs) =
  match xs with
  | [] -> ()
  | y :: rest -> if x <> y then lemma_remove x rest (Some?.v (R.remove_factor x rest)) rho

let rec lemma_permutation (xs ys:list expr) (rho:expr -> real)
  : Lemma (requires R.factor_permutation xs ys)
          (ensures monomial xs rho == monomial ys rho)
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    let tail = Some?.v (R.remove_factor x ys) in
    lemma_remove x ys tail rho;
    lemma_permutation rest tail rho

let rec lemma_insert (n:int) (xs:list expr) (p:polynomial) (rho:expr -> real)
  : Lemma (value (insert n xs p) rho == of_int n *. monomial xs rho +. value p rho)
          (decreases p) =
  match p with
  | [] -> ()
  | (m, ys) :: rest ->
    if R.factor_permutation xs ys then (
      lemma_permutation xs ys rho;
      P.lemma_of_int_sum n m)
    else lemma_insert n xs rest rho

let rec lemma_collect (p acc:polynomial) (rho:expr -> real)
  : Lemma (value (collect p acc) rho == value p rho +. value acc rho)
          (decreases p) =
  match p with
  | [] -> ()
  | (n, xs) :: rest ->
    lemma_insert n xs acc rho;
    lemma_collect rest (insert n xs acc) rho

let rec lemma_negate (p:polynomial) (rho:expr -> real)
  : Lemma (value (negate p) rho == 0.0R -. value p rho)
          (decreases p) =
  match p with
  | [] -> ()
  | (n, _) :: rest -> P.lemma_of_int_product (-1) n; lemma_negate rest rho

#push-options "--fuel 0 --ifuel 1"
let rec lemma_times_row (n:int) (xs:list expr) (q:polynomial) (rho:expr -> real)
  : Lemma (value (L.map (scale_row n xs) q) rho ==
           of_int n *. monomial xs rho *. value q rho)
          (decreases q) =
  match q with
  | [] ->
    assert_norm (L.map (scale_row n xs) [] == []);
    assert_norm (value [] rho == 0.0R)
  | (m, ys) :: rest ->
    P.lemma_of_int_product n m;
    lemma_monomial_append xs ys rho;
    lemma_times_row n xs rest rho;
    assert_norm (L.map (scale_row n xs) ((m, ys) :: rest) ==
      (n * m, xs @ ys) :: L.map (scale_row n xs) rest);
    assert_norm (value ((m, ys) :: rest) rho ==
      of_int m *. monomial ys rho +. value rest rho);
    assert_norm (value ((n * m, xs @ ys) ::
      L.map (scale_row n xs) rest) rho ==
      of_int (n * m) *. monomial (xs @ ys) rho +.
      value (L.map (scale_row n xs) rest) rho);
    calc (==) {
      value (L.map (scale_row n xs) q) rho;
      == {} of_int (n * m) *. monomial (xs @ ys) rho +.
        value (L.map (scale_row n xs) rest) rho;
      == { lemma_product_congruence (of_int (n * m)) (of_int n *. of_int m)
             (monomial (xs @ ys) rho) (monomial xs rho *. monomial ys rho)
             (value (L.map (scale_row n xs) rest) rho) }
        (of_int n *. of_int m) *. (monomial xs rho *. monomial ys rho) +.
        value (L.map (scale_row n xs) rest) rho;
      == { lemma_sum_congruence ((of_int n *. of_int m) *. (monomial xs rho *. monomial ys rho))
             (value (L.map (scale_row n xs) rest) rho)
             (of_int n *. monomial xs rho *. value rest rho) }
        (of_int n *. of_int m) *. (monomial xs rho *. monomial ys rho) +.
        of_int n *. monomial xs rho *. value rest rho;
      == { lemma_times_step (of_int n) (of_int m) (monomial xs rho)
             (monomial ys rho) (value rest rho) }
        of_int n *. monomial xs rho *. (of_int m *. monomial ys rho +. value rest rho);
      == {} of_int n *. monomial xs rho *. value q rho;
    }

let rec lemma_times (p q:polynomial) (rho:expr -> real)
  : Lemma (value (times p q) rho == value p rho *. value q rho)
          (decreases p) =
  match p with
  | [] ->
    assert_norm (times [] q == []);
    assert_norm (value [] rho == 0.0R)
  | (n, xs) :: rest ->
    lemma_times_row n xs q rho;
    lemma_times rest q rho;
    assert_norm (value ((n, xs) :: rest) rho ==
      of_int n *. monomial xs rho +. value rest rho);
    assert_norm (times ((n, xs) :: rest) q ==
      L.map (scale_row n xs) q @ times rest q);
    P.lemma_append (L.map (scale_row n xs) q)
      (times rest q) (monomial_weight rho);
    calc (==) {
      value (times p q) rho;
      == {} value (L.map (scale_row n xs) q) rho +.
        value (times rest q) rho;
      == {} of_int n *. monomial xs rho *. value q rho +. value rest rho *. value q rho;
      == { lemma_times_sum (of_int n) (monomial xs rho) (value rest rho) (value q rho) }
        (of_int n *. monomial xs rho +. value rest rho) *. value q rho;
      == {} value p rho *. value q rho;
    }
#pop-options

let rec lemma_sum (ps:list polynomial) (rho:expr -> real)
  : Lemma (value (sum ps) rho == E.numeric_sum (L.map (fun p -> value p rho) ps))
          (decreases ps) =
  match ps with
  | [] -> ()
  | p :: rest ->
    P.lemma_append p (sum rest) (monomial_weight rho);
    lemma_sum rest rho

let rec lemma_product (ps:list polynomial) (p:polynomial) (rho:expr -> real)
  : Lemma (requires product ps == Some p)
          (ensures value p rho == E.numeric_product (L.map (fun q -> value q rho) ps))
          (decreases ps) =
  match ps with
  | [] -> ()
  | q :: rest ->
    let r = Some?.v (product rest) in
    lemma_product rest r rho;
    lemma_times q r rho

let lemma_combine (op:A.operation) (ps:list polynomial) (p:polynomial) (rho:expr -> real)
  : Lemma (requires combine op ps == Some p)
          (ensures value p rho == calculate op (L.map (fun q -> value q rho) ps)) =
  match op with
  | A.Add -> lemma_sum ps rho
  | A.Mul -> lemma_product ps p rho
  | A.Sub ->
    (match ps with
     | [] -> ()
     | [q] -> lemma_negate q rho
     | q :: rest ->
       lemma_sum rest rho;
       lemma_negate (sum rest) rho;
       P.lemma_append q (negate (sum rest)) (monomial_weight rho))
  | A.ToReal -> (match ps with [_] -> () | _ -> ())
  | _ -> ()

let rec lemma_numeric_arguments (s:sort) (args:list expr)
  : Lemma (requires A.numeric_sort s /\ A.same_sort s args)
          (ensures L.for_all (fun e -> A.numeric_sort (get_sort e)) args)
          (decreases args) =
  match args with [] -> () | _ :: rest -> lemma_numeric_arguments s rest

let rec lemma_normalize (scope:list sort) (rho:expr -> real)
                        (fuel:nat) (e:expr) (p:polynomial)
  : Lemma (requires faithful scope rho /\ D.scoped scope e /\
                    A.numeric_sort (get_sort e) /\ normalize fuel e == Some p)
          (ensures value p rho == rho e)
          (decreases %[fuel; 0]) =
  assert (primitive e rho);
  match A.numeral e with
  | Some (_, 1) -> ()
  | _ ->
    (match e with
     | App f args ->
       (match A.operation_of f args with
        | Some A.Add | Some A.Mul | Some A.Sub | Some A.ToReal ->
          let ps = Some?.v (normalize_args (fuel - 1) args) in
          if A.operation_of f args = Some A.ToReal then
            (match args with [_] -> () | _ -> ())
          else lemma_numeric_arguments f.range args;
          lemma_normalize_args scope rho (fuel - 1) args ps;
          lemma_combine (Some?.v (A.operation_of f args)) ps p rho
        | _ -> ())
     | _ -> ())

and lemma_normalize_args (scope:list sort) (rho:expr -> real)
                         (fuel:nat) (args:list expr) (ps:list polynomial)
  : Lemma (requires faithful scope rho /\ D.scoped_args scope args /\
                    L.for_all (fun e -> A.numeric_sort (get_sort e)) args /\
                    normalize_args fuel args == Some ps)
          (ensures L.map (fun p -> value p rho) ps == L.map rho args)
          (decreases %[fuel; 1; args]) =
  match args with
  | [] -> ()
  | e :: rest ->
    lemma_normalize scope rho fuel e (Some?.v (normalize fuel e));
    lemma_normalize_args scope rho fuel rest (Some?.v (normalize_args fuel rest))

let lemma_check (scope:list sort) (rho:expr -> real) (a b:expr)
  : Lemma (requires faithful scope rho /\ D.scoped scope a /\ D.scoped scope b /\ check a b)
          (ensures rho a == rho b) =
  let p = Some?.v (normalize 64 a) in
  let q = Some?.v (normalize 64 b) in
  lemma_normalize scope rho 64 a p;
  lemma_normalize scope rho 64 b q;
  lemma_negate q rho;
  P.lemma_append p (negate q) (monomial_weight rho);
  lemma_collect (p @ negate q) [] rho;
  P.lemma_all_zero (collect (p @ negate q) []) (monomial_weight rho)
