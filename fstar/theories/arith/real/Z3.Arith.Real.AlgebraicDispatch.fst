module Z3.Arith.Real.AlgebraicDispatch

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module P = Z3.Arith.Real.Power
module G = Z3.Arith.Real.Power.Graphs
module N = Z3.Arith.Rewriter.Power
module R = Z3.Proof.Clause
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

let quotient (m:interpretation) (x y:real) : GTot real =
  if ID.strong_excluded_middle (y == 0.0R) then m.division_zero x else x /. y
#push-options "--ifuel 1"
let rec value (m:interpretation) (e:expr) : GTot real (decreases e) =
  match numeral e with
  | Some q -> scalar q
  | None ->
    (match e with
     | App f [x;y] ->
       if f = times then value m x *. value m y
       else if f = divide then quotient m (value m x) (value m y)
       else if f = power then P.power m.classifier (value m x) (value m y)
       else m.atom e
     | _ -> m.atom e)
#pop-options
let truth (m:interpretation) (e:expr) : GTot bool =
  if e = R.false_expr then false
  else match e with App f [x;y] ->
                     if f = le then ID.strong_excluded_middle (value m x <=. value m y) else m.boolean e
                  | _ -> m.boolean e

#push-options "--fuel 0 --ifuel 0 --using_facts_from 'Prims FStar.Real FStar.Pervasives FStar.Pervasives.Native Z3.Arith.Real.AlgebraicDispatch'"
let lemma_product (q r:ratio)
  : Lemma (scalar (product q r) == scalar q *. scalar r) =
  let n,d = q in let k,e = r in
  P.integer_product_cast n k; P.integer_product_cast d e
let lemma_same (q r:ratio)
  : Lemma (requires same q r) (ensures scalar q == scalar r) =
  let n,d = q in let k,e = r in
  P.integer_product_cast n e; P.integer_product_cast k d
let lemma_larger (q r:ratio)
  : Lemma (requires larger q r) (ensures scalar q >. scalar r) =
  let n,d = q in let k,e = r in
  P.integer_product_cast n e; P.integer_product_cast k d
let lemma_positive (q:ratio)
  : Lemma (requires positive q) (ensures scalar q >. 0.0R) =
  let n,d = q in ()
let lemma_scaled_square (x y k a b:real)
  : Lemma (requires x >. 0.0R /\ y >. 0.0R /\ k >. 0.0R /\
                    x *. x == a /\ y *. y == b /\ a == b *. k *. k)
          (ensures x /. k == y) = ()
let lemma_reciprocal_square (x a:real)
  : Lemma (requires x >. 0.0R /\ x *. x == a)
          (ensures a /. x == x) = ()
let lemma_quotient_square (x y k a b:real)
  : Lemma (requires x >. 0.0R /\ y >. 0.0R /\ k >. 0.0R /\
                    x *. x == a /\ y *. y == b /\ a == b *. (k *. k))
          (ensures x /. y == k) = ()
let lemma_square_bound (x k a:real)
  : Lemma (requires x >. 0.0R /\ k >. 0.0R /\ x *. x == a /\ k *. k >. a)
          (ensures ~(k <=. x)) = ()
#pop-options

let lemma_numeral (m:interpretation) (e:expr) (q:ratio)
  : Lemma (requires numeral e == Some q) (ensures value m e == scalar q) = ()
let lemma_fraction (m:interpretation) (n:int) (d:pos)
  : Lemma (requires d <= 18446744073709551616 /\
                    -18446744073709551616 <= n /\ n <= 18446744073709551616)
          (ensures value m (fraction n d) == of_int n /. of_int d) =
  assert (numeral (fraction n d) == Some (n,d))
let lemma_multiply (m:interpretation) (x y:expr)
  : Lemma (value m (App times [x;y]) == value m x *. value m y) =
  assert_norm (numeral (App times [x;y]) == None)
let lemma_divide (m:interpretation) (x y:expr)
  : Lemma (requires value m y =!= 0.0R)
          (ensures value m (App divide [x;y]) == value m x /. value m y) =
  assert_norm (numeral (App divide [x;y]) == None)
let lemma_power (m:interpretation) (x y:expr)
  : Lemma (value m (App power [x;y]) == P.power m.classifier (value m x) (value m y)) =
  assert_norm (numeral (App power [x;y]) == None)
let lemma_root (m:interpretation) (e:expr) (q:ratio)
  : Lemma (requires root_ratio e == Some q)
          (ensures value m e >. 0.0R /\ value m e *. value m e == scalar q) =
  match e with
  | App f [x;h] ->
    lemma_numeral m x q; lemma_positive q;
    lemma_fraction m 1 2;
    lemma_power m x h;
    G.root_is_total_power m.classifier (scalar q) 2;
    G.root_satisfies (scalar q) 2;
    N.power_one (G.root (scalar q) 2);
    assert (N.ipow (G.root (scalar q) 2) 2 ==
            G.root (scalar q) 2 *. G.root (scalar q) 2)
  | _ -> ()
let lemma_squared (m:interpretation) (x y:expr) (q:ratio)
  : Lemma (requires numeral y == Some q /\ same q (2,1))
          (ensures value m (App power [x;y]) == value m x *. value m x) =
  lemma_numeral m y q; lemma_same q (2,1);
  lemma_power m x y;
  P.natural_bridge m.classifier (value m x) 2;
  N.power_one (value m x)

let lemma_directed (m:interpretation) (a b:expr)
  : Lemma (requires directed a b) (ensures equivalent m a b) =
  match a with
  | App f [x;y] ->
    if f = times then
      (match root_ratio x,numeral b with
       | Some q,Some r ->
         lemma_root m x q; lemma_numeral m b r; lemma_same q r; lemma_multiply m x y
       | _,_ -> ())
    else if f = power then
      (match root_ratio x,numeral y,numeral b with
       | Some q,Some k,Some r ->
         lemma_root m x q; lemma_numeral m b r; lemma_same q r; lemma_squared m x y k
       | _,_,_ -> ())
    else if f = divide then
      (match root_ratio x,numeral y,root_ratio b with
       | Some q,Some k,Some r ->
         lemma_root m x q; lemma_root m b r; lemma_numeral m y k; lemma_positive k;
         lemma_same q (product (product r k) k);
         lemma_product r k; lemma_product (product r k) k;
         lemma_divide m x y;
         lemma_scaled_square (value m x) (value m b) (scalar k) (scalar q) (scalar r)
       | _,_,_ ->
         (match numeral x,root_ratio y with
          | Some q,Some r ->
            lemma_numeral m x q; lemma_root m y r; lemma_same q r;
            lemma_divide m x y; lemma_reciprocal_square (value m y) (scalar r)
          | _,_ ->
            (match root_ratio x,root_ratio y,numeral b with
             | Some q,Some r,Some k ->
               lemma_root m x q; lemma_root m y r; lemma_numeral m b k;
               lemma_positive k; lemma_same q (product r (product k k));
               lemma_product k k; lemma_product r (product k k);
               lemma_divide m x y;
               lemma_quotient_square (value m x) (value m y) (scalar k) (scalar q) (scalar r)
             | _,_,_ -> ())))
    else
      (match numeral x,root_ratio y with
       | Some q,Some r ->
         lemma_numeral m x q; lemma_root m y r; lemma_positive q;
         lemma_larger (product q q) r; lemma_product q q;
         lemma_square_bound (value m y) (scalar q) (scalar r)
       | _,_ -> ())
  | _ -> ()
let lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures equivalent m a b) =
  if directed a b then lemma_directed m a b else lemma_directed m b a
