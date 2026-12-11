module Z3.Arith.Polynomial

#set-options "--smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open FStar.Real
open FStar.List.Tot
open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module P = Z3.Arith.Linear.Semantics

let rec numeric_sum (xs:list real) : Tot real (decreases xs) =
  match xs with [] -> 0.0R | x :: rest -> x +. numeric_sum rest

let rec numeric_product (xs:list real) : Tot real (decreases xs) =
  match xs with [] -> 1.0R | x :: rest -> x *. numeric_product rest

let numeric_subtract (xs:list real) : real =
  match xs with
  | [] -> 0.0R
  | [x] -> 0.0R -. x
  | x :: rest -> x -. numeric_sum rest

let numeric_relation (r:A.relation) (x y:real) : prop =
  match r with
  | A.Le -> x <=. y
  | A.Lt -> x <. y
  | A.Ge -> y <=. x
  | A.Gt -> y <. x
  | A.Eq -> x == y

let denotes (p:A.poly) (v:real) (r:expr -> real) : prop =
  P.value p r == of_int p.denom *. v

let rec denotations (ps:list A.poly) (xs:list real) (r:expr -> real)
  : Tot prop (decreases ps) =
  match ps, xs with
  | [], [] -> True
  | p :: rest, x :: tail -> denotes p x r /\ denotations rest tail r
  | _, _ -> False

#push-options "--using_facts_from 'Prims FStar.Real' --fuel 0 --ifuel 0"

val lemma_scaled_sum (a b x y:real)
  : Lemma (b *. (a *. x) +. a *. (b *. y) == (a *. b) *. (x +. y))

val lemma_scaled_product (a b x y:real)
  : Lemma ((a *. x) *. (b *. y) == (a *. b) *. (x *. y))

val lemma_product_value (a b x y px qx tx:real)
  : Lemma (requires px == a *. x /\ qx == b *. y /\ tx == px *. qx)
          (ensures tx == (a *. b) *. (x *. y))

val lemma_scaled_quotient (a b c x y z:real)
  : Lemma (requires b *. y == c /\ z *. y == x)
          (ensures b *. (a *. x) == (c *. a) *. z)

val lemma_negative_quotient (a b c x z:real)
  : Lemma (requires b *. (a *. x) == (c *. a) *. z)
          (ensures (0.0R -. b) *. (a *. x) == ((0.0R -. c) *. a) *. z)

val lemma_scaled_value (n d a x z:real)
  : Lemma (requires n *. x == d *. z)
          (ensures n *. (a *. x) == (d *. a) *. z)

#pop-options

val lemma_denotes_intro (p:A.poly) (x:real) (r:expr -> real)
  : Lemma (requires P.value p r == of_int p.denom *. x)
          (ensures denotes p x r)

val lemma_denotes_add (p q:A.poly) (x y:real) (r:expr -> real)
  : Lemma (requires denotes p x r /\ denotes q y r)
          (ensures denotes (P.add p q) (x +. y) r)

val lemma_sum (ps:list A.poly) (xs:list real) (r:expr -> real)
  : Lemma (requires denotations ps xs r)
          (ensures denotes (P.sum ps) (numeric_sum xs) r)


val lemma_denotes_multiply (p q t:A.poly) (x y:real) (r:expr -> real)
  : Lemma (requires denotes p x r /\ denotes q y r /\ P.multiply p q == Some t)
          (ensures denotes t (x *. y) r)

val lemma_product (ps:list A.poly) (xs:list real) (p:A.poly) (r:expr -> real)
  : Lemma (requires denotations ps xs r /\ P.product ps == Some p)
          (ensures denotes p (numeric_product xs) r)


val lemma_denotes_negative (p:A.poly) (x:real) (r:expr -> real)
  : Lemma (requires denotes p x r)
          (ensures denotes (P.scale (-1) 1 p) (0.0R -. x) r)

val lemma_subtract (ps:list A.poly) (xs:list real) (p:A.poly) (r:expr -> real)
  : Lemma (requires denotations ps xs r /\ A.subtract ps == Some p)
          (ensures denotes p (numeric_subtract xs) r)

val lemma_denotes_scale (n:int) (d:pos) (p:A.poly) (x z:real) (r:expr -> real)
  : Lemma (requires denotes p x r /\ of_int n *. x == of_int d *. z)
          (ensures denotes (P.scale n d p) z r)

val lemma_divide (p q t:A.poly) (x y z:real) (r:expr -> real)
  : Lemma (requires denotes p x r /\ denotes q y r /\
                    A.divide p q == Some t /\ (~(y == 0.0R) ==> z *. y == x))
          (ensures denotes t z r)

let parsed_holds (positive:bool) (r:A.relation) (x y:real) : prop =
  if r = A.Eq then positive ==> x == y
  else if positive then numeric_relation r x y else ~(numeric_relation r x y)

let reversed (positive:bool) (r:A.relation) : bool =
  (positive && (r = A.Ge || r = A.Gt)) ||
  (not positive && (r = A.Le || r = A.Lt))

let difference (positive:bool) (r:A.relation) (x y:real) : real =
  if reversed positive r then y -. x else x -. y

val lemma_oriented (positive:bool) (rel:A.relation) (p q:A.poly)
                   (x y:real) (r:expr -> real)
  : Lemma (requires denotes p x r /\ denotes q y r)
          (ensures P.value (fst (A.oriented positive rel p q)) r ==
                   of_int (fst (A.oriented positive rel p q)).denom *.
                   difference positive rel x y)

val lemma_integer_step (d:pos) (n m:int) (v:real)
  : Lemma (requires v == of_int d *. (of_int n -. of_int m) /\ v <. 0.0R)
          (ensures v +. of_int d <=. 0.0R)

val lemma_weighted (c:A.coefficient) (p:bool) (rel:A.relation) (integer:bool)
                   (pa pb:A.poly) (x y:real) (nx ny:int) (rv:expr -> real)
  : Lemma (requires fst c <> 0 /\ (rel <> A.Eq \/ p) /\
                    denotes pa x rv /\ denotes pb y rv /\ parsed_holds p rel x y /\
                    (integer ==> x == of_int nx /\ y == of_int ny))
          (ensures P.holds (A.weighted c p rel integer pa pb) rv)
