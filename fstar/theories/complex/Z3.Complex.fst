module Z3.Complex

open FStar.Real
module ID = FStar.IndefiniteDescription

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

let quotient_model (at_zero:real -> GTot real) : GTot quotient =
  { apply = fun x y ->
      if ID.strong_excluded_middle (y == 0.0R) then at_zero x else x /. y }

let lemma_add_commutative (z w:number) = ()
let lemma_add_associative (z w u:number) = ()
let lemma_multiply_commutative (z w:number) = ()

#push-options "--using_facts_from 'Prims FStar.Real' --fuel 0 --ifuel 0"
let lemma_product_associative (x y z:real)
  : Lemma ((x *. y) *. z == x *. (y *. z)) = ()

let lemma_sum_product (x y z:real)
  : Lemma ((x +. y) *. z == x *. z +. y *. z) = ()

let lemma_difference_product (x y z:real)
  : Lemma ((x -. y) *. z == x *. z -. y *. z) = ()

let lemma_product_sum (x y z:real)
  : Lemma (x *. (y +. z) == x *. y +. x *. z) = ()

let lemma_product_difference (x y z:real)
  : Lemma (x *. (y -. z) == x *. y -. x *. z) = ()

let lemma_associative_real (a b c d e f:real)
  : Lemma ((a *. c -. b *. d) *. e -. (a *. d +. b *. c) *. f ==
           a *. (c *. e -. d *. f) -. b *. (c *. f +. d *. e)) =
  lemma_difference_product (a *. c) (b *. d) e;
  lemma_sum_product (a *. d) (b *. c) f;
  lemma_product_associative a c e;
  lemma_product_associative b d e;
  lemma_product_associative a d f;
  lemma_product_associative b c f;
  lemma_product_difference a (c *. e) (d *. f);
  lemma_product_sum b (c *. f) (d *. e)

let lemma_associative_imaginary (a b c d e f:real)
  : Lemma ((a *. c -. b *. d) *. f +. (a *. d +. b *. c) *. e ==
           a *. (c *. f +. d *. e) +. b *. (c *. e -. d *. f)) =
  lemma_difference_product (a *. c) (b *. d) f;
  lemma_sum_product (a *. d) (b *. c) e;
  lemma_product_associative a c f;
  lemma_product_associative b d f;
  lemma_product_associative a d e;
  lemma_product_associative b c e;
  lemma_product_sum a (c *. f) (d *. e);
  lemma_product_difference b (c *. e) (d *. f)

let lemma_distributive_real (a b c d e f:real)
  : Lemma (a *. (c +. e) -. b *. (d +. f) ==
           (a *. c -. b *. d) +. (a *. e -. b *. f)) =
  lemma_product_sum a c e;
  lemma_product_sum b d f

let lemma_distributive_imaginary (a b c d e f:real)
  : Lemma (a *. (d +. f) +. b *. (c +. e) ==
           (a *. d +. b *. c) +. (a *. f +. b *. e)) =
  lemma_product_sum a d f;
  lemma_product_sum b c e
#pop-options

let lemma_multiply_associative (z w u:number) =
  assert_norm (multiply (multiply z w) u ==
    { re = (z.re *. w.re -. z.im *. w.im) *. u.re -.
           (z.re *. w.im +. z.im *. w.re) *. u.im;
      im = (z.re *. w.re -. z.im *. w.im) *. u.im +.
           (z.re *. w.im +. z.im *. w.re) *. u.re });
  assert_norm (multiply z (multiply w u) ==
    { re = z.re *. (w.re *. u.re -. w.im *. u.im) -.
           z.im *. (w.re *. u.im +. w.im *. u.re);
      im = z.re *. (w.re *. u.im +. w.im *. u.re) +.
           z.im *. (w.re *. u.re -. w.im *. u.im) });
  lemma_associative_real z.re z.im w.re w.im u.re u.im;
  lemma_associative_imaginary z.re z.im w.re w.im u.re u.im

#push-options "--using_facts_from 'Prims FStar.Real'"
let lemma_distributive (z w u:number) =
  assert_norm (multiply z (add w u) ==
    { re = z.re *. (w.re +. u.re) -. z.im *. (w.im +. u.im);
      im = z.re *. (w.im +. u.im) +. z.im *. (w.re +. u.re) });
  assert_norm (add (multiply z w) (multiply z u) ==
    { re = (z.re *. w.re -. z.im *. w.im) +.
           (z.re *. u.re -. z.im *. u.im);
      im = (z.re *. w.im +. z.im *. w.re) +.
           (z.re *. u.im +. z.im *. u.re) });
  lemma_distributive_real z.re z.im w.re w.im u.re u.im;
  lemma_distributive_imaginary z.re z.im w.re w.im u.re u.im
#pop-options

let lemma_conjugate (z w:number) = ()

let lemma_norm (z:number) =
  assert (z.re *. z.re >=. 0.0R);
  assert (z.im *. z.im >=. 0.0R)

let lemma_norm_product (z:number) = ()
let lemma_embedding (x y:real) = ()
let lemma_extensional (z w:number) = ()
let lemma_multiply_components (z w:number) = ()
let lemma_divide_components (q:quotient) (z w:number) = ()

#push-options "--fuel 0 --ifuel 0"
let lemma_cancel_fraction (x d:real)
  : Lemma (requires ~(d == 0.0R)) (ensures (x /. d) *. d == x) = ()

let lemma_quotient_value (q:quotient) (x d:real)
  : Lemma (requires ~(d == 0.0R)) (ensures q.apply x d *. d == x) =
  lemma_cancel_fraction x d

#push-options "--using_facts_from 'Prims FStar.Real'"
let lemma_scale_difference (u v c d n:real)
  : Lemma ((u *. c -. v *. d) *. n ==
           (u *. n) *. c -. (v *. n) *. d) = ()

let lemma_scale_sum (u v c d n:real)
  : Lemma ((u *. d +. v *. c) *. n ==
           (u *. n) *. d +. (v *. n) *. c) = ()

let lemma_recompose_real_terms (a b c d:real)
  : Lemma ((a *. c +. b *. d) *. c -. (b *. c -. a *. d) *. d ==
           a *. (c *. c +. d *. d)) =
  lemma_sum_product (a *. c) (b *. d) c;
  lemma_difference_product (b *. c) (a *. d) d;
  lemma_product_associative a c c;
  lemma_product_associative b d c;
  lemma_product_associative b c d;
  lemma_product_associative a d d;
  lemma_product_sum a (c *. c) (d *. d)

let lemma_recompose_imaginary_terms (a b c d:real)
  : Lemma ((a *. c +. b *. d) *. d +. (b *. c -. a *. d) *. c ==
           b *. (c *. c +. d *. d)) =
  lemma_sum_product (a *. c) (b *. d) d;
  lemma_difference_product (b *. c) (a *. d) c;
  lemma_product_associative a c d;
  lemma_product_associative b d d;
  lemma_product_associative b c c;
  lemma_product_associative a d c;
  lemma_product_sum b (c *. c) (d *. d)

let lemma_cancel_product (x y n:real)
  : Lemma (requires ~(n == 0.0R) /\ x *. n == y *. n) (ensures x == y) = ()

let lemma_substitute_scaled_difference (u v c d n p q:real)
  : Lemma (requires u *. n == p /\ v *. n == q)
          (ensures (u *. c -. v *. d) *. n == p *. c -. q *. d) =
  lemma_scale_difference u v c d n

let lemma_substitute_scaled_sum (u v c d n p q:real)
  : Lemma (requires u *. n == p /\ v *. n == q)
          (ensures (u *. d +. v *. c) *. n == p *. d +. q *. c) =
  lemma_scale_sum u v c d n

let lemma_scale_transitive (x p a n m:real)
  : Lemma (requires x == p /\ p == a *. m /\ n == m)
          (ensures x == a *. n) = ()

let lemma_recompose (a b c d u v n:real)
  : Lemma (requires ~(n == 0.0R) /\ n == c *. c +. d *. d /\
                    u *. n == a *. c +. b *. d /\ v *. n == b *. c -. a *. d)
          (ensures u *. c -. v *. d == a /\ u *. d +. v *. c == b) =
  let p = a *. c +. b *. d in
  let q = b *. c -. a *. d in
  lemma_substitute_scaled_difference u v c d n p q;
  lemma_substitute_scaled_sum u v c d n p q;
  lemma_recompose_real_terms a b c d;
  lemma_recompose_imaginary_terms a b c d;
  lemma_scale_transitive ((u *. c -. v *. d) *. n) (p *. c -. q *. d)
    a n (c *. c +. d *. d);
  lemma_scale_transitive ((u *. d +. v *. c) *. n) (p *. d +. q *. c)
    b n (c *. c +. d *. d);
  lemma_cancel_product (u *. c -. v *. d) a n;
  lemma_cancel_product (u *. d +. v *. c) b n
#pop-options
let lemma_quotient (q:quotient) (z w:number) =
  lemma_norm w;
  let n = norm_squared w in
  let a = z.re *. w.re +. z.im *. w.im in
  let b = z.im *. w.re -. z.re *. w.im in
  assert_norm (norm_squared w == w.re *. w.re +. w.im *. w.im);
  lemma_quotient_value q a n;
  lemma_quotient_value q b n;
  lemma_divide_components q z w;
  let result = divide q z w in
  lemma_recompose z.re z.im w.re w.im result.re result.im n;
  lemma_multiply_components result w;
  lemma_extensional (multiply result w) z
#pop-options

let lemma_zero_divisor (q:quotient) (z:number) = ()
