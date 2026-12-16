module Z3.Complex

open FStar.Real

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

noeq type number = { re:real; im:real }

let zero : number = { re = 0.0R; im = 0.0R }
let one : number = { re = 1.0R; im = 0.0R }
let imaginary_unit : number = { re = 0.0R; im = 1.0R }
let embed (x:real) : number = { re = x; im = 0.0R }
let add (z w:number) : number = { re = z.re +. w.re; im = z.im +. w.im }
let negate (z:number) : number = { re = 0.0R -. z.re; im = 0.0R -. z.im }
let subtract (z w:number) : number = { re = z.re -. w.re; im = z.im -. w.im }
let multiply (z w:number) : number =
  { re = z.re *. w.re -. z.im *. w.im; im = z.re *. w.im +. z.im *. w.re }
let conjugate (z:number) : number = { re = z.re; im = 0.0R -. z.im }
let norm_squared (z:number) : real = z.re *. z.re +. z.im *. z.im

noeq type quotient = {
  apply: x:real -> y:real -> GTot (z:real{~(y == 0.0R) ==> z == x /. y});
}

val quotient_model (at_zero:real -> GTot real) : GTot quotient

let divide (q:quotient) (z w:number) : GTot number =
  let den = norm_squared w in
  { re = q.apply (z.re *. w.re +. z.im *. w.im) den;
    im = q.apply (z.im *. w.re -. z.re *. w.im) den }

val lemma_add_commutative (z w:number) : Lemma (add z w == add w z)
val lemma_add_associative (z w u:number) : Lemma (add (add z w) u == add z (add w u))
val lemma_multiply_commutative (z w:number) : Lemma (multiply z w == multiply w z)
val lemma_multiply_associative (z w u:number)
  : Lemma (multiply (multiply z w) u == multiply z (multiply w u))
val lemma_distributive (z w u:number)
  : Lemma (multiply z (add w u) == add (multiply z w) (multiply z u))
val lemma_conjugate (z w:number)
  : Lemma (conjugate (multiply z w) == multiply (conjugate z) (conjugate w))
val lemma_norm (z:number)
  : Lemma (norm_squared z >=. 0.0R /\ (norm_squared z == 0.0R <==> z == zero))
val lemma_norm_product (z:number)
  : Lemma (multiply z (conjugate z) == embed (norm_squared z))
val lemma_embedding (x y:real)
  : Lemma (add (embed x) (embed y) == embed (x +. y) /\
           multiply (embed x) (embed y) == embed (x *. y))
val lemma_extensional (z w:number)
  : Lemma (requires z.re == w.re /\ z.im == w.im) (ensures z == w)
val lemma_multiply_components (z w:number)
  : Lemma ((multiply z w).re == z.re *. w.re -. z.im *. w.im /\
           (multiply z w).im == z.re *. w.im +. z.im *. w.re)
val lemma_divide_components (q:quotient) (z w:number)
  : Lemma ((divide q z w).re == q.apply (z.re *. w.re +. z.im *. w.im) (norm_squared w) /\
           (divide q z w).im == q.apply (z.im *. w.re -. z.re *. w.im) (norm_squared w))
val lemma_quotient (q:quotient) (z w:number)
  : Lemma (requires ~(w == zero)) (ensures multiply (divide q z w) w == z)
val lemma_zero_divisor (q:quotient) (z:number)
  : Lemma (divide q z zero == { re = q.apply 0.0R 0.0R; im = q.apply 0.0R 0.0R })
