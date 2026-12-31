module Z3.Arith.Swine.Interpolation

(* Discrete, integer-only interpolation; verification status and commands
   are recorded in ZWINE_NFV_REPORT.md.
   No real-exponent convexity or analytic axiom is used. *)
module P = Z3.Arith.Swine.Power
#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

let slope (f:int -> Tot int) (x:int) : int = f (x+1) - f x

let convex (f:int -> Tot int) (low:int) : prop =
  forall (i j:int). low <= i /\ i <= j ==> slope f i <= slope f j

val sum_upper (f:int -> Tot int) (a b s:int)
  : Lemma
      (requires a <= b /\
        (forall (i:int). a <= i /\ i < b ==> slope f i <= s))
      (ensures f b - f a <= (b-a)*s)


val sum_lower (f:int -> Tot int) (a b s:int)
  : Lemma
      (requires a <= b /\
        (forall (i:int). a <= i /\ i < b ==> slope f i >= s))
      (ensures f b - f a >= (b-a)*s)


val secant_upper (f:int -> Tot int) (low a b x:int)
  : Lemma
      (requires convex f low /\ low <= a /\ a < b /\ a <= x /\ x <= b)
      (ensures (b-a)*f x <= (b-x)*f a + (x-a)*f b)

val unit_secant_lower (f:int -> Tot int) (low a x:int)
  : Lemma
      (requires convex f low /\ low <= a /\ low <= x)
      (ensures f x >= f a + slope f a * (x-a))

let base_slope (n:nat) (x:int) : int = P.power (x+1) n - P.power x n

val base_slope_monotone (n:nat) (x z:pos)
  : Lemma (requires x <= z)
          (ensures 0 <= base_slope n x /\ base_slope n x <= base_slope n z)


val base_convex (n:nat)
  : Lemma (convex (fun x -> P.power x n) 1)

let exponent_function (x:pos) (n:int) : int =
  P.power x (if n < 0 then 0 else n)

val exponent_slope_monotone (x:pos) (m n:nat)
  : Lemma (requires m <= n)
          (ensures slope (exponent_function x) m <= slope (exponent_function x) n)

val exponent_convex (x:pos)
  : Lemma (convex (exponent_function x) 0)

let width (a b:int) : int = if a = b then 1 else b-a

let numerator (x y a b c d:int) : int =
  let dx = width a b in
  let dy = width c d in
  let lower = dx * P.exp a c + (P.exp b c - P.exp a c)*(x-a) in
  let upper = dx * P.exp a d + (P.exp b d - P.exp a d)*(x-a) in
  dy*lower + (upper-lower)*(y-c)

let upper_clause (x y a b c d:int) : prop =
  (a <= x /\ x <= b /\ c <= y /\ y <= d) ==>
    width a b * width c d * P.exp x y <= numerator x y a b c d

(* Pure polynomial identities are checked without recursive-power terms
   or convexity quantifiers in the solver context. *)
val linear_identity (x a b f0 f1:int)
  : Lemma ((b-a)*f0 + (f1-f0)*(x-a) ==
           (b-x)*f0 + (x-a)*f1)

val weighted_identity (k u v f g:int)
  : Lemma (k*(u*f+v*g) == u*(k*f)+v*(k*g))

val bilinear_identity (x y a b c d f00 f01 f10 f11:int)
  : Lemma (
    (d-c)*((b-a)*f00+(f10-f00)*(x-a)) +
    (((b-a)*f01+(f11-f01)*(x-a)) -
     ((b-a)*f00+(f10-f00)*(x-a)))*(y-c)
    ==
    (b-x)*((d-y)*f00+(y-c)*f01) +
    (x-a)*((d-y)*f10+(y-c)*f11))

#push-options "--fuel 0"
val numerator_identity (x y a b c d:int)
  : Lemma (requires a < b /\ c < d)
          (ensures numerator x y a b c d ==
            (b-x)*((d-y)*P.exp a c+(y-c)*P.exp a d) +
            (x-a)*((d-y)*P.exp b c+(y-c)*P.exp b d))

#pop-options

val degenerate_y_numerator (x a b:int) (c:nat)
  : Lemma (requires a < b)
          (ensures numerator x c a b c c ==
            (b-x)*P.power a c+(x-a)*P.power b c)

val degenerate_x_numerator (y a c d:int)
  : Lemma (requires 0 <= c /\ c < d)
          (ensures numerator a y a a c d ==
            (d-y)*P.power a c+(y-c)*P.power a d)

val upper_sound (x y:int) (a b:pos) (c d:pos)
  : Lemma (requires a <= b /\ c <= d)
          (ensures upper_clause x y a b c d)

let lower_function (c t:nat) (x:int) : int =
  P.power x c * (1+t*(x-1))

val slope_polynomial (x t v w:int)
  : Lemma (w*(1+t*x)-v*(1+t*(x-1)) ==
           t*v+(1+t*x)*(w-v))

#push-options "--fuel 0"
val lower_function_slope (c t:nat) (x:int)
  : Lemma (slope (lower_function c t) x ==
           t*P.power x c+(1+t*x)*base_slope c x)

#pop-options

val lower_slope_monotone (c t:nat) (x z:pos)
  : Lemma (requires x <= z)
          (ensures slope (lower_function c t) x <=
                   slope (lower_function c t) z)

val lower_function_convex (c t:nat)
  : Lemma (convex (lower_function c t) 1)

val unit_polynomial (x a t v w:int)
  : Lemma (
    v+(w-v)*(x-a) +
    (a*v+((a+1)*w-a*v)*(x-a) - (v+(w-v)*(x-a)))*t
    ==
    v*(1+t*(a-1)) + (t*v+(1+t*a)*(w-v))*(x-a))

#push-options "--fuel 0"
val lower_numerator_identity (x y:int) (a c:pos)
  : Lemma (requires y >= c)
          (ensures numerator x y a (a+1) c (c+1) ==
            lower_function c (y-c) a +
            slope (lower_function c (y-c)) a * (x-a))

#pop-options

let lower_clause (x y a c:int) : prop =
  (x >= 1 /\ y >= c) ==>
    P.exp x y >= numerator x y a (a+1) c (c+1)

val lower_sound (x y:int) (a c:pos)
  : Lemma (lower_clause x y a c)
