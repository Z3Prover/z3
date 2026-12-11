module Z3.Arith.Real.Power.Graphs

open FStar.Real
module R = Z3.Arith.Real.Power
module A = FStar.Math.Pow
module N = Z3.Arith.Rewriter.Power

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

(* Purification is a UNIQUE graph, not just an equation. An even root of a
   negative real is the designated zero value, not an unconstrained symbol.
   The even nonnegative branch also requires k >= 0. *)
let root_graph (x:real) (n:pos) (k:real) : prop =
  if n % 2 <> 0 then N.ipow k n == x
  else if x >=. zero then N.ipow k n == x /\ k >=. zero
  else k == zero

let root (x:real) (n:pos) : GTot real =
  if x == zero then zero
  else if x >. zero then A.pow x (one /. of_int n)
  else if n % 2 = 0 then zero
  else zero -. A.pow (zero -. x) (one /. of_int n)

val root_satisfies (x:real) (n:pos)
  : Lemma (root_graph x n (root x n))

val root_is_total_power (c:R.classifier) (x:real) (n:pos)
  : Lemma (root x n == R.power c x (one /. of_int n))

val natural_nonnegative (x:real{x >=. zero}) (n:nat)
  : Lemma (ensures N.ipow x n >=. zero)

val natural_strict (x z:real) (n:pos)
  : Lemma (requires zero <=. x /\ x <. z)
          (ensures N.ipow x n <. N.ipow z n)


val nonnegative_injective (u v:real) (n:pos)
  : Lemma (requires u >=. zero /\ v >=. zero /\ N.ipow u n == N.ipow v n)
          (ensures u == v)

val odd_injective (u v:real) (n:pos{n%2 <> 0})
  : Lemma (requires N.ipow u n == N.ipow v n)
          (ensures u == v)

val root_unique (x:real) (n:pos) (u v:real)
  : Lemma (requires root_graph x n u /\ root_graph x n v)
          (ensures u == v)

val purification_exact (x:real) (n:pos) (k:real)
  : Lemma (root_graph x n k <==> k == root x n)

let rational_graph (x p:real) (m q:pos) : prop =
  if q%2 <> 0 then N.ipow p q == N.ipow x m
  else if x >=. zero then N.ipow p q == N.ipow x m /\ p >=. zero
  else p == zero

val shared_rational_graph (c:R.classifier) (x:real)
    (r:R.fraction{r.numerator > 0})
  : Lemma (rational_graph x (R.power c x (R.value r))
                     r.numerator r.denominator)

val rational_graph_unique (x u v:real) (m q:pos)
  : Lemma (requires rational_graph x u m q /\ rational_graph x v m q)
          (ensures u == v)

val exact_rational_refinement (c:R.classifier) (x:real)
    (r:R.fraction{r.numerator > 0}) (candidate:real)
  : Lemma (requires rational_graph x candidate r.numerator r.denominator)
          (ensures candidate == R.power c x (R.value r))

val shared_bounds (c:R.classifier) (x y p:real)
  : Lemma (requires p == R.power c x y)
          (ensures
            (y == zero ==> p == one) /\
            (x == zero /\ y =!= zero ==> p == zero) /\
            (x == one ==> p == one) /\
            (x >. zero ==> p >. zero))

val exact_refinement (c:R.classifier) (a b expected x y p:real)
  : Lemma (requires expected == R.power c a b /\
                    (x == a /\ y == b ==> p == expected))
          (ensures x == a /\ y == b ==> p == R.power c x y)

val exclude_mismatch (c:R.classifier) (a b expected candidate:real)
  : Lemma (requires expected == R.power c a b /\ candidate =!= expected)
          (ensures ~(candidate == R.power c a b))

val negative_domain_guard (c:R.classifier) (b x y:real)
  : Lemma (requires R.outside_negative_domain c b)
          (ensures x <. zero /\ y == b ==> R.power c x y == zero)

val negative_domain_lemma (c:R.classifier) (b:real)
  : Lemma (requires R.outside_negative_domain c b)
          (ensures forall (x:real). forall (y:real).
            x <. zero /\ y == b ==> R.power c x y == zero)

val negative_domain_refinement (c:R.classifier) (b x y p:real)
  : Lemma (requires R.outside_negative_domain c b /\
                    (x <. zero /\ y == b ==> p == zero))
          (ensures x <. zero /\ y == b ==> p == R.power c x y)

val negative_domain_excludes_mismatch (c:R.classifier)
    (b:real) (x:real{x <. zero}) (candidate:real)
  : Lemma (requires R.outside_negative_domain c b /\ candidate =!= zero)
          (ensures candidate =!= R.power c x b)

let isolates_value (guard:real -> prop) (b:real) : prop =
  guard b /\ (forall (z:real). guard z ==> z == b)

val isolation_guard_equivalent (guard:real -> prop) (b y:real)
  : Lemma (requires isolates_value guard b)
          (ensures guard y <==> y == b)

val negative_domain_isolation_guard (c:R.classifier) (guard:real -> prop)
    (b x y:real)
  : Lemma (requires isolates_value guard b /\ R.outside_negative_domain c b)
          (ensures x <. zero /\ guard y ==> R.power c x y == zero)

val isolation_guard_refinement (c:R.classifier) (guard:real -> prop)
    (b x y p:real)
  : Lemma (requires
             isolates_value guard b /\ R.outside_negative_domain c b /\
             (x <. zero /\ guard y ==> p == zero))
          (ensures x <. zero /\ guard y ==> p == R.power c x y)

val exact_root_refinement (x:real) (n:pos) (candidate:real)
  : Lemma (requires root_graph x n candidate)
          (ensures candidate == root x n)
