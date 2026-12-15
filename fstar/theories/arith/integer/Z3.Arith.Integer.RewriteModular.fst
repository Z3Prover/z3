module Z3.Arith.Integer.RewriteModular

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module DV = Z3.Arith.Integer.DivisionSoundness
module I = Z3.Arith.Integer.Semantics
module M = FStar.Math.Lemmas
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

#push-options "--using_facts_from 'Prims' --fuel 0 --ifuel 0"
let lemma_positive_sign (x:int) (d:pos)
  : Lemma (x % (-d) == x % d) =
  M.lemma_div_mod x (-d);
  M.lemma_div_mod x d;
  M.lemma_mod_lt x d;
  assert (0 <= x % (-d) /\ x % (-d) < d);
  assert (x % (-d) == x % d + (-(x / (-d)) - x / d) * d);
  M.lt_multiple_is_equal (x % (-d)) (x % d) (-(x / (-d)) - x / d) d

let lemma_sign (x d:int)
  : Lemma (requires d <> 0) (ensures x % (-d) == x % d) =
  if d > 0 then lemma_positive_sign x d
  else lemma_positive_sign x (-d)

let lemma_multiple (x d c:int)
  : Lemma (requires d <> 0) (ensures (x + c * d) % d == x % d) =
  if d > 0 then M.lemma_mod_plus x c d
  else (
    M.lemma_mod_plus x (-c) (-d);
    lemma_sign x d;
    lemma_sign (x + c * d) d)

let lemma_shift_numeric (n r d q:int)
  : Lemma (requires n == r + d * q)
          (ensures (if d = 0 then n == r else n % d == r % d)) =
  if d = 0 then () else lemma_multiple r d q

let lemma_sum_left (x y d:int)
  : Lemma (requires d <> 0) (ensures (x + y) % d == (x % d + y) % d) =
  if d > 0 then M.lemma_mod_plus_distr_l x y d
  else (
    M.lemma_mod_plus_distr_l x y (-d);
    lemma_sign x d;
    lemma_sign (x + y) d;
    lemma_sign (x % d + y) d)

let lemma_product_left (x y d:int)
  : Lemma (requires d <> 0) (ensures (x * y) % d == ((x % d) * y) % d) =
  if d > 0 then M.lemma_mod_mul_distr_l x y d
  else (
    M.lemma_mod_mul_distr_l x y (-d);
    lemma_sign x d;
    lemma_sign (x * y) d;
    lemma_sign ((x % d) * y) d)

let lemma_strip_numeric (x y d:int)
  : Lemma (requires d <> 0)
          (ensures (x % d + y) % d == (x + y) % d /\
                   (y + x % d) % d == (y + x) % d /\
                   ((x % d) * y) % d == (x * y) % d /\
                   (y * (x % d)) % d == (y * x) % d) =
  lemma_sum_left x y d;
  lemma_product_left x y d

let lemma_strip_values (multiply right:bool) (x y u v d a b:int)
  : Lemma (requires d <> 0 /\
             a == (if multiply then x * y else x + y) /\
             b == (if multiply then u * v else u + v) /\
             (if right then x == u /\ y == v % d else x == u % d /\ y == v))
          (ensures a % d == b % d) =
  if right then lemma_strip_numeric v u d
  else lemma_strip_numeric u v d

let lemma_reconstruct (x d q r c:int)
  : Lemma (requires x == d * q + r)
          (ensures c * x == c * r + q * (c * d)) = ()

let lemma_positive_scale (x:int) (c d:pos)
  : Lemma ((c * x) % (c * d) == c * (x % d)) =
  let r = x % d in
  M.lemma_div_mod x d;
  M.lemma_mod_lt x d;
  M.lemma_mult_le_left c 0 r;
  M.lemma_mult_lt_left c r d;
  M.lemma_mult_lt_left c 0 d;
  M.small_mod (c * r) (c * d);
  M.lemma_mod_plus (c * r) (x / d) (c * d);
  lemma_reconstruct x d (x / d) r c

let lemma_scale (x:int) (c:pos) (d:int{d <> 0})
  : Lemma ((c * x) % (c * d) == c * (x % d)) =
  if d > 0 then lemma_positive_scale x c d
  else (
    lemma_positive_scale x c (-d);
    M.lemma_mult_lt_left c d 0;
    lemma_sign x d;
    lemma_sign (c * x) (c * d))

let lemma_scale_nonzero (c:pos) (e:int{e <> 0}) (d:int{d == c * e})
  : Lemma (d <> 0) =
  if e > 0 then M.lemma_mult_lt_left c 0 e
  else M.lemma_mult_lt_left c e 0

let lemma_scale_values (cv kv dv ev c k d e x y n inner a b:int)
  : Lemma (requires cv > 0 /\ ev <> 0 /\ kv == cv /\ dv == cv * ev /\
                    c == cv /\ k == kv /\ d == dv /\ e == ev /\ x == y /\
                    n == c * x /\ inner == y % e /\ a == n % d /\ b == k * inner)
          (ensures a == b) =
  lemma_scale x cv ev

let lemma_inverse_reconstruct (x u v w:int) (k:pos)
  : Lemma (requires u * v == 1 + k * w)
          (ensures (u * x) * v == x + (w * x) * k) = ()

let lemma_inverse_value (x u v w:int) (k:pos)
  : Lemma (requires u * v == 1 + k * w)
          (ensures ((u * x) * v) % k == x % k) =
  lemma_inverse_reconstruct x u v w k;
  M.lemma_mod_plus x (w * x) k

let lemma_inverse_cancel (x y u v w:int) (k:pos)
  : Lemma (requires u * v == 1 + k * w)
          (ensures ((u * x) % k == (u * y) % k <==> x % k == y % k)) =
  M.lemma_mod_mul_distr_l x u k;
  M.lemma_mod_mul_distr_l y u k;
  M.lemma_mod_mul_distr_l (u * x) v k;
  M.lemma_mod_mul_distr_l (u * y) v k;
  lemma_inverse_value x u v w k;
  lemma_inverse_value y u v w k

let lemma_positive_inverse (x y b c u v w q r:int) (k:pos)
  : Lemma (requires u * v == 1 + k * w /\
                    x == u * y + k * q /\ b == u * c + k * r /\
                    0 <= b /\ b < k /\ 0 <= c /\ c < k)
          (ensures (x % k == b <==> y % k == c)) =
  M.lemma_mod_plus (u * y) q k;
  M.lemma_mod_plus (u * c) r k;
  M.small_mod b k;
  M.small_mod c k;
  lemma_inverse_cancel y c u v w k

let lemma_inverse_parameters (u v c t k:int)
  : Lemma (requires k <> 0 /\ (u * v - 1) % (if k > 0 then k else -k) == 0 /\ (c - u * t) % k == 0)
          (ensures u * v == 1 + (if k > 0 then k else -k) * ((u * v - 1) / (if k > 0 then k else -k)) /\
                   c == u * t + k * ((c - u * t) / k)) =
  M.lemma_div_mod (u * v - 1) (if k > 0 then k else -k);
  M.lemma_div_mod (c - u * t) k

let lemma_inverse_numeric (x y b c u v w q r k:int)
  : Lemma (requires k <> 0 /\ u * v == 1 + (if k > 0 then k else -k) * w /\
                    x == u * y + k * q /\ b == u * c + k * r /\
                    0 <= b /\ b < (if k > 0 then k else -k) /\
                    0 <= c /\ c < (if k > 0 then k else -k))
          (ensures (x % k == b <==> y % k == c)) =
  if k > 0 then lemma_positive_inverse x y b c u v w q r k
  else (
    lemma_sign x k;
    lemma_sign y k;
    lemma_positive_inverse x y b c u v w (-q) (-r) (-k))
#pop-options

let lemma_pair (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (f:func_decl) (a b:expr) (product:bool)
  : Lemma (requires D.scoped [] (App f [a; b]) /\
                    I.classify f == I.Calculate (if product then A.Mul else A.Add))
          (ensures D.scoped [] a /\ D.scoped [] b /\
                   get_sort a == A.int_s /\ get_sort b == A.int_s /\
                   AR.integer s bc model other [] (T.empty_environment (S.signature s)) (App f [a; b]) ==
                     (if product
                      then AR.integer s bc model other [] (T.empty_environment (S.signature s)) a *
                           AR.integer s bc model other [] (T.empty_environment (S.signature s)) b
                      else AR.integer s bc model other [] (T.empty_environment (S.signature s)) a +
                           AR.integer s bc model other [] (T.empty_environment (S.signature s)) b)) =
  AR.lemma_int_binary s bc model other [] (T.empty_environment (S.signature s))
    f a b (if product then A.Mul else A.Add)

let lemma_binary (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (product:bool)
    (a:expr{D.scoped [] a /\ get_sort a == A.int_s})
    (b:expr{D.scoped [] b /\ get_sort b == A.int_s})
  : Lemma (D.scoped [] (binary product a b) /\ get_sort (binary product a b) == A.int_s /\
           AR.integer s bc model other [] (T.empty_environment (S.signature s)) (binary product a b) ==
             (if product
              then AR.integer s bc model other [] (T.empty_environment (S.signature s)) a *
                   AR.integer s bc model other [] (T.empty_environment (S.signature s)) b
              else AR.integer s bc model other [] (T.empty_environment (S.signature s)) a +
                   AR.integer s bc model other [] (T.empty_environment (S.signature s)) b)) =
  let f = binary_decl product in
  if product then
    assert_norm (I.classify (binary_decl true) == I.Calculate A.Mul)
  else assert_norm (I.classify (binary_decl false) == I.Calculate A.Add);
  assert_norm (D.scoped [] (binary product a b));
  lemma_pair s bc model other f a b product

let lemma_closed (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (e:expr{D.scoped [] e})
  : Lemma (T.evaluate s bc model other e ==
           T.evaluate_at s bc model other [] (T.empty_environment (S.signature s)) e) = ()

let lemma_equal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a:expr{D.scoped [] a /\ get_sort a == A.int_s})
    (b:expr{D.scoped [] b /\ get_sort b == A.int_s})
  : Lemma (requires
             AR.integer s bc model other [] (T.empty_environment (S.signature s)) a ==
             AR.integer s bc model other [] (T.empty_environment (S.signature s)) b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  AR.lemma_integer_equality s bc model other [] rho a b;
  lemma_closed s bc model other a;
  lemma_closed s bc model other b

let lemma_shift (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (n:expr{D.scoped [] n /\ get_sort n == A.int_s})
    (r:expr{D.scoped [] r /\ get_sort r == A.int_s})
    (d:expr{D.scoped [] d /\ get_sort d == A.int_s})
    (q:expr{D.scoped [] q /\ get_sort q == A.int_s})
  : Lemma (requires DV.division_laws s bc model other /\
                    D.scoped [] (App DV.remainder_decl [n; d]) /\
                    D.scoped [] (App DV.remainder_decl [r; d]) /\
                    AR.arithmetic_equivalent n (witness_rhs r d q))
          (ensures T.evaluate s bc model other (App DV.remainder_decl [n; d]) ==
                   T.evaluate s bc model other (App DV.remainder_decl [r; d])) =
  let rho = T.empty_environment (S.signature s) in
  let f = DV.remainder_decl in
  let nn = AR.integer s bc model other [] rho n in
  let nr = AR.integer s bc model other [] rho r in
  let nd = AR.integer s bc model other [] rho d in
  let nq = AR.integer s bc model other [] rho q in
  lemma_binary s bc model other true d q;
  lemma_binary s bc model other false r (binary true d q);
  AR.lemma_arithmetic_equivalent s bc model other [] rho n (witness_rhs r d q);
  AR.lemma_integer_equality s bc model other [] rho n (witness_rhs r d q);
  assert (nn == nr + nd * nq);
  lemma_shift_numeric nn nr nd nq;
  if nd = 0 then (
    lemma_equal s bc model other n r;
    DV.lemma_binary_congruence s bc model other f n d r d)
  else (
    DV.lemma_remainder_at s bc model other [] rho f n d;
    DV.lemma_remainder_at s bc model other [] rho f r d;
    lemma_equal s bc model other
      (App f [n; d]) (App f [r; d]))

let lemma_negated_modulus (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (n:expr{D.scoped [] n /\ get_sort n == A.int_s})
    (d:expr{D.scoped [] d /\ get_sort d == A.int_s})
    (k:expr{D.scoped [] k /\ get_sort k == A.int_s})
  : Lemma (requires DV.division_laws s bc model other /\
                    D.scoped [] (App DV.remainder_decl [n; d]) /\
                    D.scoped [] (App DV.remainder_decl [n; k]) /\
                    AR.negated_operand d == Some k)
          (ensures T.evaluate s bc model other (App DV.remainder_decl [n; d]) ==
                   T.evaluate s bc model other (App DV.remainder_decl [n; k])) =
  let rho = T.empty_environment (S.signature s) in
  let f = DV.remainder_decl in
  let nn = AR.integer s bc model other [] rho n in
  let nk = AR.integer s bc model other [] rho k in
  AR.lemma_negated_operand s bc model other [] rho d k;
  if nk = 0 then (
    lemma_equal s bc model other d k;
    DV.lemma_binary_congruence s bc model other f n d n k)
  else (
    DV.lemma_remainder_at s bc model other [] rho f n d;
    DV.lemma_remainder_at s bc model other [] rho f n k;
    lemma_sign nn nk;
    lemma_equal s bc model other
      (App f [n; d]) (App f [n; k]))

let lemma_parts (e n d:expr)
  : Lemma (requires D.scoped [] e /\ parts e == Some (n, d))
          (ensures e == App DV.remainder_decl [n; d] /\
                   D.scoped [] n /\ D.scoped [] d /\
                   get_sort n == A.int_s /\ get_sort d == A.int_s) =
  match e with
  | App _ [x; y] ->
    assert (D.scoped_args [] [x; y]);
    assert (D.scoped_args [] [y]);
    assert (D.scoped [] y)
  | _ -> ()

let lemma_normalize (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ normalize a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  match a, b with
  | App _ [n; d], App _ [r; k] ->
    lemma_parts a n d;
    lemma_parts b r k;
    if n = r && AR.negated_operand d = Some k then
      lemma_negated_modulus s bc model other n d k
    else lemma_shift s bc model other n r d (synthesize n r d)
  | _, _ -> ()

let lemma_unmod (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (k:int{k <> 0})
    (e:expr{D.scoped [] e /\ get_sort e == A.int_s})
    (out:expr{D.scoped [] out /\ get_sort out == A.int_s})
  : Lemma (requires DV.division_laws s bc model other /\ unmod k e out)
          (ensures AR.integer s bc model other [] (T.empty_environment (S.signature s)) e ==
                   AR.integer s bc model other [] (T.empty_environment (S.signature s)) out % k) =
  let rho = T.empty_environment (S.signature s) in
  match e with
  | App f [x; d] ->
    DV.lemma_remainder_at s bc model other [] rho f x d;
    AR.lemma_int_numeral s bc model other [] rho k d
  | _ -> ()

let lemma_stripped (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ stripped a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  match a, b with
  | App f [n; d], App g [r; k] ->
    lemma_parts a n d;
    lemma_parts b r k;
    (match A.numeral d, n, r with
     | Some (modulus, _), App nf [x; y], App nr [u; v] ->
       let product = I.classify nf = I.Calculate A.Mul in
       lemma_pair s bc model other nf x y product;
       lemma_pair s bc model other nr u v product;
       AR.lemma_int_numeral s bc model other [] rho modulus d;
       DV.lemma_remainder_at s bc model other [] rho f n d;
       DV.lemma_remainder_at s bc model other [] rho g r k;
       let vn = AR.integer s bc model other [] rho n in
       let vr = AR.integer s bc model other [] rho r in
       let va = AR.integer s bc model other [] rho a in
       let vb = AR.integer s bc model other [] rho b in
       assert (va == vn % modulus);
       assert (vb == vr % modulus);
       if unmod modulus x u && y = v then (
         lemma_unmod s bc model other modulus x u;
         lemma_strip_values product false
           (AR.integer s bc model other [] rho x) (AR.integer s bc model other [] rho y)
           (AR.integer s bc model other [] rho u) (AR.integer s bc model other [] rho v)
           modulus vn vr)
       else (
         lemma_unmod s bc model other modulus y v;
         lemma_strip_values product true
           (AR.integer s bc model other [] rho x) (AR.integer s bc model other [] rho y)
           (AR.integer s bc model other [] rho u) (AR.integer s bc model other [] rho v)
           modulus vn vr);
       assert (va == vb);
       lemma_equal s bc model other a b
     | _, _, _ -> ())
  | _, _ -> ()

let lemma_scaled_parameters (g h:func_decl) (c x d k y e:expr) (cv kv dv ev:int)
  : Lemma (requires
             scaled (App DV.remainder_decl [App g [c; x]; d])
               (App h [k; App DV.remainder_decl [y; e]]) /\
             A.numeral c == Some (cv, 1) /\ A.numeral k == Some (kv, 1) /\
             A.numeral d == Some (dv, 1) /\ A.numeral e == Some (ev, 1))
          (ensures cv > 0 /\ ev <> 0 /\ kv == cv /\ dv == cv * ev) = ()

let lemma_remainder_value (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (f:func_decl) (n d:expr)
  : Lemma (requires DV.division_laws s bc model other /\
                    D.scoped [] (App f [n; d]) /\ DV.classify f == DV.Remainder /\
                    AR.integer s bc model other [] (T.empty_environment (S.signature s)) d <> 0)
          (ensures AR.integer s bc model other [] (T.empty_environment (S.signature s)) (App f [n; d]) ==
                   AR.integer s bc model other [] (T.empty_environment (S.signature s)) n %
                   AR.integer s bc model other [] (T.empty_environment (S.signature s)) d) =
  DV.lemma_remainder_at s bc model other [] (T.empty_environment (S.signature s)) f n d

#push-options "--fuel 1 --ifuel 0"
let lemma_scaled (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ scaled a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  match a, b with
  | App f [App g [c; x]; d], App h [k; App i [y; e]] ->
    assert (a == App f [App g [c; x]; d]);
    assert (b == App h [k; App i [y; e]]);
    (match A.numeral c, A.numeral k, A.numeral d, A.numeral e with
     | Some (coefficient, _), Some (factor, _), Some (modulus, _), Some (divisor, _) ->
       lemma_scaled_parameters g h c x d k y e coefficient factor modulus divisor;
       lemma_scale_nonzero coefficient divisor modulus;
       DV.lemma_remainder_at s bc model other [] rho f (App g [c; x]) d;
       lemma_pair s bc model other g c x true;
       lemma_pair s bc model other h k (App i [y; e]) true;
       DV.lemma_remainder_at s bc model other [] rho i y e;
       AR.lemma_int_numeral s bc model other [] rho coefficient c;
       AR.lemma_int_numeral s bc model other [] rho factor k;
       AR.lemma_int_numeral s bc model other [] rho modulus d;
       AR.lemma_int_numeral s bc model other [] rho divisor e;
       lemma_remainder_value s bc model other f (App g [c; x]) d;
       lemma_remainder_value s bc model other i y e;
       lemma_pair s bc model other h k (App i [y; e]) true;
       assert (AR.integer s bc model other [] rho (App h [k; App i [y; e]]) ==
               AR.integer s bc model other [] rho k *
               AR.integer s bc model other [] rho (App i [y; e]))
         by (FStar.Tactics.V2.smt_sync' 0 0);
       lemma_scale_values coefficient factor modulus divisor
         (AR.integer s bc model other [] rho c) (AR.integer s bc model other [] rho k)
         (AR.integer s bc model other [] rho d) (AR.integer s bc model other [] rho e)
         (AR.integer s bc model other [] rho x) (AR.integer s bc model other [] rho y)
         (AR.integer s bc model other [] rho (App g [c; x]))
         (AR.integer s bc model other [] rho (App i [y; e]))
         (AR.integer s bc model other [] rho (App f [App g [c; x]; d]))
         (AR.integer s bc model other [] rho (App h [k; App i [y; e]]));
       lemma_equal s bc model other
         (App f [App g [c; x]; d]) (App h [k; App i [y; e]])
     | _, _, _, _ -> ())
  | _, _ -> ()
#pop-options

let lemma_choice_scope (c y z:expr)
  : Lemma (requires D.scoped [] (choose c y z))
          (ensures D.scoped [] c /\ D.scoped [] y /\ D.scoped [] z /\
                   get_sort c == bool_sort /\ get_sort y == A.int_s /\ get_sort z == A.int_s) =
  assert (D.scoped_args [] [c; y; z]);
  assert (D.scoped_args [] [y; z]);
  assert (D.scoped_args [] [z]);
  assert (sorts_match [c; y; z] [bool_sort; A.int_s; A.int_s]);
  assert (sorts_match [y; z] [A.int_s; A.int_s]);
  assert (sorts_match [z] [A.int_s])

let lemma_conditional (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (x:expr{D.scoped [] x /\ get_sort x == A.int_s})
    (c:expr{D.scoped [] c /\ get_sort c == bool_sort})
    (y:expr{D.scoped [] y /\ get_sort y == A.int_s})
    (z:expr{D.scoped [] z /\ get_sort z == A.int_s})
  : Lemma (requires D.scoped [] (App DV.remainder_decl [x; choose c y z]) /\
                    D.scoped [] (conditional_target x c y z) /\ D.scoped [] (choose c y z) /\
                    D.scoped [] (App DV.remainder_decl [x; y]) /\
                    D.scoped [] (App DV.remainder_decl [x; z]))
          (ensures T.evaluate s bc model other (App DV.remainder_decl [x; choose c y z]) ==
                   T.evaluate s bc model other (conditional_target x c y z)) =
  let rho = T.empty_environment (S.signature s) in
  let f = DV.remainder_decl in
  let ite = T.ite_decl A.int_s in
  let left = App f [x; y] in
  let right = App f [x; z] in
  assert_norm (T.classify (T.ite_decl A.int_s) == T.Choice A.int_s);
  assert_norm (DV.classify DV.remainder_decl == DV.Remainder);
  T.lemma_choice_at s bc model other [] rho ite c y z;
  T.lemma_choice_at s bc model other [] rho ite c left right;
  lemma_closed s bc model other (choose c y z);
  lemma_closed s bc model other y;
  lemma_closed s bc model other z;
  lemma_closed s bc model other left;
  lemma_closed s bc model other right;
  lemma_closed s bc model other (conditional_target x c y z);
  if T.truth_at s bc model other [] rho c then
    DV.lemma_binary_congruence s bc model other f x (choose c y z) x y
  else DV.lemma_binary_congruence s bc model other f x (choose c y z) x z

let lemma_distributed (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ distributed a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  match a with
  | App _ [x; App _ [c; y; z]] ->
    lemma_parts a x (choose c y z);
    lemma_choice_scope c y z;
    lemma_choice_scope c (App DV.remainder_decl [x; y]) (App DV.remainder_decl [x; z]);
    lemma_conditional s bc model other x c y z
  | _ -> ()

let lemma_predicate (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (e n d:expr) (k c:int)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] e /\ k <> 0 /\
                    predicate_parts e == Some (n, d, k, c))
          (ensures D.scoped [] n /\ D.scoped [] d /\ get_sort n == A.int_s /\
                   get_sort d == A.int_s /\ get_sort e == bool_sort /\
                   A.numeral d == Some (k, 1) /\
                   (T.truth s bc model other e <==>
                    AR.integer s bc model other [] (T.empty_environment (S.signature s)) n % k == c)) =
  let rho = T.empty_environment (S.signature s) in
  match A.comparison e with
  | Some (A.Eq, modulo, target) ->
    (match modulo with
     | App f [x; y] ->
       AR.lemma_int_comparison s bc model other [] rho e A.Eq modulo target;
       lemma_parts modulo n d;
       AR.lemma_int_numeral s bc model other [] rho k d;
       AR.lemma_int_numeral s bc model other [] rho c target;
       DV.lemma_remainder_at s bc model other [] rho f x y
     | _ -> ())
  | _ -> ()

let lemma_multiple_values (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (n:expr{D.scoped [] n /\ get_sort n == A.int_s})
    (r:expr{D.scoped [] r /\ get_sort r == A.int_s})
    (d:expr{D.scoped [] d /\ get_sort d == A.int_s})
  : Lemma (requires multiple n r d)
          (ensures AR.integer s bc model other [] (T.empty_environment (S.signature s)) n ==
                   AR.integer s bc model other [] (T.empty_environment (S.signature s)) r +
                   AR.integer s bc model other [] (T.empty_environment (S.signature s)) d *
                   AR.integer s bc model other [] (T.empty_environment (S.signature s)) (synthesize n r d)) =
  let rho = T.empty_environment (S.signature s) in
  let q = synthesize n r d in
  lemma_binary s bc model other true d q;
  lemma_binary s bc model other false r (binary true d q);
  AR.lemma_arithmetic_equivalent s bc model other [] rho n (witness_rhs r d q);
  AR.lemma_integer_equality s bc model other [] rho n (witness_rhs r d q)

let lemma_inverted_parameters (a b n d r e:expr) (k c j t:int)
  : Lemma (requires inverted a b /\ predicate_parts a == Some (n, d, k, c) /\
                    predicate_parts b == Some (r, e, j, t))
          (ensures
            k <> 0 /\ j == k /\ e == d /\
            0 <= c /\ c < magnitude k /\ 0 <= t /\ t < magnitude k /\
            (let u = multiplier n r in
             let v, _ = bezout u (magnitude k) in
             (u * v - 1) % magnitude k == 0 /\ (c - u * t) % k == 0 /\
             multiple n (binary true (literal u) r) d)) = ()

let lemma_inverted (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ inverted a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  match predicate_parts a, predicate_parts b with
  | Some (n, d, k, c), Some (r, e, j, t) ->
    let u = multiplier n r in
    let v, _ = bezout u (magnitude k) in
    let scaled = binary true (literal u) r in
    let q = synthesize n scaled d in
    lemma_inverted_parameters a b n d r e k c j t;
    assert_norm (magnitude k == (if k > 0 then k else -k));
    lemma_inverse_parameters u v c t k;
    lemma_predicate s bc model other a n d k c;
    lemma_predicate s bc model other b r e j t;
    AR.lemma_int_numeral s bc model other [] rho k d;
    assert_norm (D.scoped [] (literal u));
    assert_norm (AR.int_numeral u (literal u));
    AR.lemma_int_numeral s bc model other [] rho u (literal u);
    lemma_binary s bc model other true (literal u) r;
    lemma_multiple_values s bc model other n scaled d;
    assert (AR.integer s bc model other [] rho n ==
            u * AR.integer s bc model other [] rho r +
            k * AR.integer s bc model other [] rho q)
      by (FStar.Tactics.V2.smt_sync' 0 0);
    lemma_inverse_numeric
      (AR.integer s bc model other [] rho n) (AR.integer s bc model other [] rho r)
      c t u v ((u * v - 1) / magnitude k)
      (AR.integer s bc model other [] rho q) ((c - u * t) / k) k;
    T.lemma_boolean_equality_at s bc model other [] rho a b;
    T.lemma_equality_at s bc model other [] rho a b
  | _, _ -> ()

let lemma_forward (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ forward a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if normalize a b then lemma_normalize s bc model other a b
  else if stripped a b then lemma_stripped s bc model other a b
  else if scaled a b then lemma_scaled s bc model other a b
  else if distributed a b then lemma_distributed s bc model other a b
  else lemma_inverted s bc model other a b

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if forward a b then lemma_forward s bc model other a b
  else lemma_forward s bc model other b a
