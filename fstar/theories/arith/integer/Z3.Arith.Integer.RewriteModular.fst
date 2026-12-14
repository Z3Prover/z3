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
let lemma_sign (x d:int)
  : Lemma (requires d <> 0) (ensures x % (-d) == x % d) = ()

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
#pop-options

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
  AR.lemma_int_binary s bc model other [] (T.empty_environment (S.signature s))
    f a b (if product then A.Mul else A.Add)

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
  assert_norm (T.evaluate s bc model other a == T.evaluate_at s bc model other [] rho a);
  assert_norm (T.evaluate s bc model other b == T.evaluate_at s bc model other [] rho b)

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

let lemma_forward (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ forward a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  match a, b with
  | App _ [n; d], App _ [r; k] ->
    lemma_parts a n d;
    lemma_parts b r k;
    if n = r && AR.negated_operand d = Some k then
      lemma_negated_modulus s bc model other n d k
    else lemma_shift s bc model other n r d (synthesize n r d)
  | _, _ -> ()

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
    (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if forward a b then lemma_forward s bc model other a b
  else lemma_forward s bc model other b a
