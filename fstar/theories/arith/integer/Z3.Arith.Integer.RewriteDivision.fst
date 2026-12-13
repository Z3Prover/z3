module Z3.Arith.Integer.RewriteDivision

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Soundness
module D = Z3.Ast.Scope
module DV = Z3.Arith.Integer.DivisionSoundness
module M = FStar.Math.Lemmas
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

#push-options "--using_facts_from 'Prims' --fuel 0 --ifuel 0"
let lemma_unit_quotient (x k q:int)
  : Lemma (requires (k = 1 || k = -1) /\ q == x / k)
          (ensures q == (if k = 1 then x else -x)) = ()

let lemma_unit_remainder (x k r:int)
  : Lemma (requires (k = 1 || k = -1) /\ r == x % k)
          (ensures r == 0) = ()
#pop-options

#push-options "--using_facts_from 'Prims FStar.Math.Lemmas' --fuel 0 --ifuel 0"
let lemma_modulo_idempotent (x k r:int)
  : Lemma (requires k <> 0 /\ r == x % k)
          (ensures r % k == r) =
  if k > 0 then M.lemma_mod_mod r x k
  else (
    assert (x % k == x % (-k));
    assert (r % k == r % (-k));
    M.lemma_mod_mod r x (-k))
#pop-options

let lemma_leaf (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
               (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ leaf a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  let rho = T.empty_environment (S.signature s) in
  let na = AR.integer s bc model other [] rho a in
  let nb = AR.integer s bc model other [] rho b in
  let reflect ()
    : Lemma (requires na == nb)
            (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
    AR.lemma_integer_equality s bc model other [] rho a b in
  match a with
  | App f [x; d] ->
    let k, _ = Some?.v (A.numeral d) in
    let nx = AR.integer s bc model other [] rho x in
    assert (A.numeral d == Some (k, 1));
    assert (k <> 0);
    if DV.classify f = DV.Quotient then (
      DV.lemma_quotient_at s bc model other [] rho f x d;
      AR.lemma_int_numeral s bc model other [] rho k d;
      assert (na == nx / k);
      match A.numeral x with
      | Some (n, 1) ->
        AR.lemma_int_numeral s bc model other [] rho n x;
        AR.lemma_int_numeral s bc model other [] rho (n / k) b;
        reflect ()
      | _ ->
        assert (k = 1 || k = -1);
        lemma_unit_quotient nx k na;
        if k = 1 then (
          AR.lemma_equivalent s bc model other [] rho x b;
          AR.lemma_integer_equality s bc model other [] rho x b;
          assert (nx == nb);
          reflect ())
        else (
          AR.lemma_negated_operand s bc model other [] rho b x;
          reflect ()))
    else (
      DV.lemma_remainder_at s bc model other [] rho f x d;
      AR.lemma_int_numeral s bc model other [] rho k d;
      assert (na == nx % k);
      if k = 1 || k = -1 then (
        AR.lemma_int_numeral s bc model other [] rho 0 b;
        lemma_unit_remainder nx k na;
        reflect ())
      else match A.numeral x with
      | Some (n, 1) ->
        AR.lemma_int_numeral s bc model other [] rho n x;
        AR.lemma_int_numeral s bc model other [] rho (n % k) b;
        reflect ()
      | _ ->
        match x with
        | App g [y; inner] ->
          AR.lemma_int_numeral s bc model other [] rho k inner;
          DV.lemma_remainder_at s bc model other [] rho g y inner;
          lemma_modulo_idempotent (AR.integer s bc model other [] rho y) k nx;
          reflect ()
        | _ -> ())
  | _ -> ()

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (a b:expr)
  : Lemma (requires DV.division_laws s bc model other /\ D.scoped [] a /\ D.scoped [] b /\ check a b)
          (ensures T.evaluate s bc model other a == T.evaluate s bc model other b) =
  if leaf a b then lemma_leaf s bc model other a b else lemma_leaf s bc model other b a
