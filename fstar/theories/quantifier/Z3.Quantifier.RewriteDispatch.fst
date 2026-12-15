module Z3.Quantifier.RewriteDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open FStar.List.Tot
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module B = Z3.Bool.TruthTable
module BR = Z3.Bool.Rewrite
module R = Z3.Proof.Clause
module Q = Z3.Quantifier.Semantics
module E = Z3.Quantifier.SkolemSoundness
module N = Z3.Quantifier.NnfReplay
module DS = Z3.Quantifier.DependentSkolem
module LS = Z3.Lambda.Syntax
module K = Z3.Semantics.Lambda

let lemma_and_of (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                 (scope:list sort) (rho:V.environment base (S.signature s) scope)
                 (xs:list expr)
  : Lemma (requires D.scoped_args scope xs /\ T.boolean_sorts (L.map get_sort xs))
    (ensures D.scoped scope (and_of xs) /\ get_sort (and_of xs) == bool_sort /\
      T.truth_at s bc eq other scope rho (and_of xs) ==
      N.fold_truth (T.truth_at s bc eq other scope rho) B.And xs) =
  match xs with
  | [] -> N.lemma_truth_constant s bc eq other scope rho R.true_expr true
  | [_] -> ()
  | _ ->
    N.lemma_boolean_domain xs;
    N.lemma_truth_nary s bc eq other scope rho (BR.connective_decl BR.Conjunction xs) xs B.And;
    N.lemma_fold_atoms (T.truth_at s bc eq other scope rho) B.And xs

let rec lemma_first_definition (n:nat) (xs:list expr) (offset i j:nat) (t:expr)
  : Lemma (requires first_definition Exists_k n xs offset == Some (i, j, t))
    (ensures offset <= i /\ i - offset < L.length xs /\
      defining Exists_k n (L.index xs (i - offset)) == Some (j, t))
    (decreases xs) =
  match xs with
  | x :: rest ->
    (match defining Exists_k n x with
     | Some _ -> ()
     | None -> lemma_first_definition n rest (offset + 1) i j t)
  | [] -> ()

let lemma_scoped_not (scope:list sort) (lit:expr)
  : Lemma (requires D.scoped scope lit /\ get_sort lit == bool_sort)
    (ensures D.scoped scope (R.mk_not_expr lit)) =
  assert (R.mk_not_expr lit == App R.not_decl [lit]);
  assert (R.not_decl.domain == [bool_sort]);
  assert (sorts_match [] []);
  assert (sorts_match [lit] [bool_sort]);
  assert (D.scoped_args scope []);
  assert (D.scoped_args scope [lit])

let lemma_definition (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (n:nat) (lit t:expr) (j:nat)
  : Lemma (requires D.scoped scope lit /\ defining Exists_k n lit == Some (j, t))
    (ensures j < n /\ not (N.occurs j 0 t) /\ D.scoped scope t /\
      j < L.length scope /\ get_sort t == L.index scope j /\ get_sort lit == bool_sort /\
      (T.truth_at s bc eq other scope rho lit <==>
       (rho j <: V.tree base) == (T.evaluate_at s bc eq other scope rho t <: V.tree base))) =
  assert (N.diseq_def n (R.mk_not_expr lit) == Some (j, t));
  assert (get_sort lit == bool_sort);
  lemma_scoped_not scope lit;
  N.lemma_diseq s bc eq other scope rho n (R.mk_not_expr lit) t j;
  N.lemma_truth_not s bc eq other scope rho R.not_decl lit

let lemma_exists_der (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (q result:expr)
  : Lemma (requires E.exists_model s bc other /\ D.scoped scope q /\
      D.scoped scope result /\ der q == Some result /\
      (match q with Quantifier Exists_k _ _ _ -> true | _ -> false))
    (ensures N.same_at s bc eq other scope rho q result) =
  match q, result with
  | Quantifier Exists_k bs _ (App f xs), Quantifier Exists_k _ _ body' ->
    let sigma = S.signature s in
    let model = T.interpretation s bc eq other in
    let ss = L.rev bs in
    let whole = ss @ scope in
    let n = L.length bs in
    let (index, j, t) = Some?.v (first_definition Exists_k n xs 0) in
    lemma_first_definition n xs 0 index j t;
    let lit = L.index xs index in
    let rest = N.remove_at index xs in
    LP.rev_length bs;
    LP.append_length ss scope;
    assert (D.scoped whole (App f xs) /\ D.scoped whole body');
    assert (T.classify f == T.Nary B.And);
    N.lemma_sorts_bool xs f.domain;
    N.lemma_remove_scoped whole xs index;
    N.lemma_index_scoped whole xs index;
    let ext (vs:V.arguments base sigma ss) : V.environment base sigma whole =
      V.extend sigma scope ss vs rho in
    let source (vs:V.arguments base sigma ss) : GTot bool =
      T.truth_at s bc eq other whole (ext vs) (App f xs) in
    let target (vs:V.arguments base sigma ss) : GTot bool =
      T.truth_at s bc eq other whole (ext vs) body' in
    let literal (vs:V.arguments base sigma ss) : GTot bool =
      T.truth_at s bc eq other whole (ext vs) lit in
    let facts (vs:V.arguments base sigma ss)
      : Lemma ((exists (ws:V.arguments base sigma ss). target vs == source ws) /\
          source vs == (literal vs && target vs)) =
      let env = ext vs in
      lemma_definition s bc eq other whole env n lit t j;
      DS.lemma_index_split ss scope j;
      let tv = T.evaluate_at s bc eq other whole env t in
      let v : V.value base sigma (L.index ss j) = tv in
      let vs' = N.replace sigma ss vs j v in
      let env' = ext vs' in
      let at (p:nat{p < L.length whole})
        : Lemma (N.agree_at sigma j 0 whole env env' p /\
            N.agree_at sigma j 0 whole env' env p /\
            (p == j ==> (env' p <: V.tree base) == (tv <: V.tree base))) =
        DS.lemma_extend_index sigma scope ss vs rho p;
        DS.lemma_extend_index sigma scope ss vs' rho p;
        if p < n then N.lemma_replace_at sigma ss vs j v p in
      FStar.Classical.forall_intro at;
      N.lemma_avoid sigma model j 0 whole env env' t;
      lemma_and_of s bc eq other whole env' rest;
      let at2 (p:nat{p < L.length whole})
        : Lemma (N.subst_rel_at sigma j 0 whole whole env tv env' env p) =
        at p;
        N.lemma_agree_subst_rel_at sigma j whole env env' tv p in
      N.lemma_subst_rel_zero sigma j whole env tv env' env at2;
      assert ((tv <: V.tree base) == (V.evaluate sigma model whole env t <: V.tree base));
      N.lemma_subst_eval sigma model j t 0 whole whole env env' env (and_of rest) body';
      T.lemma_boolean s bc (T.evaluate_at s bc eq other whole env' (and_of rest));
      T.lemma_boolean s bc (T.evaluate_at s bc eq other whole env body');
      N.lemma_truth_nary s bc eq other whole env' f xs B.And;
      N.lemma_fold_atoms (T.truth_at s bc eq other whole env') B.And xs;
      N.lemma_fold_remove_op (T.truth_at s bc eq other whole env') B.And xs index;
      lemma_definition s bc eq other whole env' n lit t j;
      assert (source vs' == target vs);
      N.lemma_truth_nary s bc eq other whole env f xs B.And;
      N.lemma_fold_atoms (T.truth_at s bc eq other whole env) B.And xs;
      N.lemma_fold_remove_op (T.truth_at s bc eq other whole env) B.And xs index;
      lemma_and_of s bc eq other whole env rest;
      if literal vs then (
        DS.lemma_extend_index sigma scope ss vs rho j;
        N.lemma_replace_same sigma ss vs j v)
    in
    FStar.Classical.forall_intro facts;
    N.lemma_exists_truth s bc eq other scope rho bs (App f xs);
    N.lemma_exists_truth s bc eq other scope rho bs body';
    N.lemma_same_truth s bc eq other scope rho q result
  | _, _ -> ()

let lemma_binary_truth (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (f:func_decl) (a b:expr) (op:B.nary_op)
  : Lemma (requires D.scoped scope (App f [a; b]) /\ T.classify f == T.Nary op)
    (ensures get_sort (App f [a; b]) == bool_sort /\
      T.truth_at s bc eq other scope rho (App f [a; b]) ==
      B.combine op (T.truth_at s bc eq other scope rho a) (T.truth_at s bc eq other scope rho b)) =
  N.lemma_truth_or2 s bc eq other scope rho f a b op;
  assert (B.neutral op == (op = B.And));
  assert (B.combine op (T.truth_at s bc eq other scope rho b) (B.neutral op) ==
          T.truth_at s bc eq other scope rho b)

let lemma_distributed_body (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (scope:list sort) (rho:V.environment base (S.signature s) scope)
                           (k:quantifier_kind{k = Forall_k \/ k = Exists_k}) (body a b:expr)
  : Lemma (requires D.scoped scope body /\ D.scoped scope a /\ D.scoped scope b /\
      distributed_body k body == Some (a, b))
    (ensures T.truth_at s bc eq other scope rho body ==
      (if k = Forall_k then
         T.truth_at s bc eq other scope rho a && T.truth_at s bc eq other scope rho b
       else T.truth_at s bc eq other scope rho a || T.truth_at s bc eq other scope rho b)) =
  let op = if k = Forall_k then B.And else B.Or in
  match binary op body with
  | Some _ ->
    (match body with
     | App f _ ->
       assert (body == App f [a; b]);
       lemma_binary_truth s bc eq other scope rho f a b op
     | _ -> ())
  | None ->
    (match body with
     | App ng [App f [x; y]] ->
       N.lemma_truth_not s bc eq other scope rho ng (App f [x; y]);
       lemma_binary_truth s bc eq other scope rho f x y (if k = Forall_k then B.Or else B.And);
       N.lemma_truth_not s bc eq other scope rho R.not_decl x;
       N.lemma_truth_not s bc eq other scope rho R.not_decl y
     | _ -> ())

let lemma_distribute (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (q result:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
      D.scoped scope q /\ D.scoped scope result /\ distribute q == Some result)
    (ensures N.same_at s bc eq other scope rho q result) =
  match q, result with
  | Quantifier k bs _ body, App f [left; right] ->
    let (a, b) = Some?.v (distributed_body k body) in
    let sigma = S.signature s in
    let ss = L.rev bs in
    let whole = ss @ scope in
    assert (k = Forall_k \/ k = Exists_k);
    assert (left == Quantifier k bs bool_sort a /\ right == Quantifier k bs bool_sort b);
    assert (D.scoped_args scope [left; right]);
    assert (D.scoped scope left /\ D.scoped_args scope [right]);
    assert (D.scoped scope right);
    assert (D.scoped whole body /\ D.scoped whole a /\ D.scoped whole b);
    assert (get_sort body == bool_sort /\ get_sort a == bool_sort /\ get_sort b == bool_sort);
    assert (result == (if k = Forall_k then and_of [left; right] else N.or_of [left; right]));
    assert (f == BR.connective_decl (if k = Forall_k then BR.Conjunction else BR.Disjunction)
                                  [left; right]);
    assert (get_sort left == bool_sort /\ get_sort right == bool_sort);
    assert (L.map get_sort [right] == [bool_sort]);
    assert (L.map get_sort [left; right] == [bool_sort; bool_sort]);
    assert (T.boolean_sorts [bool_sort]);
    assert (T.boolean_sorts [bool_sort; bool_sort]);
    N.lemma_boolean_domain [left; right];
    BR.lemma_connective_decl (if k = Forall_k then BR.Conjunction else BR.Disjunction) [left; right];
    assert (T.classify f == T.Nary (if k = Forall_k then B.And else B.Or));
    let facts (vs:V.arguments base sigma ss) : Lemma
      (let env = V.extend sigma scope ss vs rho in
       T.truth_at s bc eq other whole env body ==
       (if k = Forall_k then
          T.truth_at s bc eq other whole env a && T.truth_at s bc eq other whole env b
        else T.truth_at s bc eq other whole env a || T.truth_at s bc eq other whole env b)) =
      lemma_distributed_body s bc eq other whole (V.extend sigma scope ss vs rho) k body a b in
    FStar.Classical.forall_intro facts;
    if k = Forall_k then (
      Q.lemma_forall_truth s bc eq other scope rho bs body;
      Q.lemma_forall_truth s bc eq other scope rho bs a;
      Q.lemma_forall_truth s bc eq other scope rho bs b;
      lemma_binary_truth s bc eq other scope rho f left right B.And)
    else (
      N.lemma_exists_truth s bc eq other scope rho bs body;
      N.lemma_exists_truth s bc eq other scope rho bs a;
      N.lemma_exists_truth s bc eq other scope rho bs b;
      lemma_binary_truth s bc eq other scope rho f left right B.Or);
    N.lemma_same_truth s bc eq other scope rho q result
  | _, _ -> ()

let lemma_absorbing (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (scope:list sort) (rho:V.environment base (S.signature s) scope)
                    (q:expr) (result witness:bool)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
      D.scoped scope q /\ absorbing q == Some (result, witness))
    (ensures T.truth_at s bc eq other scope rho q == result) =
  match q with
  | Quantifier k [_] _ (App f [a; b]) ->
    let sigma = S.signature s in
    let vs : V.arguments base sigma [bool_sort] = [T.boolean s bc witness] in
    let whole = bool_sort :: scope in
    let env = V.extend sigma scope [bool_sort] vs rho in
    assert (q == Quantifier k [bool_sort] bool_sort (App f [a; b]));
    assert (k = Forall_k \/ k = Exists_k);
    assert (result == (k = Exists_k));
    assert (D.scoped whole (App f [a; b]));
    assert (binary (if k = Forall_k then B.And else B.Or) (App f [a; b]) == Some (a, b));
    DS.lemma_extend_index sigma scope [bool_sort] vs rho 0;
    T.lemma_truth_boolean s bc witness;
    assert (T.truth_at s bc eq other whole env (Var 0 bool_sort) == witness);
    let lit = if Some? (boolean_literal a) then a else b in
    assert (Some? (boolean_literal lit));
    let positive = Some?.v (boolean_literal lit) in
    assert (witness == (if positive then result else not result));
    assert (lit == (if positive then Var 0 bool_sort else R.mk_not_expr (Var 0 bool_sort)));
    if not positive then (
      lemma_scoped_not whole (Var 0 bool_sort);
      N.lemma_truth_not s bc eq other whole env R.not_decl (Var 0 bool_sort));
    lemma_binary_truth s bc eq other whole env f a b (if k = Forall_k then B.And else B.Or);
    assert (T.truth_at s bc eq other whole env (App f [a; b]) == result);
    if k = Forall_k then Q.lemma_forall_truth s bc eq other scope rho [bool_sort] (App f [a; b])
    else N.lemma_exists_truth s bc eq other scope rho [bool_sort] (App f [a; b])
  | _ -> ()

let lemma_step (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
               (rho:V.environment base (S.signature s) []) (a b:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
      K.select_model (S.signature s) supported_beta (T.interpretation s bc eq other) /\
      D.scoped [] a /\ get_sort a == bool_sort /\ step a == Some b)
    (ensures D.scoped [] b /\ get_sort b == bool_sort /\
      T.evaluate_at s bc eq other [] rho a == T.evaluate_at s bc eq other [] rho b) =
  assert (D.scoped [] b /\ get_sort b == bool_sort);
  (match N.eliminated a with
   | Some _ -> N.lemma_eliminated_at s bc eq other [] rho a b
   | None ->
     (match beta a with
      | Some _ ->
        assert (K.beta_view_model (S.signature s) supported_beta (T.interpretation s bc eq other) a);
        assert (K.supported_beta supported_beta a);
        K.lemma_beta (S.signature s) supported_beta (T.interpretation s bc eq other) [] rho a b
      | None ->
        (match flatten a with
         | Some _ ->
           assert (Q.flatten a b);
           Q.lemma_free_environments (S.signature s) (T.interpretation s bc eq other)
             [] rho (T.empty_environment (S.signature s)) a;
           Q.lemma_free_environments (S.signature s) (T.interpretation s bc eq other)
             [] rho (T.empty_environment (S.signature s)) b;
           Q.lemma_flatten s bc eq other a b
         | None ->
           (match absorbing a with
            | Some (result, witness) ->
              lemma_absorbing s bc eq other [] rho a result witness;
              N.lemma_truth_constant s bc eq other [] rho b result;
              N.lemma_same_truth s bc eq other [] rho a b
            | None ->
              (match der a with
               | Some _ ->
                 (match a with
                  | Quantifier Exists_k _ _ _ -> lemma_exists_der s bc eq other [] rho a b
                  | _ -> N.lemma_der_at s bc eq other [] rho a b)
               | None -> lemma_distribute s bc eq other [] rho a b)))));
  N.lemma_same_at s bc eq other [] rho a b

let rec lemma_normalize (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (rho:V.environment base (S.signature s) []) (fuel:nat) (e:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
      K.select_model (S.signature s) supported_beta (T.interpretation s bc eq other) /\
      D.scoped [] e /\ get_sort e == bool_sort)
    (ensures D.scoped [] (normalize fuel e) /\ get_sort (normalize fuel e) == bool_sort /\
      T.evaluate_at s bc eq other [] rho e ==
      T.evaluate_at s bc eq other [] rho (normalize fuel e))
    (decreases fuel) =
  if fuel > 0 then
    match step e with
    | Some r ->
      lemma_step s bc eq other rho e r;
      lemma_normalize s bc eq other rho (fuel - 1) r
    | None -> ()

let lemma_check (#base:sort -> Type0) (s:S.checked_schema)
                (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                (other:V.interpretation base (S.signature s))
                (rho:V.environment base (S.signature s) []) (a b:expr)
  : Lemma (requires
      Q.forall_model s bc other /\ E.exists_model s bc other /\
      K.select_model (S.signature s) supported_beta (T.interpretation s bc eq other) /\
      check a b)
    (ensures T.evaluate_at s bc eq other [] rho a == T.evaluate_at s bc eq other [] rho b) =
  lemma_normalize s bc eq other rho 8 a;
  lemma_normalize s bc eq other rho 8 b
