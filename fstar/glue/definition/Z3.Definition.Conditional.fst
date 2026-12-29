module Z3.Definition.Conditional

open Z3.Ast.Syntax
module A = Z3.Array.Syntax
module B = Z3.Bool.TruthTable
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module S = Z3.Datatype.Signature
module SA = Z3.Array.Soundness
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value
module X = Z3.Bool.Rewrite
module LA = Z3.Arith.Linear.Syntax
module L = FStar.List.Tot

let lemma_directional (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (model:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (premise choice name:expr)
  : Lemma (requires T.truth s bc model other premise /\ directional premise choice name)
          (ensures T.truth s bc model other (R.mk_eq_expr choice name)) =
  match A.ite_parts choice with
  | None -> ()
  | Some (c, t, u) ->
    let neg = R.mk_not_expr c in
    let positive = R.mk_eq_expr name t in
    let negative = R.mk_eq_expr name u in
    let a = disjunction neg positive in
    let b = disjunction c negative in
    let rho = T.empty_environment (S.signature s) in
    assert (premise == conjunction a b);
    SA.lemma_ite_scope [] choice c t u;
    assert_norm (T.classify (R.and_decl [a; b]) == T.Nary B.And);
    assert_norm (T.classify (R.or_decl [neg; positive]) == T.Nary B.Or);
    assert_norm (T.classify (R.or_decl [c; negative]) == T.Nary B.Or);
    assert_norm (T.classify R.not_decl == T.Negation);
    T.lemma_nary s bc model other (R.and_decl [a; b]) [a; b] B.And;
    T.lemma_nary s bc model other (R.or_decl [neg; positive]) [neg; positive] B.Or;
    T.lemma_nary s bc model other (R.or_decl [c; negative]) [c; negative] B.Or;
    assert_norm (L.map B.Atom [a; b] == [B.Atom a; B.Atom b]);
    assert_norm (B.geval_args (T.truth s bc model other) B.And [B.Atom a; B.Atom b] ==
      (T.truth s bc model other a && T.truth s bc model other b));
    assert_norm (B.geval_args (T.truth s bc model other) B.Or (L.map B.Atom [neg; positive]) ==
      (T.truth s bc model other neg || T.truth s bc model other positive));
    assert_norm (B.geval_args (T.truth s bc model other) B.Or (L.map B.Atom [c; negative]) ==
      (T.truth s bc model other c || T.truth s bc model other negative));
    assert (T.truth s bc model other a /\ T.truth s bc model other b)
      by (FStar.Tactics.V2.smt_sync' 0 0);
    T.lemma_negation s bc model other R.not_decl c;
    T.lemma_equality s bc model other name t;
    T.lemma_equality s bc model other name u;
    SA.lemma_ite s bc model other [] rho choice c t u;
    T.lemma_equality s bc model other choice name;
    assert (T.truth s bc model other (R.mk_eq_expr choice name))
      by (FStar.Tactics.V2.smt_sync' 0 0)

let lemma_check (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (model:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (premise left right:expr)
  : Lemma (requires T.truth s bc model other premise /\ check premise left right)
          (ensures T.truth s bc model other (R.mk_eq_expr left right)) =
  if directional premise left right then
    lemma_directional s bc model other premise left right
  else (
    lemma_directional s bc model other premise right left;
    T.lemma_equality s bc model other right left;
    T.lemma_equality s bc model other left right)

let ite_definition_test_condition : expr = App {
  decl_name = "ite-definition-condition"; domain = []; range = bool_sort;
  interp = None; int_params = []
} []
let ite_definition_test_then : expr = App {
  decl_name = "ite-definition-then"; domain = []; range = LA.real_s;
  interp = None; int_params = []
} []
let ite_definition_test_else : expr = App {
  decl_name = "ite-definition-else"; domain = []; range = LA.real_s;
  interp = None; int_params = []
} []
let ite_definition_test_choice =
  App (T.ite_decl LA.real_s)
    [ite_definition_test_condition; ite_definition_test_then; ite_definition_test_else]
let ite_definition_test_positive =
  let guard = R.mk_not_expr ite_definition_test_condition in
  let equation = R.mk_eq_expr ite_definition_test_choice ite_definition_test_then in
  App (R.or_decl [guard; equation]) [guard; equation]
let ite_definition_test_negative =
  let equation = R.mk_eq_expr ite_definition_test_choice ite_definition_test_else in
  App (R.or_decl [ite_definition_test_condition; equation])
    [ite_definition_test_condition; equation]
let ite_definition_test_axiom =
  App (R.and_decl [ite_definition_test_positive; ite_definition_test_negative])
    [ite_definition_test_positive; ite_definition_test_negative]
let ite_definition_test_wrong_axiom =
  let equation = R.mk_eq_expr ite_definition_test_choice ite_definition_test_then in
  let wrong_negative =
    App (R.or_decl [ite_definition_test_condition; equation])
      [ite_definition_test_condition; equation] in
  App (R.and_decl [ite_definition_test_positive; wrong_negative])
    [ite_definition_test_positive; wrong_negative]

let ite_definition_axiom_regression ()
  : Lemma (ite_definition_axiom ite_definition_test_axiom /\
           not (ite_definition_axiom ite_definition_test_wrong_axiom)) =
  assert_norm (ite_definition_axiom ite_definition_test_axiom);
  assert_norm (not (ite_definition_axiom ite_definition_test_wrong_axiom))

let lemma_branch_fields (condition:expr) (positive:bool) (guard equation:expr) (branch:ite_branch)
  : Lemma (requires branch_equation condition positive guard equation == Some branch)
          (ensures branch.condition == condition /\ branch.positive == positive /\
                   branch.guard == guard /\ branch.equation == equation) =
  match A.equality_parts equation with
  | Some (left, right) ->
    (match A.ite_parts left with
     | Some (c, t, u) ->
       if c = condition && right = (if positive then t else u) then ()
       else (match A.ite_parts right with | Some _ -> () | None -> ())
     | None -> (match A.ite_parts right with | Some _ -> () | None -> ()))
  | None -> ()

let lemma_branch_guard (formula:expr) (branch:ite_branch)
  : Lemma (requires branch_of formula == Some branch)
          (ensures branch.guard ==
                     (if branch.positive then R.mk_not_expr branch.condition else branch.condition)) =
  match formula with
  | App f [guard; equation] ->
    (match guard with
     | App n [condition] ->
       if n = R.not_decl && Some? (branch_equation condition true guard equation) then
         lemma_branch_fields condition true guard equation branch
       else lemma_branch_fields guard false guard equation branch
     | _ -> lemma_branch_fields guard false guard equation branch)
  | _ -> ()

#push-options "--z3rlimit_factor 4"
let lemma_branch_axiom (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (model:T.scalar_model base)
  (other:V.interpretation base (S.signature s)) (formula:expr) (branch:ite_branch)
  : Lemma (requires branch_of formula == Some branch /\ D.scoped [] branch.choice)
          (ensures T.truth s bc model other formula) =
  let rho = T.empty_environment (S.signature s) in
  assert (D.scoped [] formula);
  (match formula with
   | App f [guard; equation] ->
     assert (f = R.or_decl [guard; equation]);
     assert (D.scoped [] guard /\ D.scoped [] equation);
     assert (branch.guard = guard /\ branch.equation = equation)
   | _ -> ());
  assert (D.scoped [] (App (R.or_decl [branch.guard; branch.equation])
                            [branch.guard; branch.equation]));
  assert (A.equality_parts branch.equation == Some (branch.left, branch.right));
  assert (branch.equation = R.mk_eq_expr branch.left branch.right);
  assert (D.scoped [] branch.left /\ D.scoped [] branch.right);
  assert (get_sort branch.left == get_sort branch.right);
  lemma_branch_guard formula branch;
  if branch.positive then
    assert (branch.guard = R.mk_not_expr branch.condition)
  else
    assert (branch.guard = branch.condition);
  let selected = if branch.positive then branch.then_value else branch.else_value in
  assert ((branch.left = branch.choice /\ branch.right = selected) ||
          (branch.right = branch.choice /\ branch.left = selected));
  SA.lemma_ite_scope [] branch.choice branch.condition branch.then_value branch.else_value;
  T.lemma_nary s bc model other (R.or_decl [branch.guard; branch.equation])
    [branch.guard; branch.equation] B.Or;
  assert (T.truth s bc model other formula ==
          (T.truth s bc model other branch.guard ||
           T.truth s bc model other branch.equation));
  if branch.positive then T.lemma_negation s bc model other R.not_decl branch.condition;
  T.lemma_equality s bc model other branch.left branch.right;
  SA.lemma_ite s bc model other [] rho branch.choice branch.condition
    branch.then_value branch.else_value;
  let condition_true = T.truth s bc model other branch.condition in
  if branch.positive then
    (if condition_true then
       (assert (T.evaluate s bc model other branch.choice ==
                T.evaluate s bc model other branch.then_value);
        if branch.left = branch.choice then
          (assert (branch.right = branch.then_value);
           assert (T.evaluate s bc model other branch.left ==
                   T.evaluate s bc model other branch.right))
        else
          (assert (branch.right = branch.choice /\ branch.left = branch.then_value);
           assert (T.evaluate s bc model other branch.left ==
                   T.evaluate s bc model other branch.right));
        assert (T.truth s bc model other branch.equation))
     else
       assert (T.truth s bc model other branch.guard))
  else
    (if condition_true then
       assert (T.truth s bc model other branch.guard)
     else
       (assert (T.evaluate s bc model other branch.choice ==
                T.evaluate s bc model other branch.else_value);
        if branch.left = branch.choice then
          (assert (branch.right = branch.else_value);
           assert (T.evaluate s bc model other branch.left ==
                   T.evaluate s bc model other branch.right))
        else
          (assert (branch.right = branch.choice /\ branch.left = branch.else_value);
           assert (T.evaluate s bc model other branch.left ==
                   T.evaluate s bc model other branch.right));
        assert (T.truth s bc model other branch.equation)));
  assert (T.truth s bc model other formula)
#pop-options

let lemma_ite_definition_axiom (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (model:T.scalar_model base)
  (other:V.interpretation base (S.signature s)) (formula:expr)
  : Lemma (requires ite_definition_axiom formula)
          (ensures T.truth s bc model other formula) =
  match formula with
  | App _ [first; second] ->
    (match branch_of first with
     | Some first_branch ->
       (match branch_of second with
        | Some second_branch ->
          lemma_branch_axiom s bc model other first first_branch;
          lemma_branch_axiom s bc model other second second_branch
        | None -> ())
     | None -> ());
    T.lemma_nary s bc model other (R.and_decl [first; second]) [first; second] B.And
  | _ -> ()
