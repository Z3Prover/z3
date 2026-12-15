module Z3.Semantics.FiniteContext

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module C = Z3.Semantics.Core
module D = Z3.Ast.Scope
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module R = Z3.Proof.Clause
module A = Z3.Proof.Distinct

let lemma_empty #base s bc equality other = ()

let lemma_pair #base s bc equality other ctx f g =
  assert (model_value_declaration f /\ model_value_declaration g);
  assert (D.scoped [] (App f []) /\ D.scoped [] (App g []));
  assert (~(point_value s bc equality other f ==
            point_value s bc equality other g))

let lemma_result #base s bc equality other ctx e v =
  match e with
  | App op [App f []; App g []] ->
    lemma_pair s bc equality other ctx f g;
    assert (D.scoped_args [] [App g []]);
    assert (D.scoped_args [] [App f []; App g []]);
    assert (sorts_match [App g []] [g.range]);
    assert (sorts_match [App f []; App g []] [f.range; g.range]);
    assert (sorts_match [App f []; App g []] op.domain);
    assert (D.scoped [] e);
    C.lemma_equality s bc equality other (App f []) (App g []);
    if op = R.eq_decl f.range then ()
    else
      C.lemma_distinct_binary_at s bc equality other []
        (C.empty_environment (S.signature s)) op (App f []) (App g [])
  | _ -> ()

let lemma_literal (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (equality:C.scalar_model base)
    (other:V.interpretation base (S.signature s)) (v:bool)
  : Lemma (C.truth s bc equality other (if v then R.true_expr else R.false_expr) == v) =
  let e = if v then R.true_expr else R.false_expr in
  match e with
  | App f args ->
    C.lemma_evaluate_core s bc equality other f args;
    C.lemma_truth_boolean s bc v
  | _ -> ()

let lemma_forward (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (equality:C.scalar_model base)
    (other:V.interpretation base (S.signature s))
    (ctx:context) (a b:expr)
  : Lemma (requires check_forward ctx a b /\ admissible s bc equality other ctx)
          (ensures D.scoped [] a /\ D.scoped [] b /\
            get_sort a == bool_sort /\ get_sort b == bool_sort /\
            C.evaluate s bc equality other a == C.evaluate s bc equality other b /\
            C.truth s bc equality other a == C.truth s bc equality other b) =
  match result ctx a with
  | Some v ->
    lemma_result s bc equality other ctx a v;
    lemma_literal s bc equality other v;
    C.lemma_boolean s bc (C.evaluate s bc equality other a);
    C.lemma_boolean s bc (C.evaluate s bc equality other b)
  | None -> ()

let lemma_check_admissible #base s bc equality other ctx a b =
  if check_forward ctx a b then lemma_forward s bc equality other ctx a b
  else lemma_forward s bc equality other ctx b a
