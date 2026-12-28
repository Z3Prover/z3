module Z3.Quantifier.IntroductionCounterModelTests

(* Counter-models for the false mutants of Z3.Quantifier.IntroductionReplayTests: each
   claim the scoped quant-intro replay refuses there is FALSE in an
   explicitly constructed standard root model (for every u), either as the
   closed root equation (B1 wrong leaf sign, B6 missing congruence premise,
   B7 swapped congruence premises) or, for a corrupted OPEN leaf, at a
   concrete typed environment of the scope the guard assigns it (B12 under
   a VALID closed root, B2 wrong Int target, B3 de Bruijn shift, B13
   iff/negation leaves with the wrong sign, B14 regrouping mutants, B16 ITE
   law mutants). So a replay that accepted any of them would be unsound;
   the refusals are the checker's own verdicts, proved by normalization in
   Z3.Quantifier.IntroductionReplayTests. D9 also reads the A6 regrouping (the
   Pulse.Checker.Base-1 shape) in every root model.

   The models: TR.standard over free choices that interpret a free Boolean
   symbol by a fixed predicate of its declaration (`pick`), every other free
   symbol by the schema's inhabitant. The Sorted truth over the root
   scalars on top of such a model agrees with its root truth
   (Z3.Semantics.Agreement.lemma_truth_agreement); the quantifier laws are derived
   from R1 of the same model (RD.lemma_forall_model). *)

open Z3.Ast.Syntax
open Z3.Ast.Tags
open FStar.List.Tot
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module D = Z3.Definition.Syntax
module L = FStar.List.Tot
module TR = Z3.Semantics.Model
module SR = Z3.Semantics.Agreement
module SP = Z3.Proof.Checker
module NR = Z3.Quantifier.NnfReplay
module R = Z3.Proof.Clause
module RD = Z3.Document.Soundness
module PT = Z3.Proof.CheckerTests
module RDT = Z3.Document.SoundnessTests
module BR = Z3.Bool.Rewrite
module B = Z3.Bool.TruthTable
module Q = Z3.Quantifier.Semantics
module QT = Z3.Quantifier.IntroductionReplayTests

(* ---------------------------------------------------------------------- *)
(* Models                                                                   *)
(* ---------------------------------------------------------------------- *)

let uf_pick (u:TR.uninterpreted) (pick:func_decl -> bool) : TR.symbols u PT.core_schema = {
  TR.apply = (fun f _ ->
    if f.range = bool_sort then TR.boolean #u PT.core_schema (pick f)
    else S.value_inhabitant PT.core_schema (TR.default_value u) f.range);
  TR.lambda = (fun bound t _ -> S.value_inhabitant PT.core_schema (TR.default_value u) (ArraySort bound t));
}

let model (u:TR.uninterpreted) (pick:func_decl -> bool) : TR.interp u PT.core_schema =
  TR.standard u PT.core_schema (uf_pick u pick)

(* The free Boolean symbols named P or p are true, all others false. *)
let named (f:func_decl) : bool = f.decl_name = "P" || f.decl_name = "p"

(* Every free Boolean symbol is false. *)
let none (f:func_decl) : bool = false

let st (u:TR.uninterpreted) (pick:func_decl -> bool) (scope:list sort)
       (rho:V.environment (TR.carrier u) (S.signature PT.core_schema) scope) (e:expr) : GTot bool =
  T.truth_at PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u pick) scope rho e

let lemma_model (u:TR.uninterpreted) (pick:func_decl -> bool)
  : Lemma (TR.root_model u PT.core_schema (model u pick) /\
           Q.forall_model PT.core_schema (TR.booleans u) (model u pick)) =
  TR.lemma_standard_root u PT.core_schema (uf_pick u pick);
  RD.lemma_forall_model u PT.core_schema (model u pick)

(* A free Boolean atom reads `pick` at EVERY scope and environment. *)
let lemma_atom (u:TR.uninterpreted) (pick:func_decl -> bool) (scope:list sort)
               (rho:V.environment (TR.carrier u) (S.signature PT.core_schema) scope)
               (f:func_decl) (args:list expr)
  : Lemma (requires D.scoped scope (App f args) /\ f.range == bool_sort /\ f.interp == None /\
                    TR.classify (S.signature PT.core_schema) f == TR.Other)
          (ensures st u pick scope rho (App f args) == pick f) =
  lemma_model u pick;
  SR.lemma_truth_agreement u PT.core_schema (model u pick) scope rho (App f args);
  TR.lemma_eval_free_choice u PT.core_schema (uf_pick u pick) scope rho f args

(* One value of sort Term (the schema's inhabitant), as a binder tuple. *)
let wterm (u:TR.uninterpreted) : V.arguments (TR.carrier u) (S.signature PT.core_schema) (L.rev [QT.term]) =
  assert_norm (L.rev [QT.term] == [QT.term]);
  [S.value_inhabitant PT.core_schema (TR.default_value u) QT.term]

let classified ()
  : Lemma (TR.classify (S.signature PT.core_schema) QT.pd == TR.Other /\
           TR.classify (S.signature PT.core_schema) QT.qd == TR.Other /\
           TR.classify (S.signature PT.core_schema) QT.rd == TR.Other /\
           TR.classify (S.signature PT.core_schema) (QT.symbol "p" [] bool_sort) == TR.Other /\
           TR.classify (S.signature PT.core_schema) (QT.symbol "q" [] bool_sort) == TR.Other /\
           T.classify SP.implies_decl == T.Implication /\ T.classify R.not_decl == T.Negation /\
           T.classify (BR.connective_decl BR.Disjunction [QT.t0; QT.t0]) == T.Nary B.Or /\
           T.classify (BR.connective_decl BR.Conjunction [QT.t0; QT.t0]) == T.Nary B.And) =
  assert_norm (TR.classify (S.signature PT.core_schema) QT.pd == TR.Other);
  assert_norm (TR.classify (S.signature PT.core_schema) QT.qd == TR.Other);
  assert_norm (TR.classify (S.signature PT.core_schema) QT.rd == TR.Other);
  assert_norm (TR.classify (S.signature PT.core_schema) (QT.symbol "p" [] bool_sort) == TR.Other);
  assert_norm (TR.classify (S.signature PT.core_schema) (QT.symbol "q" [] bool_sort) == TR.Other);
  assert_norm (T.classify SP.implies_decl == T.Implication);
  assert_norm (T.classify R.not_decl == T.Negation);
  assert_norm (T.classify (BR.connective_decl BR.Disjunction [QT.t0; QT.t0]) == T.Nary B.Or);
  assert_norm (T.classify (BR.connective_decl BR.Conjunction [QT.t0; QT.t0]) == T.Nary B.And)

let scopes ()
  : Lemma (L.rev [QT.term] @ [] == [QT.term] /\
           L.rev [QT.term] @ (L.rev [QT.term] @ []) == [QT.term; QT.term] /\
           D.scoped [QT.term; QT.term] QT.in_l /\ D.scoped [QT.term; QT.term] QT.w_in_r /\
           D.scoped [QT.term; QT.term] (QT.mk_and [QT.q_ QT.t1 QT.t0; QT.r_ QT.t0]) /\
           D.scoped [QT.term; QT.term] (QT.q_ QT.t1 QT.t0) /\ D.scoped [QT.term; QT.term] (QT.r_ QT.t0) /\
           D.scoped [QT.term] QT.out_l /\ D.scoped [QT.term] QT.w_out_r /\
           D.scoped [QT.term] (QT.implies (QT.p_ QT.t0) QT.m_all_r) /\
           D.scoped [QT.term] QT.out_m /\ D.scoped [QT.term] QT.k_m /\
           D.scoped [QT.term] (QT.p_ QT.t0) /\ D.scoped [QT.term] (QT.neg (QT.p_ QT.t0)) /\
           D.scoped [QT.term] QT.all_l /\ D.scoped [QT.term] QT.all_r /\ D.scoped [QT.term] QT.w_all_r /\
           D.scoped [QT.term] QT.m_all_r /\
           D.scoped [QT.term] (QT.implies QT.qc QT.pc) /\ D.scoped [QT.term] QT.pc /\ D.scoped [QT.term] QT.qc /\
           D.scoped [QT.term] (QT.neg QT.pc) /\ D.scoped [QT.term] (QT.neg (QT.neg QT.pc)) /\
           D.scoped [QT.term] (QT.mk_or [QT.qc; QT.qc]) /\
           D.scoped [QT.term] (QT.implies (QT.neg (QT.neg QT.pc)) (QT.mk_or [QT.qc; QT.qc])) /\
           D.scoped [] QT.a1_lhs /\ D.scoped [] QT.b1_rhs /\ D.scoped [] QT.b6_rhs /\
           D.scoped [] QT.b7_lhs /\ D.scoped [] QT.b7_rhs) =
  assert_norm (L.rev [QT.term] @ [] == [QT.term]);
  assert_norm (L.rev [QT.term] @ (L.rev [QT.term] @ []) == [QT.term; QT.term]);
  assert_norm (D.scoped [QT.term; QT.term] QT.in_l /\ D.scoped [QT.term; QT.term] QT.w_in_r);
  assert_norm (D.scoped [QT.term; QT.term] (QT.mk_and [QT.q_ QT.t1 QT.t0; QT.r_ QT.t0]));
  assert_norm (D.scoped [QT.term; QT.term] (QT.q_ QT.t1 QT.t0) /\ D.scoped [QT.term; QT.term] (QT.r_ QT.t0));
  assert_norm (D.scoped [QT.term] QT.out_l /\ D.scoped [QT.term] QT.w_out_r);
  assert_norm (D.scoped [QT.term] (QT.implies (QT.p_ QT.t0) QT.m_all_r));
  assert_norm (D.scoped [QT.term] QT.out_m /\ D.scoped [QT.term] QT.k_m);
  assert_norm (D.scoped [QT.term] (QT.p_ QT.t0) /\ D.scoped [QT.term] (QT.neg (QT.p_ QT.t0)));
  assert_norm (D.scoped [QT.term] QT.all_l /\ D.scoped [QT.term] QT.all_r /\ D.scoped [QT.term] QT.w_all_r);
  assert_norm (D.scoped [QT.term] QT.m_all_r);
  assert_norm (D.scoped [QT.term] (QT.implies QT.qc QT.pc) /\ D.scoped [QT.term] QT.pc /\ D.scoped [QT.term] QT.qc);
  assert_norm (D.scoped [QT.term] (QT.neg QT.pc) /\ D.scoped [QT.term] (QT.neg (QT.neg QT.pc)));
  assert_norm (D.scoped [QT.term] (QT.mk_or [QT.qc; QT.qc]));
  assert_norm (D.scoped [QT.term] (QT.implies (QT.neg (QT.neg QT.pc)) (QT.mk_or [QT.qc; QT.qc])));
  assert_norm (D.scoped [] QT.a1_lhs /\ D.scoped [] QT.b1_rhs /\ D.scoped [] QT.b6_rhs);
  assert_norm (D.scoped [] QT.b7_lhs /\ D.scoped [] QT.b7_rhs)

(* The closed claim `lhs = rhs` is root-false when lhs and rhs have
   different Sorted truth. *)
let lemma_false_claim (u:TR.uninterpreted) (pick:func_decl -> bool) (lhs rhs:expr)
  : Lemma (requires D.scoped [] lhs /\ D.scoped [] rhs /\ get_sort lhs == bool_sort /\ get_sort rhs == bool_sort /\
                    st u pick [] (RD.empty_root u PT.core_schema) lhs <>
                    st u pick [] (RD.empty_root u PT.core_schema) rhs)
          (ensures TR.root_model u PT.core_schema (model u pick) /\
                   not (RD.root_holds u PT.core_schema (model u pick) (QT.eq lhs rhs))) =
  lemma_model u pick;
  T.lemma_boolean_equality_at PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u pick) []
    (RD.empty_root u PT.core_schema) lhs rhs;
  RD.lemma_holds_agreement u PT.core_schema (model u pick) (QT.eq lhs rhs)

(* ---------------------------------------------------------------------- *)
(* The A1 left side is true in the named model (Q is false everywhere)      *)
(* ---------------------------------------------------------------------- *)

let lemma_a1_lhs (u:TR.uninterpreted)
  : Lemma (st u named [] (RD.empty_root u PT.core_schema) QT.a1_lhs == true) =
  let sigma = S.signature PT.core_schema in
  let i = model u named in
  let empty = RD.empty_root u PT.core_schema in
  lemma_model u named; classified (); scopes ();
  Q.lemma_forall_truth PT.core_schema (TR.booleans u) (SR.root_scalars u) i [] empty [QT.term] QT.out_l;
  let outer (vs:V.arguments (TR.carrier u) sigma (L.rev [QT.term]))
    : Lemma (st u named (L.rev [QT.term] @ []) (V.extend sigma [] (L.rev [QT.term]) vs empty) QT.out_l) =
    let r1 = V.extend sigma [] (L.rev [QT.term]) vs empty in
    Q.lemma_forall_truth PT.core_schema (TR.booleans u) (SR.root_scalars u) i (L.rev [QT.term] @ []) r1 [QT.term] QT.in_l;
    let inner (ws:V.arguments (TR.carrier u) sigma (L.rev [QT.term]))
      : Lemma (st u named (L.rev [QT.term] @ (L.rev [QT.term] @ []))
                 (V.extend sigma (L.rev [QT.term] @ []) (L.rev [QT.term]) ws r1) QT.in_l) =
      let r2 = V.extend sigma (L.rev [QT.term] @ []) (L.rev [QT.term]) ws r1 in
      lemma_atom u named (L.rev [QT.term] @ (L.rev [QT.term] @ [])) r2 QT.qd [QT.t1; QT.t0];
      NR.lemma_truth_implies PT.core_schema (TR.booleans u) (SR.root_scalars u) i
        (L.rev [QT.term] @ (L.rev [QT.term] @ [])) r2 SP.implies_decl (QT.q_ QT.t1 QT.t0) (QT.r_ QT.t0) in
    FStar.Classical.forall_intro inner;
    NR.lemma_truth_implies PT.core_schema (TR.booleans u) (SR.root_scalars u) i
      (L.rev [QT.term] @ []) r1 SP.implies_decl (QT.p_ QT.t0) QT.all_l in
  FStar.Classical.forall_intro outer

(* ---------------------------------------------------------------------- *)
(* D1 B1 (wrong leaf sign): the claimed root equation is false              *)
(* ---------------------------------------------------------------------- *)

(* forall x. (or (not (P x)) (forall y. (or (Q x y) (R y)))) is false: P is
   true, Q and R false, at the inhabitant of Term. *)
let lemma_b1_rhs (u:TR.uninterpreted)
  : Lemma (st u named [] (RD.empty_root u PT.core_schema) QT.b1_rhs == false) =
  let sigma = S.signature PT.core_schema in
  let i = model u named in
  let empty = RD.empty_root u PT.core_schema in
  lemma_model u named; classified (); scopes ();
  let r1 = V.extend sigma [] (L.rev [QT.term]) (wterm u) empty in
  let r2 = V.extend sigma (L.rev [QT.term] @ []) (L.rev [QT.term]) (wterm u) r1 in
  assert_norm (QT.w_in_r == App (BR.connective_decl BR.Disjunction [QT.t0; QT.t0])
    [QT.q_ QT.t1 QT.t0; QT.r_ QT.t0]);
  assert_norm (QT.w_out_r == App (BR.connective_decl BR.Disjunction [QT.t0; QT.t0])
    [QT.neg (QT.p_ QT.t0); QT.w_all_r]);
  lemma_atom u named (L.rev [QT.term] @ (L.rev [QT.term] @ [])) r2 QT.qd [QT.t1; QT.t0];
  lemma_atom u named (L.rev [QT.term] @ (L.rev [QT.term] @ [])) r2 QT.rd [QT.t0];
  NR.lemma_truth_or2 PT.core_schema (TR.booleans u) (SR.root_scalars u) i
    (L.rev [QT.term] @ (L.rev [QT.term] @ [])) r2 (BR.connective_decl BR.Disjunction [QT.t0; QT.t0])
    (QT.q_ QT.t1 QT.t0) (QT.r_ QT.t0) B.Or;
  assert (st u named (L.rev [QT.term] @ (L.rev [QT.term] @ [])) r2 QT.w_in_r == false);
  Q.lemma_forall_truth PT.core_schema (TR.booleans u) (SR.root_scalars u) i (L.rev [QT.term] @ []) r1 [QT.term] QT.w_in_r;
  assert (st u named (L.rev [QT.term] @ []) r1 QT.w_all_r == false);
  lemma_atom u named (L.rev [QT.term] @ []) r1 QT.pd [QT.t0];
  NR.lemma_truth_not PT.core_schema (TR.booleans u) (SR.root_scalars u) i (L.rev [QT.term] @ []) r1 R.not_decl (QT.p_ QT.t0);
  NR.lemma_truth_or2 PT.core_schema (TR.booleans u) (SR.root_scalars u) i
    (L.rev [QT.term] @ []) r1 (BR.connective_decl BR.Disjunction [QT.t0; QT.t0])
    (QT.neg (QT.p_ QT.t0)) QT.w_all_r B.Or;
  assert (st u named (L.rev [QT.term] @ []) r1 QT.w_out_r == false);
  Q.lemma_forall_truth PT.core_schema (TR.booleans u) (SR.root_scalars u) i [] empty [QT.term] QT.w_out_r

let d1_wrong_leaf_sign (u:TR.uninterpreted)
  : Lemma (TR.root_model u PT.core_schema (model u named) /\
           not (RD.root_holds u PT.core_schema (model u named) (QT.eq QT.a1_lhs QT.b1_rhs))) =
  scopes (); lemma_a1_lhs u; lemma_b1_rhs u;
  lemma_false_claim u named QT.a1_lhs QT.b1_rhs

(* ---------------------------------------------------------------------- *)
(* D3 B6 (missing congruence premise): the claimed root equation is false   *)
(* ---------------------------------------------------------------------- *)

(* forall x. (P x => forall y. (and (Q x y) (R y))) is false: P is true and
   Q false, at the inhabitant of Term. *)
let lemma_b6_rhs (u:TR.uninterpreted)
  : Lemma (st u named [] (RD.empty_root u PT.core_schema) QT.b6_rhs == false) =
  assert_norm (QT.mk_and [QT.q_ QT.t1 QT.t0; QT.r_ QT.t0] ==
    App (BR.connective_decl BR.Conjunction [QT.t0; QT.t0]) [QT.q_ QT.t1 QT.t0; QT.r_ QT.t0]);
  assert_norm (named QT.qd == false /\ QT.q_ QT.t1 QT.t0 == App QT.qd [QT.t1; QT.t0]);
  assert_norm (D.scoped (L.rev [QT.term] @ (L.rev [QT.term] @ []))
    (App (BR.connective_decl BR.Conjunction [QT.t0; QT.t0])
      [QT.q_ QT.t1 QT.t0; QT.r_ QT.t0]));
  let sigma = S.signature PT.core_schema in
  let i = model u named in
  let empty = RD.empty_root u PT.core_schema in
  lemma_model u named; classified (); scopes ();
  let r1 = V.extend sigma [] (L.rev [QT.term]) (wterm u) empty in
  let r2 = V.extend sigma (L.rev [QT.term] @ []) (L.rev [QT.term]) (wterm u) r1 in
  lemma_atom u named (L.rev [QT.term] @ (L.rev [QT.term] @ [])) r2 QT.qd [QT.t1; QT.t0];
  NR.lemma_truth_or2 PT.core_schema (TR.booleans u) (SR.root_scalars u) i
    (L.rev [QT.term] @ (L.rev [QT.term] @ [])) r2 (BR.connective_decl BR.Conjunction [QT.t0; QT.t0])
    (QT.q_ QT.t1 QT.t0) (QT.r_ QT.t0) B.And;
  assert (st u named (L.rev [QT.term] @ (L.rev [QT.term] @ [])) r2
    (QT.mk_and [QT.q_ QT.t1 QT.t0; QT.r_ QT.t0]) == false);
  Q.lemma_forall_truth PT.core_schema (TR.booleans u) (SR.root_scalars u) i (L.rev [QT.term] @ []) r1 [QT.term]
    (QT.mk_and [QT.q_ QT.t1 QT.t0; QT.r_ QT.t0]);
  assert (st u named (L.rev [QT.term] @ []) r1 QT.m_all_r == false);
  lemma_atom u named (L.rev [QT.term] @ []) r1 QT.pd [QT.t0];
  NR.lemma_truth_implies PT.core_schema (TR.booleans u) (SR.root_scalars u) i
    (L.rev [QT.term] @ []) r1 SP.implies_decl (QT.p_ QT.t0) QT.m_all_r;
  assert (st u named (L.rev [QT.term] @ []) r1 (QT.implies (QT.p_ QT.t0) QT.m_all_r) == false);
  Q.lemma_forall_truth PT.core_schema (TR.booleans u) (SR.root_scalars u) i [] empty [QT.term]
    (QT.implies (QT.p_ QT.t0) QT.m_all_r);
  ()

let d3_missing_premise (u:TR.uninterpreted)
  : Lemma (TR.root_model u PT.core_schema (model u named) /\
           not (RD.root_holds u PT.core_schema (model u named) (QT.eq QT.a1_lhs QT.b6_rhs))) =
  scopes (); lemma_a1_lhs u; lemma_b6_rhs u;
  lemma_false_claim u named QT.a1_lhs QT.b6_rhs

(* ---------------------------------------------------------------------- *)
(* D4 B7 (swapped congruence premises): the claimed root equation is false  *)
(* ---------------------------------------------------------------------- *)

(* p true, q false: (not (not p)) => (or q q) is false, q => p is true. *)
let lemma_b7 (u:TR.uninterpreted)
  : Lemma (st u named [] (RD.empty_root u PT.core_schema) QT.b7_lhs == false /\
           st u named [] (RD.empty_root u PT.core_schema) QT.b7_rhs == true) =
  assert_norm (D.scoped [QT.term] (App (BR.connective_decl BR.Disjunction [QT.t0; QT.t0]) [QT.qc; QT.qc]));
  assert_norm (QT.mk_or [QT.qc; QT.qc] ==
    App (BR.connective_decl BR.Disjunction [QT.t0; QT.t0]) [QT.qc; QT.qc]);
  assert_norm (named (QT.symbol "p" [] bool_sort) == true /\ named (QT.symbol "q" [] bool_sort) == false);
  let sigma = S.signature PT.core_schema in
  let i = model u named in
  let empty = RD.empty_root u PT.core_schema in
  lemma_model u named; classified (); scopes ();
  let s1 = L.rev [QT.term] @ [] in
  let pdecl = QT.symbol "p" [] bool_sort in
  let qdecl = QT.symbol "q" [] bool_sort in
  Q.lemma_forall_truth PT.core_schema (TR.booleans u) (SR.root_scalars u) i [] empty [QT.term] (QT.implies QT.qc QT.pc);
  let all (vs:V.arguments (TR.carrier u) sigma (L.rev [QT.term]))
    : Lemma (st u named s1 (V.extend sigma [] (L.rev [QT.term]) vs empty) (QT.implies QT.qc QT.pc)) =
    let r = V.extend sigma [] (L.rev [QT.term]) vs empty in
    lemma_atom u named s1 r pdecl [];
    lemma_atom u named s1 r qdecl [];
    NR.lemma_truth_implies PT.core_schema (TR.booleans u) (SR.root_scalars u) i s1 r SP.implies_decl QT.qc QT.pc in
  FStar.Classical.forall_intro all;
  assert (st u named [] empty QT.b7_rhs == true);
  let r1 = V.extend sigma [] (L.rev [QT.term]) (wterm u) empty in
  lemma_atom u named s1 r1 pdecl [];
  lemma_atom u named s1 r1 qdecl [];
  NR.lemma_truth_not PT.core_schema (TR.booleans u) (SR.root_scalars u) i s1 r1 R.not_decl QT.pc;
  NR.lemma_truth_not PT.core_schema (TR.booleans u) (SR.root_scalars u) i s1 r1 R.not_decl (QT.neg QT.pc);
  NR.lemma_truth_or2 PT.core_schema (TR.booleans u) (SR.root_scalars u) i s1 r1
    (BR.connective_decl BR.Disjunction [QT.t0; QT.t0]) QT.qc QT.qc B.Or;
  assert (st u named s1 r1 (QT.mk_or [QT.qc; QT.qc]) == false);
  NR.lemma_truth_implies PT.core_schema (TR.booleans u) (SR.root_scalars u) i s1 r1 SP.implies_decl
    (QT.neg (QT.neg QT.pc)) (QT.mk_or [QT.qc; QT.qc]);
  assert (st u named s1 r1 (QT.implies (QT.neg (QT.neg QT.pc)) (QT.mk_or [QT.qc; QT.qc])) == false);
  Q.lemma_forall_truth PT.core_schema (TR.booleans u) (SR.root_scalars u) i [] empty [QT.term]
    (QT.implies (QT.neg (QT.neg QT.pc)) (QT.mk_or [QT.qc; QT.qc]));
  ()

let d4_swapped_premises (u:TR.uninterpreted)
  : Lemma (TR.root_model u PT.core_schema (model u named) /\
           not (RD.root_holds u PT.core_schema (model u named) (QT.eq QT.b7_lhs QT.b7_rhs))) =
  scopes (); lemma_b7 u;
  lemma_false_claim u named QT.b7_lhs QT.b7_rhs

(* ---------------------------------------------------------------------- *)
(* D5 B12 (valid closed root, corrupted used internal entry)               *)
(* ---------------------------------------------------------------------- *)

(* The corrupted open leaf (P x => A) = (and (P x) A) of B12 is FALSE at an
   environment of its assigned scope [Term] (every free Boolean false: the
   left side is true, the right side false), although the closed root
   equation it serves is true (A1 certifies it, Z3.Quantifier.IntroductionReplayTests C3).
   Validity at every environment of the assigned scope is exactly what the
   replay demands of each used entry. *)
let d5_corrupted_leaf (u:TR.uninterpreted)
  : Lemma (TR.root_model u PT.core_schema (model u none) /\
           st u none (L.rev [QT.term] @ [])
              (V.extend (S.signature PT.core_schema) [] (L.rev [QT.term]) (wterm u) (RD.empty_root u PT.core_schema))
              QT.out_m == true /\
           st u none (L.rev [QT.term] @ [])
              (V.extend (S.signature PT.core_schema) [] (L.rev [QT.term]) (wterm u) (RD.empty_root u PT.core_schema))
              QT.k_m == false /\
           not (st u none (L.rev [QT.term] @ [])
                  (V.extend (S.signature PT.core_schema) [] (L.rev [QT.term]) (wterm u) (RD.empty_root u PT.core_schema))
                  (QT.eq QT.out_m QT.k_m))) =
  assert_norm (D.scoped [QT.term]
    (App (BR.connective_decl BR.Conjunction [QT.t0; QT.t0]) [QT.p_ QT.t0; QT.all_r]));
  assert_norm (QT.k_m == App (BR.connective_decl BR.Conjunction [QT.t0; QT.t0]) [QT.p_ QT.t0; QT.all_r]);
  let sigma = S.signature PT.core_schema in
  let i = model u none in
  let s1 = L.rev [QT.term] @ [] in
  let r1 = V.extend sigma [] (L.rev [QT.term]) (wterm u) (RD.empty_root u PT.core_schema) in
  lemma_model u none; classified (); scopes ();
  lemma_atom u none s1 r1 QT.pd [QT.t0];
  NR.lemma_truth_implies PT.core_schema (TR.booleans u) (SR.root_scalars u) i s1 r1 SP.implies_decl (QT.p_ QT.t0) QT.all_r;
  NR.lemma_truth_or2 PT.core_schema (TR.booleans u) (SR.root_scalars u) i s1 r1
    (BR.connective_decl BR.Conjunction [QT.t0; QT.t0]) (QT.p_ QT.t0) QT.all_r B.And;
  assert (st u none s1 r1 QT.out_m == true /\ st u none s1 r1 QT.k_m == false);
  T.lemma_boolean_equality_at PT.core_schema (TR.booleans u) (SR.root_scalars u) i s1 r1 QT.out_m QT.k_m;
  ()

(* ---------------------------------------------------------------------- *)
(* D6/D7 Int leaves: B2 (wrong Int target) and B3 (de Bruijn shift)        *)
(* ---------------------------------------------------------------------- *)

(* Root truth (the root model itself, no Sorted layer) at a scope. *)
let rtruth (u:TR.uninterpreted) (pick:func_decl -> bool) (scope:list sort)
           (rho:V.environment (TR.carrier u) (S.signature PT.core_schema) scope) (e:expr) : GTot bool =
  D.scoped scope e && get_sort e = bool_sort &&
  TR.truth PT.core_schema (V.evaluate (S.signature PT.core_schema) (model u pick) scope rho e)

let rint (u:TR.uninterpreted) (pick:func_decl -> bool) (scope:list sort)
         (rho:V.environment (TR.carrier u) (S.signature PT.core_schema) scope) (e:expr) : GTot int =
  if D.scoped scope e && get_sort e = TR.int_s
  then TR.int_of PT.core_schema (V.evaluate (S.signature PT.core_schema) (model u pick) scope rho e)
  else 0

let ival (u:TR.uninterpreted) (n:int) : TR.tvalue u PT.core_schema TR.int_s =
  assert_norm (not (V.datatype_sort (S.signature PT.core_schema) TR.int_s));
  TR.lemma_carriers u;
  TR.make #u #(S.signature PT.core_schema) TR.int_s n

(* The environment of the A2 body scope [Int; Int] with x = Var 1 and
   y = Var 0. *)
let int_env (u:TR.uninterpreted) (x y:int)
  : V.environment (TR.carrier u) (S.signature PT.core_schema) ([QT.integer; QT.integer] @ []) =
  V.extend (S.signature PT.core_schema) [] [QT.integer; QT.integer] [ival u y; ival u x] (RD.empty_root u PT.core_schema)

let lemma_int_vars (u:TR.uninterpreted) (pick:func_decl -> bool) (x y:int)
  : Lemma (rint u pick ([QT.integer; QT.integer] @ []) (int_env u x y) QT.i1 == x /\
           rint u pick ([QT.integer; QT.integer] @ []) (int_env u x y) QT.i0 == y) =
  assert_norm ([QT.integer; QT.integer] @ [] == [QT.integer; QT.integer]);
  assert_norm (D.scoped [QT.integer; QT.integer] QT.i1 /\ D.scoped [QT.integer; QT.integer] QT.i0)

(* A canonical Int comparison and a canonical binary Int operation read the
   root values of their arguments (TR.lemma_operator, R2/R5). *)
let lemma_compare (u:TR.uninterpreted) (pick:func_decl -> bool) (scope:list sort)
                  (rho:V.environment (TR.carrier u) (S.signature PT.core_schema) scope)
                  (f:func_decl) (r:Z3.Arith.Linear.Syntax.relation) (a b:expr)
  : Lemma (requires D.scoped scope (App f [a; b]) /\
                    TR.classify (S.signature PT.core_schema) f == TR.Compare TR.int_s r)
          (ensures rtruth u pick scope rho (App f [a; b]) ==
                   TR.icompare r (rint u pick scope rho a) (rint u pick scope rho b)) =
  assert (f.domain == [TR.int_s; TR.int_s] /\ f.range == bool_sort /\
          get_sort a == TR.int_s /\ get_sort b == TR.int_s /\
          D.scoped scope a /\ D.scoped scope b);
  let sigma = S.signature PT.core_schema in
  let i = model u pick in
  lemma_model u pick;
  TR.lemma_not_registered PT.core_schema f;
  TR.lemma_eval_application i scope rho f [a; b];
  let x = V.evaluate sigma i scope rho a in
  let y = V.evaluate sigma i scope rho b in
  match r with
  | Z3.Arith.Linear.Syntax.Le -> TR.law_int_le i f x y
  | Z3.Arith.Linear.Syntax.Lt -> TR.law_int_lt i f x y
  | Z3.Arith.Linear.Syntax.Ge -> TR.law_int_ge i f x y
  | Z3.Arith.Linear.Syntax.Gt -> TR.law_int_gt i f x y

let lemma_integer_pair (u:TR.uninterpreted)
                       (x y:TR.tvalue u PT.core_schema TR.int_s)
  : Lemma (TR.ints PT.core_schema [TR.int_s; TR.int_s] [x; y] ==
           [TR.int_of PT.core_schema x; TR.int_of PT.core_schema y]) =
  assert_norm (TR.ints PT.core_schema [TR.int_s; TR.int_s] [x; y] ==
               [TR.int_of PT.core_schema x; TR.int_of PT.core_schema y])

let lemma_arith (u:TR.uninterpreted) (pick:func_decl -> bool) (scope:list sort)
                (rho:V.environment (TR.carrier u) (S.signature PT.core_schema) scope)
                (f:func_decl) (o:Z3.Arith.Linear.Syntax.operation) (a b:expr)
  : Lemma (requires D.scoped scope (App f [a; b]) /\
                    TR.classify (S.signature PT.core_schema) f == TR.Arith TR.int_s o)
          (ensures rint u pick scope rho (App f [a; b]) ==
                   TR.icalculate o [rint u pick scope rho a; rint u pick scope rho b]) =
  assert (f.domain == [TR.int_s; TR.int_s] /\ f.range == TR.int_s /\
          get_sort a == TR.int_s /\ get_sort b == TR.int_s /\
          D.scoped scope a /\ D.scoped scope b);
  let sigma = S.signature PT.core_schema in
  let i = model u pick in
  lemma_model u pick;
  TR.lemma_not_registered PT.core_schema f;
  TR.lemma_eval_application i scope rho f [a; b];
  let xs = V.evaluate_args sigma i scope rho [a; b] f.domain in
  let x = V.evaluate sigma i scope rho a in
  let y = V.evaluate sigma i scope rho b in
  assert (xs == [x; y]);
  lemma_integer_pair u x y;
  TR.law_int_nary i f o xs;
  ()

let lemma_numeral (u:TR.uninterpreted) (pick:func_decl -> bool) (scope:list sort)
                  (rho:V.environment (TR.carrier u) (S.signature PT.core_schema) scope) (n:int)
  : Lemma (rint u pick scope rho (QT.num n) == n) =
  let i = model u pick in
  lemma_model u pick;
  RDT.schemas_supported ();
  TR.lemma_classify_numerals PT.core_schema n 1;
  TR.lemma_not_registered PT.core_schema (TR.int_numeral n);
  TR.lemma_eval_application i scope rho (TR.int_numeral n) [];
  TR.lemma_operator i (TR.int_numeral n) []

let int_classified ()
  : Lemma (TR.classify (S.signature PT.core_schema) (TR.gt_decl TR.int_s) == TR.Compare TR.int_s Z3.Arith.Linear.Syntax.Gt /\
           TR.classify (S.signature PT.core_schema) (TR.le_decl TR.int_s) == TR.Compare TR.int_s Z3.Arith.Linear.Syntax.Le /\
           TR.classify (S.signature PT.core_schema) (TR.plus_decl TR.int_s) == TR.Arith TR.int_s Z3.Arith.Linear.Syntax.Add /\
           TR.classify (S.signature PT.core_schema) (TR.times_decl TR.int_s) == TR.Arith TR.int_s Z3.Arith.Linear.Syntax.Mul) =
  RDT.schemas_supported ();
  TR.lemma_classify_gt PT.core_schema TR.int_s;
  TR.lemma_classify_le PT.core_schema TR.int_s;
  TR.lemma_classify_plus PT.core_schema TR.int_s;
  TR.lemma_classify_times PT.core_schema TR.int_s

(* D6 B2's corrupted leaf (x > y) = (not (y <= x)) at x = 1, y = 0: the
   left side is true, the right side false (every model, every u). The B2
   ROOT claim happens to be valid over the unbounded Int carrier, so B2 is
   another valid root whose proof reads a false open fact. *)
let d6_wrong_int_target (u:TR.uninterpreted)
  : Lemma (rtruth u none ([QT.integer; QT.integer] @ []) (int_env u 1 0) QT.gxy == true /\
           rtruth u none ([QT.integer; QT.integer] @ []) (int_env u 1 0) QT.lyx == true /\
           rtruth u none ([QT.integer; QT.integer] @ []) (int_env u 1 0) (QT.neg QT.lyx) == false) =
  let s = [QT.integer; QT.integer] @ [] in
  let rho = int_env u 1 0 in
  lemma_model u none; int_classified ();
  assert_norm ([QT.integer; QT.integer] @ [] == [QT.integer; QT.integer]);
  assert_norm (D.scoped [QT.integer; QT.integer] QT.gxy /\ D.scoped [QT.integer; QT.integer] (QT.neg QT.lyx));
  lemma_int_vars u none 1 0;
  lemma_compare u none s rho (TR.gt_decl TR.int_s) Z3.Arith.Linear.Syntax.Gt QT.i1 QT.i0;
  lemma_compare u none s rho (TR.le_decl TR.int_s) Z3.Arith.Linear.Syntax.Le QT.i0 QT.i1;
  Z3.Quantifier.NnfReplayTests.lemma_not_value u (model u none) s rho QT.lyx

(* D7 B3's shifted leaf (x <= y) = (y + (-1)*y <= 0) at x = 1, y = 0: the
   left side is false, the right side true. *)
let d7_shift (u:TR.uninterpreted)
  : Lemma (rtruth u none ([QT.integer; QT.integer] @ []) (int_env u 1 0) QT.lxy == false /\
           rtruth u none ([QT.integer; QT.integer] @ []) (int_env u 1 0) QT.dyy == true) =
  let s = [QT.integer; QT.integer] @ [] in
  let rho = int_env u 1 0 in
  lemma_model u none; int_classified ();
  assert_norm ([QT.integer; QT.integer] @ [] == [QT.integer; QT.integer]);
  assert_norm (D.scoped [QT.integer; QT.integer] QT.lxy /\ D.scoped [QT.integer; QT.integer] QT.dyy);
  lemma_int_vars u none 1 0;
  lemma_compare u none s rho (TR.le_decl TR.int_s) Z3.Arith.Linear.Syntax.Le QT.i1 QT.i0;
  lemma_numeral u none s rho (-1);
  lemma_numeral u none s rho 0;
  lemma_arith u none s rho (TR.times_decl TR.int_s) Z3.Arith.Linear.Syntax.Mul (QT.num (-1)) QT.i0;
  lemma_arith u none s rho (TR.plus_decl TR.int_s) Z3.Arith.Linear.Syntax.Add QT.i0 (QT.times (QT.num (-1)) QT.i0);
  lemma_compare u none s rho (TR.le_decl TR.int_s) Z3.Arith.Linear.Syntax.Le
    (QT.plus QT.i0 (QT.times (QT.num (-1)) QT.i0)) (QT.num 0);
  assert_norm (TR.icalculate Z3.Arith.Linear.Syntax.Mul [-1; 0] == 0);
  assert_norm (TR.icalculate Z3.Arith.Linear.Syntax.Add [0; 0] == 0);
  assert_norm (TR.icompare Z3.Arith.Linear.Syntax.Le 0 0 == true);
  assert_norm (QT.dyy == App (TR.le_decl TR.int_s) [QT.plus QT.i0 (QT.times (QT.num (-1)) QT.i0); QT.num 0])

(* ---------------------------------------------------------------------- *)
(* D8 B13 (iff/negation leaves of a wide disjunction, wrong sign)          *)
(* ---------------------------------------------------------------------- *)

let a4_facts ()
  : Lemma (QT.a4_o == App (BR.connective_decl BR.Disjunction QT.a4_lits) QT.a4_lits /\
           QT.a4_lits == QT.neg (QT.w_ "w1") :: L.tl QT.a4_lits /\
           T.classify (BR.connective_decl BR.Disjunction QT.a4_lits) == T.Nary B.Or /\
           TR.classify (S.signature PT.core_schema) (QT.wd "w1") == TR.Other /\
           D.scoped [QT.term] (QT.w_ "w1") /\ D.scoped [QT.term] (QT.neg (QT.w_ "w1")) /\
           D.scoped [QT.term] QT.a4_o /\ D.scoped [QT.term] (QT.neg QT.a4_o) /\
           D.scoped [QT.term] QT.a4_l /\ D.scoped [QT.term] QT.b13_r /\ D.scoped [QT.term] QT.b13_inner_r) =
  assert_norm (QT.a4_o == App (BR.connective_decl BR.Disjunction QT.a4_lits) QT.a4_lits);
  assert_norm (QT.a4_lits == QT.neg (QT.w_ "w1") :: L.tl QT.a4_lits);
  assert_norm (T.classify (BR.connective_decl BR.Disjunction QT.a4_lits) == T.Nary B.Or);
  assert_norm (TR.classify (S.signature PT.core_schema) (QT.wd "w1") == TR.Other);
  assert_norm (D.scoped [QT.term] (QT.w_ "w1") /\ D.scoped [QT.term] (QT.neg (QT.w_ "w1")));
  assert_norm (D.scoped [QT.term] QT.a4_o /\ D.scoped [QT.term] (QT.neg QT.a4_o));
  assert_norm (D.scoped [QT.term] QT.a4_l /\ D.scoped [QT.term] QT.b13_r /\ D.scoped [QT.term] QT.b13_inner_r)

(* Both B13 leaves are the complement of the A4 leaf. At an environment of
   their scope [Term] with every free Boolean false (a false, every literal
   `not w` true, so o true) the A4 left side (= a (not o)) is true, while
   (= o a) and (= (not o) (not a)) are false: neither leaf equation holds
   there, so the two refused certificates would certify a false open fact. *)
let d8_iff_sign (u:TR.uninterpreted)
  : Lemma (TR.root_model u PT.core_schema (model u none) /\
           st u none (L.rev [QT.term] @ [])
              (V.extend (S.signature PT.core_schema) [] (L.rev [QT.term]) (wterm u) (RD.empty_root u PT.core_schema))
              QT.a4_l == true /\
           st u none (L.rev [QT.term] @ [])
              (V.extend (S.signature PT.core_schema) [] (L.rev [QT.term]) (wterm u) (RD.empty_root u PT.core_schema))
              QT.b13_r == false /\
           st u none (L.rev [QT.term] @ [])
              (V.extend (S.signature PT.core_schema) [] (L.rev [QT.term]) (wterm u) (RD.empty_root u PT.core_schema))
              QT.b13_inner_r == false /\
           not (st u none (L.rev [QT.term] @ [])
                  (V.extend (S.signature PT.core_schema) [] (L.rev [QT.term]) (wterm u) (RD.empty_root u PT.core_schema))
                  (QT.eq QT.a4_l QT.b13_r)) /\
           not (st u none (L.rev [QT.term] @ [])
                  (V.extend (S.signature PT.core_schema) [] (L.rev [QT.term]) (wterm u) (RD.empty_root u PT.core_schema))
                  (QT.eq QT.a4_l QT.b13_inner_r))) =
  let sigma = S.signature PT.core_schema in
  let i = model u none in
  let sb = TR.booleans u in
  let sc = SR.root_scalars u in
  let s1 = L.rev [QT.term] @ [] in
  let r1 = V.extend sigma [] (L.rev [QT.term]) (wterm u) (RD.empty_root u PT.core_schema) in
  let t = T.truth_at PT.core_schema sb sc i s1 r1 in
  lemma_model u none; classified (); scopes (); a4_facts ();
  lemma_atom u none s1 r1 QT.pd [QT.t0];
  assert (t (QT.p_ QT.t0) == false);
  lemma_atom u none s1 r1 (QT.wd "w1") [QT.t0];
  NR.lemma_truth_not PT.core_schema sb sc i s1 r1 R.not_decl (QT.w_ "w1");
  assert (t (QT.neg (QT.w_ "w1")) == true);
  NR.lemma_truth_nary PT.core_schema sb sc i s1 r1 (BR.connective_decl BR.Disjunction QT.a4_lits) QT.a4_lits B.Or;
  assert (L.map B.Atom QT.a4_lits == B.Atom (QT.neg (QT.w_ "w1")) :: L.map B.Atom (L.tl QT.a4_lits));
  assert (B.geval_args t B.Or (L.map B.Atom QT.a4_lits) ==
          B.combine B.Or (t (QT.neg (QT.w_ "w1"))) (B.geval_args t B.Or (L.map B.Atom (L.tl QT.a4_lits))));
  assert (t QT.a4_o == true);
  NR.lemma_truth_not PT.core_schema sb sc i s1 r1 R.not_decl QT.a4_o;
  NR.lemma_truth_not PT.core_schema sb sc i s1 r1 R.not_decl (QT.p_ QT.t0);
  T.lemma_boolean_equality_at PT.core_schema sb sc i s1 r1 (QT.p_ QT.t0) (QT.neg QT.a4_o);
  assert (t QT.a4_l == true);
  T.lemma_boolean_equality_at PT.core_schema sb sc i s1 r1 QT.a4_o (QT.p_ QT.t0);
  assert (t QT.b13_r == false);
  T.lemma_boolean_equality_at PT.core_schema sb sc i s1 r1 (QT.neg QT.a4_o) (QT.neg (QT.p_ QT.t0));
  assert (t QT.b13_inner_r == false);
  T.lemma_boolean_equality_at PT.core_schema sb sc i s1 r1 QT.a4_l QT.b13_r;
  T.lemma_boolean_equality_at PT.core_schema sb sc i s1 r1 QT.a4_l QT.b13_inner_r

(* ---------------------------------------------------------------------- *)
(* D9 B14 (regrouping mutants) and the A6 regroupings in root models       *)
(* ---------------------------------------------------------------------- *)

(* The leaf scope [Term] of the A6/B14 certificates and one environment. *)
let leaf_scope : list sort = L.rev [QT.term] @ []

let leaf_env (u:TR.uninterpreted) : V.environment (TR.carrier u) (S.signature PT.core_schema) leaf_scope =
  V.extend (S.signature PT.core_schema) [] (L.rev [QT.term]) (wterm u) (RD.empty_root u PT.core_schema)

(* The free Boolean constants named in `names` are true, all others false. *)
let among (names:list string) (f:func_decl) : bool = L.mem f.decl_name names

let lemma_g (u:TR.uninterpreted) (pick:func_decl -> bool) (name:string)
  : Lemma (requires TR.classify (S.signature PT.core_schema) (QT.symbol name [] bool_sort) == TR.Other)
          (ensures T.truth_at PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u pick) leaf_scope (leaf_env u)
                     (QT.g_ name) == pick (QT.symbol name [] bool_sort)) =
  assert (D.scoped leaf_scope (QT.g_ name));
  lemma_atom u pick leaf_scope (leaf_env u) (QT.symbol name [] bool_sort) []

let small_fold (t:expr -> GTot bool) (op:B.nary_op) (args:list expr) : GTot bool =
  match args with
  | [] -> B.neutral op
  | [a] -> t a
  | [a; b] ->
    (match op with B.And -> t a && t b | B.Or -> t a || t b | B.Xor -> t a <> t b)
  | [a; b; c] ->
    (match op with B.And -> t a && t b && t c | B.Or -> t a || t b || t c | B.Xor -> t a <> (t b <> t c))
  | [a; b; c; d] ->
    (match op with B.And -> t a && t b && t c && t d | B.Or -> t a || t b || t c || t d
     | B.Xor -> t a <> (t b <> (t c <> t d)))
  | _ -> NR.fold_truth t op args

let lemma_small_fold (t:expr -> GTot bool) (op:B.nary_op) (args:list expr)
  : Lemma (NR.fold_truth t op args == small_fold t op args) =
  match args with
  | [] -> ()
  | [a] -> assert_norm (NR.fold_truth t op [a] == small_fold t op [a])
  | [a; b] -> assert_norm (NR.fold_truth t op [a; b] == small_fold t op [a; b])
  | [a; b; c] -> assert_norm (NR.fold_truth t op [a; b; c] == small_fold t op [a; b; c])
  | [a; b; c; d] -> assert_norm (NR.fold_truth t op [a; b; c; d] == small_fold t op [a; b; c; d])
  | _ -> ()

(* A canonical n-ary node folds the truths of its arguments. *)
let lemma_node (u:TR.uninterpreted) (pick:func_decl -> bool) (f:func_decl) (args:list expr) (op:B.nary_op)
  : Lemma (requires D.scoped leaf_scope (App f args) /\ T.classify f == T.Nary op)
          (ensures (
            let t = T.truth_at PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u pick)
                      leaf_scope (leaf_env u) in
            t (App f args) == NR.fold_truth t op args /\
            t (App f args) ==
              (match args with
               | [] -> B.neutral op
               | [a] -> t a
               | [a; b] ->
                 (match op with B.And -> t a && t b | B.Or -> t a || t b | B.Xor -> t a <> t b)
               | [a; b; c] ->
                 (match op with B.And -> t a && t b && t c | B.Or -> t a || t b || t c
                  | B.Xor -> t a <> (t b <> t c))
               | [a; b; c; d] ->
                 (match op with B.And -> t a && t b && t c && t d | B.Or -> t a || t b || t c || t d
                  | B.Xor -> t a <> (t b <> (t c <> t d)))
               | _ -> NR.fold_truth t op args))) =
  NR.lemma_truth_nary PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u pick) leaf_scope (leaf_env u) f args op;
  NR.lemma_fold_atoms (T.truth_at PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u pick)
                         leaf_scope (leaf_env u)) op args;
  lemma_small_fold (T.truth_at PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u pick)
    leaf_scope (leaf_env u)) op args;
  ()

let g_classified ()
  : Lemma (TR.classify (S.signature PT.core_schema) (QT.symbol "g1" [] bool_sort) == TR.Other /\
           TR.classify (S.signature PT.core_schema) (QT.symbol "g2" [] bool_sort) == TR.Other /\
           TR.classify (S.signature PT.core_schema) (QT.symbol "g3" [] bool_sort) == TR.Other /\
           TR.classify (S.signature PT.core_schema) (QT.symbol "g4" [] bool_sort) == TR.Other /\
           TR.classify (S.signature PT.core_schema) QT.fake_or == TR.Other /\
           T.classify QT.xor_d == T.Nary B.Xor /\
           leaf_scope == [QT.term]) =
  assert_norm (TR.classify (S.signature PT.core_schema) (QT.symbol "g1" [] bool_sort) == TR.Other);
  assert_norm (TR.classify (S.signature PT.core_schema) (QT.symbol "g2" [] bool_sort) == TR.Other);
  assert_norm (TR.classify (S.signature PT.core_schema) (QT.symbol "g3" [] bool_sort) == TR.Other);
  assert_norm (TR.classify (S.signature PT.core_schema) (QT.symbol "g4" [] bool_sort) == TR.Other);
  assert_norm (TR.classify (S.signature PT.core_schema) QT.fake_or == TR.Other);
  assert_norm (T.classify QT.xor_d == T.Nary B.Xor);
  assert_norm (leaf_scope == [QT.term])

(* The atoms g1..g4 read `among names` in the model `among names`. *)
let lemma_gs (u:TR.uninterpreted) (names:list string)
  : Lemma (T.truth_at PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u (among names)) leaf_scope (leaf_env u)
             (QT.g_ "g1") == L.mem "g1" names /\
           T.truth_at PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u (among names)) leaf_scope (leaf_env u)
             (QT.g_ "g2") == L.mem "g2" names /\
           T.truth_at PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u (among names)) leaf_scope (leaf_env u)
             (QT.g_ "g3") == L.mem "g3" names /\
           T.truth_at PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u (among names)) leaf_scope (leaf_env u)
             (QT.g_ "g4") == L.mem "g4" names) =
  g_classified ();
  lemma_g u (among names) "g1"; lemma_g u (among names) "g2";
  lemma_g u (among names) "g3"; lemma_g u (among names) "g4"

(* The leaf equation `l = r` is false at the environment when its sides
   have opposite values there. *)
let lemma_leaf_false (u:TR.uninterpreted) (pick:func_decl -> bool) (l r:expr)
  : Lemma (requires D.scoped leaf_scope l /\ D.scoped leaf_scope r /\ get_sort l == bool_sort /\ get_sort r == bool_sort /\
                    st u pick leaf_scope (leaf_env u) l <> st u pick leaf_scope (leaf_env u) r)
          (ensures TR.root_model u PT.core_schema (model u pick) /\
                   not (st u pick leaf_scope (leaf_env u) (QT.eq l r))) =
  lemma_model u pick;
  T.lemma_boolean_equality_at PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u pick) leaf_scope (leaf_env u) l r

let g1 : expr = QT.g_ "g1"
let g2 : expr = QT.g_ "g2"
let g3 : expr = QT.g_ "g3"
let g4 : expr = QT.g_ "g4"

let b14_facts ()
  : Lemma (QT.b14_or3 == QT.mk_or [g1; g2; g3] /\
           QT.b14_dropped == (QT.b14_or3, QT.mk_or [QT.mk_or [g1; g2]]) /\
           QT.b14_extra == (QT.mk_or [g1; g2], QT.mk_or [QT.mk_or [g1; g2]; g3]) /\
           QT.b14_swapped == (QT.mk_or [g1; g2; g3; g4], QT.mk_or [QT.mk_and [g1; g2]; QT.mk_or [g3; g4]]) /\
           QT.b14_counterfeit == (QT.b14_or3, QT.mk_or [App QT.fake_or [g1; g2]; g3]) /\
           QT.b14_xor == (QT.b14_or3, QT.mk_or [App QT.xor_d [g1; g2]; g3]) /\
           QT.b14_polarity == (QT.b14_or3, QT.mk_or [QT.mk_or [g1; QT.neg g2]; g3]) /\
           QT.b14_wrong_atom == (QT.b14_or3, QT.mk_or [QT.mk_or [g1; g2]; g4]) /\
           QT.b14_empty == (QT.mk_or [], QT.mk_and []) /\
           T.classify (BR.connective_decl BR.Disjunction [g1; g2; g3]) == T.Nary B.Or /\
           T.classify (BR.connective_decl BR.Disjunction [g1; g2; g3; g4]) == T.Nary B.Or /\
           T.classify (BR.connective_decl BR.Disjunction [g1; g2]) == T.Nary B.Or /\
           T.classify (BR.connective_decl BR.Disjunction [g3; g4]) == T.Nary B.Or /\
           T.classify (BR.connective_decl BR.Conjunction [g1; g2]) == T.Nary B.And /\
           T.classify (BR.connective_decl BR.Disjunction [QT.mk_or [g1; g2]]) == T.Nary B.Or /\
           T.classify (BR.connective_decl BR.Disjunction [QT.mk_or [g1; g2]; g3]) == T.Nary B.Or /\
           T.classify (BR.connective_decl BR.Disjunction [QT.mk_or [g1; g2]; g4]) == T.Nary B.Or /\
           T.classify (BR.connective_decl BR.Disjunction [QT.mk_and [g1; g2]; QT.mk_or [g3; g4]]) == T.Nary B.Or /\
           T.classify (BR.connective_decl BR.Disjunction [App QT.fake_or [g1; g2]; g3]) == T.Nary B.Or /\
           T.classify (BR.connective_decl BR.Disjunction [App QT.xor_d [g1; g2]; g3]) == T.Nary B.Or /\
           T.classify (BR.connective_decl BR.Disjunction [g1; QT.neg g2]) == T.Nary B.Or /\
           T.classify (BR.connective_decl BR.Disjunction [QT.mk_or [g1; QT.neg g2]; g3]) == T.Nary B.Or /\
           T.classify (BR.connective_decl BR.Disjunction []) == T.Nary B.Or /\
           T.classify (BR.connective_decl BR.Conjunction []) == T.Nary B.And /\
           D.scoped leaf_scope (QT.mk_or [g1; g2; g3]) /\ D.scoped leaf_scope (QT.mk_or [g1; g2; g3; g4]) /\
           D.scoped leaf_scope (QT.mk_or [QT.mk_or [g1; g2]]) /\ D.scoped leaf_scope (QT.mk_or [QT.mk_or [g1; g2]; g3]) /\
           D.scoped leaf_scope (QT.mk_or [QT.mk_or [g1; g2]; g4]) /\
           D.scoped leaf_scope (QT.mk_or [QT.mk_and [g1; g2]; QT.mk_or [g3; g4]]) /\
           D.scoped leaf_scope (QT.mk_or [App QT.fake_or [g1; g2]; g3]) /\
           D.scoped leaf_scope (QT.mk_or [App QT.xor_d [g1; g2]; g3]) /\
           D.scoped leaf_scope (QT.mk_or [QT.mk_or [g1; QT.neg g2]; g3]) /\
           D.scoped leaf_scope (QT.mk_or []) /\ D.scoped leaf_scope (QT.mk_and []) /\
           D.scoped leaf_scope (QT.mk_or [g1; g2]) /\ D.scoped leaf_scope (QT.mk_or [g3; g4]) /\
           D.scoped leaf_scope (QT.mk_and [g1; g2]) /\ D.scoped leaf_scope (App QT.fake_or [g1; g2]) /\
           D.scoped leaf_scope (App QT.xor_d [g1; g2]) /\ D.scoped leaf_scope (QT.mk_or [g1; QT.neg g2]) /\
           D.scoped leaf_scope (QT.neg g2)) =
  assert_norm (QT.b14_or3 == QT.mk_or [g1; g2; g3]);
  assert_norm (QT.b14_dropped == (QT.b14_or3, QT.mk_or [QT.mk_or [g1; g2]]));
  assert_norm (QT.b14_extra == (QT.mk_or [g1; g2], QT.mk_or [QT.mk_or [g1; g2]; g3]));
  assert_norm (QT.b14_swapped == (QT.mk_or [g1; g2; g3; g4], QT.mk_or [QT.mk_and [g1; g2]; QT.mk_or [g3; g4]]));
  assert_norm (QT.b14_counterfeit == (QT.b14_or3, QT.mk_or [App QT.fake_or [g1; g2]; g3]));
  assert_norm (QT.b14_xor == (QT.b14_or3, QT.mk_or [App QT.xor_d [g1; g2]; g3]));
  assert_norm (QT.b14_polarity == (QT.b14_or3, QT.mk_or [QT.mk_or [g1; QT.neg g2]; g3]));
  assert_norm (QT.b14_wrong_atom == (QT.b14_or3, QT.mk_or [QT.mk_or [g1; g2]; g4]));
  assert_norm (QT.b14_empty == (QT.mk_or [], QT.mk_and []));
  assert_norm (T.classify (BR.connective_decl BR.Disjunction [g1; g2; g3]) == T.Nary B.Or);
  assert_norm (T.classify (BR.connective_decl BR.Disjunction [g1; g2; g3; g4]) == T.Nary B.Or);
  assert_norm (T.classify (BR.connective_decl BR.Disjunction [g1; g2]) == T.Nary B.Or);
  assert_norm (T.classify (BR.connective_decl BR.Disjunction [g3; g4]) == T.Nary B.Or);
  assert_norm (T.classify (BR.connective_decl BR.Conjunction [g1; g2]) == T.Nary B.And);
  assert_norm (T.classify (BR.connective_decl BR.Disjunction [QT.mk_or [g1; g2]]) == T.Nary B.Or);
  assert_norm (T.classify (BR.connective_decl BR.Disjunction [QT.mk_or [g1; g2]; g3]) == T.Nary B.Or);
  assert_norm (T.classify (BR.connective_decl BR.Disjunction [QT.mk_or [g1; g2]; g4]) == T.Nary B.Or);
  assert_norm (T.classify (BR.connective_decl BR.Disjunction [QT.mk_and [g1; g2]; QT.mk_or [g3; g4]]) == T.Nary B.Or);
  assert_norm (T.classify (BR.connective_decl BR.Disjunction [App QT.fake_or [g1; g2]; g3]) == T.Nary B.Or);
  assert_norm (T.classify (BR.connective_decl BR.Disjunction [App QT.xor_d [g1; g2]; g3]) == T.Nary B.Or);
  assert_norm (T.classify (BR.connective_decl BR.Disjunction [g1; QT.neg g2]) == T.Nary B.Or);
  assert_norm (T.classify (BR.connective_decl BR.Disjunction [QT.mk_or [g1; QT.neg g2]; g3]) == T.Nary B.Or);
  assert_norm (T.classify (BR.connective_decl BR.Disjunction []) == T.Nary B.Or);
  assert_norm (T.classify (BR.connective_decl BR.Conjunction []) == T.Nary B.And);
  assert_norm (D.scoped leaf_scope (QT.mk_or [g1; g2; g3]) /\ D.scoped leaf_scope (QT.mk_or [g1; g2; g3; g4]));
  assert_norm (D.scoped leaf_scope (QT.mk_or [QT.mk_or [g1; g2]]) /\
               D.scoped leaf_scope (QT.mk_or [QT.mk_or [g1; g2]; g3]));
  assert_norm (D.scoped leaf_scope (QT.mk_or [QT.mk_or [g1; g2]; g4]) /\
               D.scoped leaf_scope (QT.mk_or [QT.mk_and [g1; g2]; QT.mk_or [g3; g4]]));
  assert_norm (D.scoped leaf_scope (QT.mk_or [App QT.fake_or [g1; g2]; g3]) /\
               D.scoped leaf_scope (QT.mk_or [App QT.xor_d [g1; g2]; g3]));
  assert_norm (D.scoped leaf_scope (QT.mk_or [QT.mk_or [g1; QT.neg g2]; g3]) /\
               D.scoped leaf_scope (QT.mk_or []) /\ D.scoped leaf_scope (QT.mk_and []));
  assert_norm (D.scoped leaf_scope (QT.mk_or [g1; g2]) /\ D.scoped leaf_scope (QT.mk_or [g3; g4]));
  assert_norm (D.scoped leaf_scope (QT.mk_and [g1; g2]) /\ D.scoped leaf_scope (App QT.fake_or [g1; g2]));
  assert_norm (D.scoped leaf_scope (App QT.xor_d [g1; g2]) /\ D.scoped leaf_scope (QT.mk_or [g1; QT.neg g2]));
  assert_norm (D.scoped leaf_scope (QT.neg g2))

(* Each B14 mutant leaf, in a standard root model of every u, at an
   environment of its scope [Term]: the two sides have OPPOSITE values, so
   the refused leaf equation is false there. *)
let st9 (u:TR.uninterpreted) (names:list string) (e:expr) : GTot bool =
  st u (among names) leaf_scope (leaf_env u) e

let d9_dropped_extra_wrong (u:TR.uninterpreted)
  : Lemma (st9 u ["g3"] (fst QT.b14_dropped) == true /\ st9 u ["g3"] (snd QT.b14_dropped) == false /\
           st9 u ["g3"] (fst QT.b14_extra) == false /\ st9 u ["g3"] (snd QT.b14_extra) == true /\
           st9 u ["g3"] (fst QT.b14_wrong_atom) == true /\ st9 u ["g3"] (snd QT.b14_wrong_atom) == false) =
  let n = ["g3"] in
  let p = among n in
  let t = T.truth_at PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u p) leaf_scope (leaf_env u) in
  assert_norm (L.mem "g1" n == false /\ L.mem "g2" n == false /\ L.mem "g3" n == true /\ L.mem "g4" n == false);
  b14_facts (); lemma_gs u n;
  assert (t g1 == false /\ t g2 == false /\ t g3 == true /\ t g4 == false);
  lemma_node u p (BR.connective_decl BR.Disjunction [g1; g2; g3]) [g1; g2; g3] B.Or;
  assert (st9 u n (QT.mk_or [g1; g2; g3]) == true);
  lemma_node u p (BR.connective_decl BR.Disjunction [g1; g2]) [g1; g2] B.Or;
  assert (st9 u n (QT.mk_or [g1; g2]) == false);
  lemma_node u p (BR.connective_decl BR.Disjunction [QT.mk_or [g1; g2]]) [QT.mk_or [g1; g2]] B.Or;
  assert (st9 u n (QT.mk_or [QT.mk_or [g1; g2]]) == false);
  lemma_node u p (BR.connective_decl BR.Disjunction [QT.mk_or [g1; g2]; g3]) [QT.mk_or [g1; g2]; g3] B.Or;
  assert (st9 u n (QT.mk_or [QT.mk_or [g1; g2]; g3]) == true);
  lemma_node u p (BR.connective_decl BR.Disjunction [QT.mk_or [g1; g2]; g4]) [QT.mk_or [g1; g2]; g4] B.Or;
  ()

let d9_swapped_counterfeit (u:TR.uninterpreted)
  : Lemma (st9 u ["g1"] (fst QT.b14_swapped) == true /\ st9 u ["g1"] (snd QT.b14_swapped) == false /\
           st9 u ["g1"] (fst QT.b14_counterfeit) == true /\ st9 u ["g1"] (snd QT.b14_counterfeit) == false) =
  let n = ["g1"] in
  let p = among n in
  let t = T.truth_at PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u p) leaf_scope (leaf_env u) in
  assert_norm (L.mem "g1" n == true /\ L.mem "g2" n == false /\ L.mem "g3" n == false /\ L.mem "g4" n == false);
  assert_norm (among n QT.fake_or == false);
  b14_facts (); lemma_gs u n; g_classified ();
  assert (t g1 == true /\ t g2 == false /\ t g3 == false /\ t g4 == false);
  lemma_node u p (BR.connective_decl BR.Disjunction [g1; g2; g3; g4]) [g1; g2; g3; g4] B.Or;
  assert (st9 u n (QT.mk_or [g1; g2; g3; g4]) == true);
  lemma_node u p (BR.connective_decl BR.Conjunction [g1; g2]) [g1; g2] B.And;
  assert (st9 u n (QT.mk_and [g1; g2]) == false);
  lemma_node u p (BR.connective_decl BR.Disjunction [g3; g4]) [g3; g4] B.Or;
  assert (st9 u n (QT.mk_or [g3; g4]) == false);
  lemma_node u p (BR.connective_decl BR.Disjunction [QT.mk_and [g1; g2]; QT.mk_or [g3; g4]])
    [QT.mk_and [g1; g2]; QT.mk_or [g3; g4]] B.Or;
  assert (st9 u n (QT.mk_or [QT.mk_and [g1; g2]; QT.mk_or [g3; g4]]) == false);
  lemma_node u p (BR.connective_decl BR.Disjunction [g1; g2; g3]) [g1; g2; g3] B.Or;
  assert (st9 u n (QT.mk_or [g1; g2; g3]) == true);
  lemma_atom u p leaf_scope (leaf_env u) QT.fake_or [g1; g2];
  lemma_node u p (BR.connective_decl BR.Disjunction [App QT.fake_or [g1; g2]; g3]) [App QT.fake_or [g1; g2]; g3] B.Or;
  assert (st9 u n (QT.mk_or [App QT.fake_or [g1; g2]; g3]) == false)

let d9_xor (u:TR.uninterpreted)
  : Lemma (st9 u ["g1"; "g2"] (fst QT.b14_xor) == true /\ st9 u ["g1"; "g2"] (snd QT.b14_xor) == false) =
  let n = ["g1"; "g2"] in
  let p = among n in
  let t = T.truth_at PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u p) leaf_scope (leaf_env u) in
  assert_norm (L.mem "g1" n == true /\ L.mem "g2" n == true /\ L.mem "g3" n == false);
  b14_facts (); lemma_gs u n; g_classified ();
  assert (t g1 == true /\ t g2 == true /\ t g3 == false);
  lemma_node u p (BR.connective_decl BR.Disjunction [g1; g2; g3]) [g1; g2; g3] B.Or;
  assert (st9 u n (QT.mk_or [g1; g2; g3]) == true);
  lemma_node u p QT.xor_d [g1; g2] B.Xor;
  assert (st9 u n (App QT.xor_d [g1; g2]) == false);
  lemma_node u p (BR.connective_decl BR.Disjunction [App QT.xor_d [g1; g2]; g3]) [App QT.xor_d [g1; g2]; g3] B.Or;
  ()

let d9_polarity (u:TR.uninterpreted)
  : Lemma (st9 u ["g2"] (fst QT.b14_polarity) == true /\ st9 u ["g2"] (snd QT.b14_polarity) == false) =
  let n = ["g2"] in
  let p = among n in
  let t = T.truth_at PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u p) leaf_scope (leaf_env u) in
  assert_norm (L.mem "g1" n == false /\ L.mem "g2" n == true /\ L.mem "g3" n == false);
  assert_norm (T.classify R.not_decl == T.Negation);
  b14_facts (); lemma_gs u n;
  assert (t g1 == false /\ t g2 == true /\ t g3 == false);
  NR.lemma_truth_not PT.core_schema (TR.booleans u) (SR.root_scalars u) (model u p) leaf_scope (leaf_env u) R.not_decl g2;
  lemma_node u p (BR.connective_decl BR.Disjunction [g1; g2; g3]) [g1; g2; g3] B.Or;
  lemma_node u p (BR.connective_decl BR.Disjunction [g1; QT.neg g2]) [g1; QT.neg g2] B.Or;
  lemma_node u p (BR.connective_decl BR.Disjunction [QT.mk_or [g1; QT.neg g2]; g3]) [QT.mk_or [g1; QT.neg g2]; g3] B.Or

let d9_empty (u:TR.uninterpreted)
  : Lemma (st9 u [] (fst QT.b14_empty) == false /\ st9 u [] (snd QT.b14_empty) == true) =
  b14_facts ();
  lemma_node u (among []) (BR.connective_decl BR.Disjunction []) [] B.Or;
  lemma_node u (among []) (BR.connective_decl BR.Conjunction []) [] B.And

(* Hence every refused B14 leaf equation is FALSE at that environment of
   its assigned scope. *)
let d9_regrouping_mutants (u:TR.uninterpreted)
  : Lemma (not (st9 u ["g3"] (QT.eq (fst QT.b14_dropped) (snd QT.b14_dropped))) /\
           not (st9 u ["g3"] (QT.eq (fst QT.b14_extra) (snd QT.b14_extra))) /\
           not (st9 u ["g1"] (QT.eq (fst QT.b14_swapped) (snd QT.b14_swapped))) /\
           not (st9 u ["g1"] (QT.eq (fst QT.b14_counterfeit) (snd QT.b14_counterfeit))) /\
           not (st9 u ["g1"; "g2"] (QT.eq (fst QT.b14_xor) (snd QT.b14_xor))) /\
           not (st9 u ["g2"] (QT.eq (fst QT.b14_polarity) (snd QT.b14_polarity))) /\
           not (st9 u ["g3"] (QT.eq (fst QT.b14_wrong_atom) (snd QT.b14_wrong_atom))) /\
           not (st9 u [] (QT.eq (fst QT.b14_empty) (snd QT.b14_empty)))) =
  b14_facts ();
  d9_dropped_extra_wrong u; d9_swapped_counterfeit u; d9_xor u; d9_polarity u; d9_empty u;
  lemma_leaf_false u (among ["g3"]) (fst QT.b14_dropped) (snd QT.b14_dropped);
  lemma_leaf_false u (among ["g3"]) (fst QT.b14_extra) (snd QT.b14_extra);
  lemma_leaf_false u (among ["g1"]) (fst QT.b14_swapped) (snd QT.b14_swapped);
  lemma_leaf_false u (among ["g1"]) (fst QT.b14_counterfeit) (snd QT.b14_counterfeit);
  lemma_leaf_false u (among ["g1"; "g2"]) (fst QT.b14_xor) (snd QT.b14_xor);
  lemma_leaf_false u (among ["g2"]) (fst QT.b14_polarity) (snd QT.b14_polarity);
  lemma_leaf_false u (among ["g3"]) (fst QT.b14_wrong_atom) (snd QT.b14_wrong_atom);
  lemma_leaf_false u (among []) (fst QT.b14_empty) (snd QT.b14_empty)

(* The A6 Base-1 shape in the root models: in EVERY root model, at EVERY
   typed environment of the leaf scope [Term], both sides have one ROOT
   truth value (the Sorted truth over the root scalars of the same
   interpretation, which A6's every-Sorted-model theorem equates, agrees
   with its root truth: Z3.Semantics.Agreement.lemma_truth_agreement). *)
let rtruth_in (u:TR.uninterpreted) (i:TR.interp u PT.core_schema) (scope:list sort)
              (rho:V.environment (TR.carrier u) (S.signature PT.core_schema) scope) (e:expr) : GTot bool =
  D.scoped scope e && get_sort e = bool_sort &&
  TR.truth PT.core_schema (V.evaluate (S.signature PT.core_schema) i scope rho e)

let d9_a6_root (u:TR.uninterpreted) (i:TR.interp u PT.core_schema)
               (rho:V.environment (TR.carrier u) (S.signature PT.core_schema) [QT.term])
  : Lemma (requires TR.root_model u PT.core_schema i)
          (ensures rtruth_in u i [QT.term] rho QT.a6_l == rtruth_in u i [QT.term] rho QT.a6_r) =
  QT.a6_valid PT.core_schema (TR.booleans u) (SR.root_scalars u) i rho;
  assert_norm (D.scoped [QT.term] QT.a6_l /\ D.scoped [QT.term] QT.a6_r /\
               get_sort QT.a6_l == bool_sort /\ get_sort QT.a6_r == bool_sort);
  NR.lemma_same_at PT.core_schema (TR.booleans u) (SR.root_scalars u) i [QT.term] rho QT.a6_l QT.a6_r;
  SR.lemma_truth_agreement u PT.core_schema i [QT.term] rho QT.a6_l;
  SR.lemma_truth_agreement u PT.core_schema i [QT.term] rho QT.a6_r

(* ---------------------------------------------------------------------- *)
(* D10 B16 (ITE law mutants): opposite values at an environment of [Term; Term] *)
(* ---------------------------------------------------------------------- *)

(* The model: every uninterpreted sort has the two values of bool (`two`),
   the B16 leaf scope [Term; Term] reads x = Var 0 as true and y = Var 1 as
   false, and the free Boolean atoms named in `names` are true. The sides'
   values are read with the Sorted ITE semantics (NR.lemma_value_ite, the
   interpretation the replay theorem uses) over the root scalars of the
   standard root model; each refused, well-typed canonical mutant has its
   two sides at OPPOSITE values there, so its leaf equation is false. The
   counterfeit-`if` mutants of B16 are not read here: a free `if` is a
   model choice, so only their refusal (B16) is asserted. *)
let two : TR.uninterpreted = { TR.sort_carrier = (fun _ -> bool); TR.inhabitant = (fun _ -> false) }

let s2 : list sort = QT.scope2 @ []

let tval (b:bool) : V.value (TR.carrier two) (S.signature PT.core_schema) QT.term =
  assert_norm (not (V.datatype_sort (S.signature PT.core_schema) QT.term));
  assert_norm (TR.carrier two QT.term == bool);
  TR.make #two #(S.signature PT.core_schema) QT.term b

let env2 : V.environment (TR.carrier two) (S.signature PT.core_schema) s2 =
  assert_norm (V.fields_have_sorts (S.signature PT.core_schema) QT.scope2 [tval true; tval false]);
  V.extend (S.signature PT.core_schema) [] QT.scope2 [tval true; tval false] (RD.empty_root two PT.core_schema)

let ev (names:list string) (e:expr) : GTot (option (V.tree (TR.carrier two))) =
  if D.scoped s2 e
  then Some (T.evaluate_at PT.core_schema (TR.booleans two) (SR.root_scalars two) (model two (among names)) s2 env2 e)
  else None

let st10 (names:list string) (e:expr) : GTot bool = st two (among names) s2 env2 e

let it (c x y:expr) : expr = App (T.ite_decl QT.term) [c; x; y]

let d10_facts ()
  : Lemma (s2 == [QT.term; QT.term] /\ T.classify (T.ite_decl QT.term) == T.Choice QT.term /\
           TR.classify (S.signature PT.core_schema) (QT.symbol "c1" [] bool_sort) == TR.Other /\
           TR.classify (S.signature PT.core_schema) (QT.symbol "c2" [] bool_sort) == TR.Other /\
           TR.classify (S.signature PT.core_schema) (QT.symbol "c3" [] bool_sort) == TR.Other /\
           TR.classify (S.signature PT.core_schema) QT.fake_or == TR.Other /\
           TR.classify (S.signature PT.core_schema) QT.fake_not == TR.Other /\
           T.classify (BR.connective_decl BR.Disjunction [QT.mc1; QT.mc2]) == T.Nary B.Or /\
           T.classify (BR.connective_decl BR.Conjunction [QT.mc1; QT.mc2]) == T.Nary B.And /\
           T.classify (BR.connective_decl BR.Conjunction [QT.mc1; QT.mc3]) == T.Nary B.And /\
           T.classify QT.xor_d == T.Nary B.Xor /\ T.classify R.not_decl == T.Negation /\
           QT.b16_swapped == (it QT.mc1 QT.t0 (it QT.mc2 QT.t0 QT.t1), it (QT.mk_or [QT.mc1; QT.mc2]) QT.t1 QT.t0) /\
           QT.b16_guard == (it (QT.neg QT.mc1) QT.t0 QT.t1, it QT.mc1 QT.t0 QT.t1) /\
           QT.b16_then_and == (it QT.mc1 QT.t0 (it QT.mc2 QT.t0 QT.t1), it (QT.mk_and [QT.mc1; QT.mc2]) QT.t0 QT.t1) /\
           QT.b16_else_or == (it QT.mc1 (it QT.mc2 QT.t0 QT.t1) QT.t1, it (QT.mk_or [QT.mc1; QT.mc2]) QT.t0 QT.t1) /\
           QT.b16_xor == (it QT.mc1 QT.t0 (it QT.mc2 QT.t0 QT.t1), it (App QT.xor_d [QT.mc1; QT.mc2]) QT.t0 QT.t1) /\
           QT.b16_twin_or == (it QT.mc1 QT.t0 (it QT.mc2 QT.t0 QT.t1), it (App QT.fake_or [QT.mc1; QT.mc2]) QT.t0 QT.t1) /\
           QT.b16_twin_not == (it (App QT.fake_not [QT.mc1]) QT.t0 QT.t1, it QT.mc1 QT.t1 QT.t0) /\
           QT.b16_dropped == (it (QT.mk_and [QT.mc1; QT.mc3]) (it QT.mc2 QT.t0 QT.t1) QT.t1,
                              it (QT.mk_and [QT.mc1; QT.mc2]) QT.t0 QT.t1) /\
           QT.b16_capture == (it (QT.neg QT.mc1) QT.t0 QT.t1, it QT.mc1 QT.t1 QT.t1) /\
           D.scoped s2 (fst QT.b16_swapped) /\ D.scoped s2 (snd QT.b16_swapped) /\
           D.scoped s2 (fst QT.b16_guard) /\ D.scoped s2 (snd QT.b16_guard) /\
           D.scoped s2 (snd QT.b16_then_and) /\ D.scoped s2 (fst QT.b16_else_or) /\ D.scoped s2 (snd QT.b16_else_or) /\
           D.scoped s2 (snd QT.b16_xor) /\ D.scoped s2 (snd QT.b16_twin_or) /\
           D.scoped s2 (fst QT.b16_twin_not) /\ D.scoped s2 (snd QT.b16_twin_not) /\
           D.scoped s2 (fst QT.b16_dropped) /\ D.scoped s2 (snd QT.b16_dropped) /\ D.scoped s2 (snd QT.b16_capture)) =
  assert_norm (s2 == [QT.term; QT.term] /\ T.classify (T.ite_decl QT.term) == T.Choice QT.term);
  assert_norm (TR.classify (S.signature PT.core_schema) (QT.symbol "c1" [] bool_sort) == TR.Other /\
               TR.classify (S.signature PT.core_schema) (QT.symbol "c2" [] bool_sort) == TR.Other /\
               TR.classify (S.signature PT.core_schema) (QT.symbol "c3" [] bool_sort) == TR.Other);
  assert_norm (TR.classify (S.signature PT.core_schema) QT.fake_or == TR.Other /\
               TR.classify (S.signature PT.core_schema) QT.fake_not == TR.Other);
  assert_norm (T.classify (BR.connective_decl BR.Disjunction [QT.mc1; QT.mc2]) == T.Nary B.Or /\
               T.classify (BR.connective_decl BR.Conjunction [QT.mc1; QT.mc2]) == T.Nary B.And /\
               T.classify (BR.connective_decl BR.Conjunction [QT.mc1; QT.mc3]) == T.Nary B.And);
  assert_norm (T.classify QT.xor_d == T.Nary B.Xor /\ T.classify R.not_decl == T.Negation);
  assert_norm (QT.b16_swapped == (it QT.mc1 QT.t0 (it QT.mc2 QT.t0 QT.t1), it (QT.mk_or [QT.mc1; QT.mc2]) QT.t1 QT.t0));
  assert_norm (QT.b16_guard == (it (QT.neg QT.mc1) QT.t0 QT.t1, it QT.mc1 QT.t0 QT.t1));
  assert_norm (QT.b16_then_and == (it QT.mc1 QT.t0 (it QT.mc2 QT.t0 QT.t1), it (QT.mk_and [QT.mc1; QT.mc2]) QT.t0 QT.t1));
  assert_norm (QT.b16_else_or == (it QT.mc1 (it QT.mc2 QT.t0 QT.t1) QT.t1, it (QT.mk_or [QT.mc1; QT.mc2]) QT.t0 QT.t1));
  assert_norm (QT.b16_xor == (it QT.mc1 QT.t0 (it QT.mc2 QT.t0 QT.t1), it (App QT.xor_d [QT.mc1; QT.mc2]) QT.t0 QT.t1));
  assert_norm (QT.b16_twin_or ==
               (it QT.mc1 QT.t0 (it QT.mc2 QT.t0 QT.t1), it (App QT.fake_or [QT.mc1; QT.mc2]) QT.t0 QT.t1));
  assert_norm (QT.b16_twin_not == (it (App QT.fake_not [QT.mc1]) QT.t0 QT.t1, it QT.mc1 QT.t1 QT.t0));
  assert_norm (QT.b16_dropped == (it (QT.mk_and [QT.mc1; QT.mc3]) (it QT.mc2 QT.t0 QT.t1) QT.t1,
                                  it (QT.mk_and [QT.mc1; QT.mc2]) QT.t0 QT.t1));
  assert_norm (QT.b16_capture == (it (QT.neg QT.mc1) QT.t0 QT.t1, it QT.mc1 QT.t1 QT.t1));
  assert_norm (D.scoped s2 (fst QT.b16_swapped) /\ D.scoped s2 (snd QT.b16_swapped) /\
               D.scoped s2 (fst QT.b16_guard) /\ D.scoped s2 (snd QT.b16_guard));
  assert_norm (D.scoped s2 (snd QT.b16_then_and) /\ D.scoped s2 (fst QT.b16_else_or) /\
               D.scoped s2 (snd QT.b16_else_or) /\ D.scoped s2 (snd QT.b16_xor) /\ D.scoped s2 (snd QT.b16_twin_or));
  assert_norm (D.scoped s2 (fst QT.b16_twin_not) /\ D.scoped s2 (snd QT.b16_twin_not) /\
               D.scoped s2 (fst QT.b16_dropped) /\ D.scoped s2 (snd QT.b16_dropped) /\ D.scoped s2 (snd QT.b16_capture))

let lemma_vars2 (names:list string)
  : Lemma (ev names QT.t0 == Some (tval true) /\ ev names QT.t1 == Some (tval false)) =
  assert_norm (D.scoped s2 QT.t0 /\ D.scoped s2 QT.t1);
  assert_norm (env2 0 == tval true /\ env2 1 == tval false)

let lemma_c10 (names:list string) (name:string)
  : Lemma (requires TR.classify (S.signature PT.core_schema) (QT.symbol name [] bool_sort) == TR.Other)
          (ensures st10 names (QT.c_ name) == L.mem name names) =
  assert_norm (D.scoped s2 (QT.c_ name));
  lemma_atom two (among names) s2 env2 (QT.symbol name [] bool_sort) []

let value_it (names:list string) (c x y:expr)
  : Lemma (requires D.scoped s2 (it c x y))
          (ensures D.scoped s2 c /\ D.scoped s2 x /\ D.scoped s2 y /\
                   ev names (it c x y) == (if st10 names c then ev names x else ev names y)) =
  assert_norm (T.classify (T.ite_decl QT.term) == T.Choice QT.term);
  NR.lemma_value_ite PT.core_schema (TR.booleans two) (SR.root_scalars two) (model two (among names)) s2 env2
    (T.ite_decl QT.term) c x y

let binary (names:list string) (f:func_decl) (a b:expr) (op:B.nary_op)
  : Lemma (requires D.scoped s2 (App f [a; b]) /\ T.classify f == T.Nary op)
          (ensures st10 names (App f [a; b]) == B.combine op (st10 names a) (B.combine op (st10 names b) (B.neutral op))) =
  NR.lemma_truth_or2 PT.core_schema (TR.booleans two) (SR.root_scalars two) (model two (among names)) s2 env2 f a b op

let negation (names:list string) (a:expr)
  : Lemma (requires D.scoped s2 (QT.neg a))
          (ensures st10 names (QT.neg a) == not (st10 names a)) =
  assert_norm (T.classify R.not_decl == T.Negation);
  NR.lemma_truth_not PT.core_schema (TR.booleans two) (SR.root_scalars two) (model two (among names)) s2 env2 R.not_decl a

(* The leaf equation is false where its sides have opposite values. *)
let lemma_opposite (names:list string) (l r:expr) (a:bool)
  : Lemma (requires D.scoped s2 l /\ D.scoped s2 r /\ get_sort l == get_sort r /\
                    ev names l == Some (tval a) /\ ev names r == Some (tval (not a)))
          (ensures not (st10 names (QT.eq l r))) =
  T.lemma_equality_at PT.core_schema (TR.booleans two) (SR.root_scalars two) (model two (among names)) s2 env2 l r

let d10_swapped ()
  : Lemma (not (st10 ["c1"] (QT.eq (fst QT.b16_swapped) (snd QT.b16_swapped)))) =
  d10_facts ();
  assert_norm (L.mem "c1" ["c1"] == true /\ L.mem "c2" ["c1"] == false);
  lemma_vars2 ["c1"]; lemma_c10 ["c1"] "c1"; lemma_c10 ["c1"] "c2";
  value_it ["c1"] QT.mc1 QT.t0 (it QT.mc2 QT.t0 QT.t1);
  value_it ["c1"] (QT.mk_or [QT.mc1; QT.mc2]) QT.t1 QT.t0;
  binary ["c1"] (BR.connective_decl BR.Disjunction [QT.mc1; QT.mc2]) QT.mc1 QT.mc2 B.Or;
  lemma_opposite ["c1"] (fst QT.b16_swapped) (snd QT.b16_swapped) true

let d10_then_and ()
  : Lemma (not (st10 ["c1"] (QT.eq (fst QT.b16_then_and) (snd QT.b16_then_and)))) =
  d10_facts ();
  assert_norm (L.mem "c1" ["c1"] == true /\ L.mem "c2" ["c1"] == false);
  lemma_vars2 ["c1"]; lemma_c10 ["c1"] "c1"; lemma_c10 ["c1"] "c2";
  value_it ["c1"] QT.mc1 QT.t0 (it QT.mc2 QT.t0 QT.t1);
  value_it ["c1"] (QT.mk_and [QT.mc1; QT.mc2]) QT.t0 QT.t1;
  binary ["c1"] (BR.connective_decl BR.Conjunction [QT.mc1; QT.mc2]) QT.mc1 QT.mc2 B.And;
  lemma_opposite ["c1"] (fst QT.b16_then_and) (snd QT.b16_then_and) true

let d10_else_or ()
  : Lemma (not (st10 ["c2"] (QT.eq (fst QT.b16_else_or) (snd QT.b16_else_or)))) =
  d10_facts ();
  assert_norm (L.mem "c1" ["c2"] == false /\ L.mem "c2" ["c2"] == true);
  lemma_vars2 ["c2"]; lemma_c10 ["c2"] "c1"; lemma_c10 ["c2"] "c2";
  value_it ["c2"] QT.mc1 (it QT.mc2 QT.t0 QT.t1) QT.t1;
  value_it ["c2"] (QT.mk_or [QT.mc1; QT.mc2]) QT.t0 QT.t1;
  binary ["c2"] (BR.connective_decl BR.Disjunction [QT.mc1; QT.mc2]) QT.mc1 QT.mc2 B.Or;
  lemma_opposite ["c2"] (fst QT.b16_else_or) (snd QT.b16_else_or) false

let d10_xor ()
  : Lemma (not (st10 ["c1"; "c2"] (QT.eq (fst QT.b16_xor) (snd QT.b16_xor)))) =
  d10_facts ();
  assert_norm (L.mem "c1" ["c1"; "c2"] == true /\ L.mem "c2" ["c1"; "c2"] == true);
  lemma_vars2 ["c1"; "c2"]; lemma_c10 ["c1"; "c2"] "c1"; lemma_c10 ["c1"; "c2"] "c2";
  value_it ["c1"; "c2"] QT.mc1 QT.t0 (it QT.mc2 QT.t0 QT.t1);
  value_it ["c1"; "c2"] (App QT.xor_d [QT.mc1; QT.mc2]) QT.t0 QT.t1;
  binary ["c1"; "c2"] QT.xor_d QT.mc1 QT.mc2 B.Xor;
  lemma_opposite ["c1"; "c2"] (fst QT.b16_xor) (snd QT.b16_xor) true

let d10_twin_or ()
  : Lemma (not (st10 ["c1"] (QT.eq (fst QT.b16_twin_or) (snd QT.b16_twin_or)))) =
  d10_facts ();
  assert_norm (L.mem "c1" ["c1"] == true /\ among ["c1"] QT.fake_or == false);
  lemma_vars2 ["c1"]; lemma_c10 ["c1"] "c1";
  value_it ["c1"] QT.mc1 QT.t0 (it QT.mc2 QT.t0 QT.t1);
  value_it ["c1"] (App QT.fake_or [QT.mc1; QT.mc2]) QT.t0 QT.t1;
  lemma_atom two (among ["c1"]) s2 env2 QT.fake_or [QT.mc1; QT.mc2];
  lemma_opposite ["c1"] (fst QT.b16_twin_or) (snd QT.b16_twin_or) true

let d10_twin_not ()
  : Lemma (not (st10 [] (QT.eq (fst QT.b16_twin_not) (snd QT.b16_twin_not)))) =
  d10_facts ();
  assert_norm (L.mem "c1" [] == false /\ among [] QT.fake_not == false);
  lemma_vars2 []; lemma_c10 [] "c1";
  value_it [] (App QT.fake_not [QT.mc1]) QT.t0 QT.t1;
  value_it [] QT.mc1 QT.t1 QT.t0;
  lemma_atom two (among []) s2 env2 QT.fake_not [QT.mc1];
  lemma_opposite [] (fst QT.b16_twin_not) (snd QT.b16_twin_not) false

let d10_guard ()
  : Lemma (not (st10 ["c1"] (QT.eq (fst QT.b16_guard) (snd QT.b16_guard)))) =
  d10_facts ();
  assert_norm (L.mem "c1" ["c1"] == true);
  lemma_vars2 ["c1"]; lemma_c10 ["c1"] "c1";
  value_it ["c1"] (QT.neg QT.mc1) QT.t0 QT.t1;
  value_it ["c1"] QT.mc1 QT.t0 QT.t1;
  negation ["c1"] QT.mc1;
  lemma_opposite ["c1"] (fst QT.b16_guard) (snd QT.b16_guard) false

let d10_dropped ()
  : Lemma (not (st10 ["c1"; "c2"] (QT.eq (fst QT.b16_dropped) (snd QT.b16_dropped)))) =
  d10_facts ();
  assert_norm (L.mem "c1" ["c1"; "c2"] == true /\ L.mem "c2" ["c1"; "c2"] == true /\ L.mem "c3" ["c1"; "c2"] == false);
  lemma_vars2 ["c1"; "c2"];
  lemma_c10 ["c1"; "c2"] "c1"; lemma_c10 ["c1"; "c2"] "c2"; lemma_c10 ["c1"; "c2"] "c3";
  value_it ["c1"; "c2"] (QT.mk_and [QT.mc1; QT.mc3]) (it QT.mc2 QT.t0 QT.t1) QT.t1;
  value_it ["c1"; "c2"] (QT.mk_and [QT.mc1; QT.mc2]) QT.t0 QT.t1;
  binary ["c1"; "c2"] (BR.connective_decl BR.Conjunction [QT.mc1; QT.mc3]) QT.mc1 QT.mc3 B.And;
  binary ["c1"; "c2"] (BR.connective_decl BR.Conjunction [QT.mc1; QT.mc2]) QT.mc1 QT.mc2 B.And;
  lemma_opposite ["c1"; "c2"] (fst QT.b16_dropped) (snd QT.b16_dropped) false

let d10_capture ()
  : Lemma (not (st10 [] (QT.eq (fst QT.b16_capture) (snd QT.b16_capture)))) =
  d10_facts ();
  assert_norm (L.mem "c1" [] == false);
  lemma_vars2 []; lemma_c10 [] "c1";
  value_it [] (QT.neg QT.mc1) QT.t0 QT.t1;
  value_it [] QT.mc1 QT.t1 QT.t1;
  negation [] QT.mc1;
  lemma_opposite [] (fst QT.b16_capture) (snd QT.b16_capture) true

(* Hence every refused, well-typed canonical B16 leaf equation is FALSE at
   that environment of its scope [Term; Term]. *)
let d10_ite_mutants ()
  : Lemma (not (st10 ["c1"] (QT.eq (fst QT.b16_swapped) (snd QT.b16_swapped))) /\
           not (st10 ["c1"] (QT.eq (fst QT.b16_guard) (snd QT.b16_guard))) /\
           not (st10 ["c1"] (QT.eq (fst QT.b16_then_and) (snd QT.b16_then_and))) /\
           not (st10 ["c2"] (QT.eq (fst QT.b16_else_or) (snd QT.b16_else_or))) /\
           not (st10 ["c1"; "c2"] (QT.eq (fst QT.b16_xor) (snd QT.b16_xor))) /\
           not (st10 ["c1"] (QT.eq (fst QT.b16_twin_or) (snd QT.b16_twin_or))) /\
           not (st10 [] (QT.eq (fst QT.b16_twin_not) (snd QT.b16_twin_not))) /\
           not (st10 ["c1"; "c2"] (QT.eq (fst QT.b16_dropped) (snd QT.b16_dropped))) /\
           not (st10 [] (QT.eq (fst QT.b16_capture) (snd QT.b16_capture)))) =
  d10_swapped (); d10_guard (); d10_then_and (); d10_else_or (); d10_xor (); d10_twin_or (); d10_twin_not ();
  d10_dropped (); d10_capture ()
