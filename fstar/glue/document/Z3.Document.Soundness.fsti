module Z3.Document.Soundness

(* G2 document slice (PROTOTYPE, branch fstar-typed-root-prototype-20261030;
   not in the default route, no executable checker change, no route calls
   anything defined here).

   1. Derives the quantifier hypotheses of Z3.Quantifier.Semantics (forall_model,
      forall_elimination_model) from R1 of ONE root model `i`
      (TR.root_model u sch i), never by assuming them.
   2./3./4. Restates the node and document theorems of the ACTUAL checker
      Z3.Proof.Checker (check_node_cached, check_document and the existing
      induction lemma_check_document) for EVERY root model i, in i's own
      root truth: the Sorted interpretation over the root scalars on top of
      i agrees with i (Z3.Semantics.Agreement.lemma_truth_agreement).
   5. L2: a pure root-specific gate `check_root_document` that reuses the
      unchanged Sorted decision and only NARROWS certification to the
      covered fragment (supported schema; every original assertion, entry
      formula and instantiation argument typed by D.scoped AND covered by
      TR.supported_expression), plus the certified document theorem and its
      unconditional standard corollary (every u, every uf).
   6. The Hilbert-epsilon route (Z3.Proof.Checker.check_document_epsilon): the
      existential law and the ghost joint-tuple choice `root_choice` for
      ONE root model i, the epsilon document theorem for that SAME i, the
      proof that every choice extension of i is again a root model that
      keeps the original assertions' root truth and makes the generated
      choice equations root-true, and the matching pure gate
      `check_root_document_epsilon` (also off the default route).

   Model class: every i with TR.root_model u sch i over a checked schema
   (non-empty for every u and schema, TR.lemma_root_inhabited). The Sorted
   layers interpret the Boolean core, Int numerals/+/*/-/comparisons and
   the datatype operations; on root models these ARE R2/R4/R5/R6
   (Z3.Semantics.Agreement). The typed Int/Real Farkas replay (SP.real_farkas) reads
   the Sorted Real laws (Z3.Arith.Real.Semantics.real_model), which are DERIVED from R2
   of the same i whenever the executed schema gate RL.real_primitive holds
   (Z3.Arith.Real.ModelAgreement.lemma_root_real_model), never assumed. The guarded Int
   div/mod clauses (SP.division_order) read the Sorted Int division laws
   (Z3.Arith.Integer.DivisionSoundness.division_laws), which are DERIVED from R2 of the same
   i for every checked schema (Z3.Arith.Integer.DivisionAgreement.lemma_root_division_laws:
   the Euclidean quotient and remainder at a nonzero divisor only). Every
   other operator (select/store/lambda, distinct, div/mod at a zero divisor,
   BV/FF/Seq/FP, ...) is passed to i untouched, so the checker reasons about
   it only by congruence (it is a free symbol of the Sorted proof); no theory
   law is used for it.

   Binder certificates (Z3.Quantifier.NnfReplay, read by SP.check_node_cached): the
   replay's quantifier laws (Q.forall_model and E.exists_model) are derived
   from R1 of the same i (section 1), the read view KEEPS the certificate
   (rule_shape), and the coverage gate checks every entry formula and binder
   sort of a consumed certificate (an NNF or a quant-intro root,
   NR.consumed_root) and its scope guard (certificate_covered).
   Inner Skolem steps are true only in the epsilon extension (section 6),
   which is where the epsilon theorem evaluates the elaborated document.

   Dependency DAG: Z3.Document.Soundness -> {Z3.Semantics.Agreement, Z3.Proof.Checker,
   Z3.Quantifier.Semantics, Z3.Semantics.Model, Z3.Quantifier.NnfReplay, ...}; nothing depends on it. *)

open Z3.Ast.Syntax
open Z3.Ast.Tags
open FStar.List.Tot
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module TR = Z3.Semantics.Model
module T = Z3.Semantics.Core
module SR = Z3.Semantics.Agreement
module Q = Z3.Quantifier.Semantics
module SP = Z3.Proof.Checker
module P = Z3.Document.Syntax
module U = Z3.Proof.Syntax
module E = Z3.Quantifier.SkolemSoundness
module SK = Z3.Quantifier.Skolem
module NR = Z3.Quantifier.NnfReplay
module R = Z3.Proof.Clause
module DS = Z3.Quantifier.DependentSkolem
module RL = Z3.Arith.Real.Semantics
module RR = Z3.Arith.Real.ModelAgreement
module DR = Z3.Arith.Integer.DivisionAgreement

(* ---------------------------------------------------------------------- *)
(* 1. Quantifier hypotheses of Z3.Quantifier.Semantics, from R1                  *)
(* ---------------------------------------------------------------------- *)

(* R1 (forall_case) over the Sorted truth: the Sorted Boolean read-back of a
   root value IS the root truth (SR.lemma_truth_value). *)
val lemma_forall_case (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                      (bound:list sort) (body:TR.body_of u sch bound bool_sort)
  : Lemma (requires TR.root_model u sch i)
          (ensures T.truth_value sch (TR.booleans u) (i.V.quantification Forall_k bound bool_sort body) <==>
                   (forall (vs:TR.targuments u sch (L.rev bound)). T.truth_value sch (TR.booleans u) (body vs)))

val lemma_q_forall_case (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                        (bound:list sort) (body:Q.ghost_body (TR.carrier u) sch bound)
  : Lemma (requires TR.root_model u sch i)
          (ensures Q.forall_case sch (TR.booleans u) i bound body)

val lemma_forall_model (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i)
          (ensures Q.forall_model sch (TR.booleans u) i)

val lemma_q_elimination_case (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                             (bound:list sort) (body:Q.ghost_body (TR.carrier u) sch bound)
                             (vs:V.arguments (TR.carrier u) (S.signature sch) (L.rev bound))
  : Lemma (requires TR.root_model u sch i)
          (ensures Q.elimination_case sch (TR.booleans u) i bound body vs)

val lemma_forall_elimination_model (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i)
          (ensures Q.forall_elimination_model sch (TR.booleans u) i)

val lemma_exists_case (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                      (bound:list sort) (body:TR.body_of u sch bound bool_sort)
  : Lemma (requires TR.root_model u sch i)
          (ensures T.truth_value sch (TR.booleans u) (i.V.quantification Exists_k bound bool_sort body) <==>
                   (exists (vs:TR.targuments u sch (L.rev bound)). T.truth_value sch (TR.booleans u) (body vs)))

val lemma_e_exists_case (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                        (bound:list sort) (body:Q.ghost_body (TR.carrier u) sch bound)
  : Lemma (requires TR.root_model u sch i)
          (ensures E.exists_case sch (TR.booleans u) i bound body)

val lemma_exists_model (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i)
          (ensures E.exists_model sch (TR.booleans u) i)

let empty_root (u:TR.uninterpreted) (sch:S.checked_schema) : V.environment (TR.carrier u) (S.signature sch) [] =
  T.empty_environment #(TR.carrier u) (S.signature sch)

(* The ROOT truth of a closed Boolean expression in the root interpretation
   i itself (V.evaluate over i, no Sorted layer). *)
let root_holds (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch) (e:expr) : GTot bool =
  D.scoped [] e && get_sort e = bool_sort &&
  TR.truth sch (V.evaluate (S.signature sch) i [] (empty_root u sch) e)

let rec root_truths (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch) (es:list expr)
  : GTot bool (decreases es) =
  match es with [] -> true | e :: rest -> root_holds u sch i e && root_truths u sch i rest

(* The Sorted truth over the root scalars on top of i IS the root truth in i. *)
val lemma_holds_agreement (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch) (e:expr)
  : Lemma (requires TR.root_model u sch i)
          (ensures T.truth sch (TR.booleans u) (SR.root_scalars u) i e == root_holds u sch i e)

val lemma_truths_agreement (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch) (es:list expr)
  : Lemma (requires TR.root_model u sch i)
          (ensures T.truths sch (TR.booleans u) (SR.root_scalars u) i es == root_truths u sch i es)


val lemma_root_check_node (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                          (assertions:list expr) (node:U.proof_node) (fact:U.checked_fact)
  : Lemma (requires TR.root_model u sch i /\
                    T.truths sch (TR.booleans u) (SR.root_scalars u) i assertions /\
                    SP.facts_hold sch (TR.booleans u) (SR.root_scalars u) i node.U.premises /\
                    SP.facts_valid sch node.U.premises /\
                    SP.check_node_cached sch assertions node == Some (fact, 0))
          (ensures SP.fact_holds sch (TR.booleans u) (SR.root_scalars u) i fact)

val lemma_root_check_document (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                              (doc:P.document)
  : Lemma (requires TR.root_model u sch i /\ SP.check_document sch doc == Some 0)
          (ensures not (root_truths u sch i doc.P.assertions))

val lemma_root_check_document_array (u:TR.uninterpreted) (sch:S.checked_schema)
                              (i:TR.interp u sch)
                              (arrays:SP.array_kernel sch (TR.booleans u) (SR.root_scalars u) i)
                              (doc:P.document)
  : Lemma (requires TR.root_model u sch i /\ SP.check_document_array sch doc == Some 0)
          (ensures not (root_truths u sch i doc.P.assertions))

let rule_shape (r:U.rule) : U.rule =
  if r = U.Unverified "th-lemma" then r else match r with
  | U.Asserted | U.Hypothesis | U.LemmaRule | U.PullQuantifier | U.QuantifierInstantiation _
  | U.ArithmeticFarkas _ | U.ArithmeticBound _ | U.ArithmeticLattice _ | U.ApplyDefinition | U.DefAxiom | U.DefinitionIntroduction | U.RewriteRule | U.ElimUnused | U.DestructiveEquality | U.Skolemization
  | U.QuantifierIntroduction _ -> r
  | _ -> U.Unverified "payload-erased"

let shape_entry (e:P.entry) : P.entry = { e with P.rule = rule_shape e.P.rule }

let read_view (doc:P.document) : P.document = {
  P.declarations = []; P.expressions = []; P.assertions = doc.P.assertions;
  P.entries = L.map shape_entry doc.P.entries; P.root = doc.P.root;
}

#push-options "--fuel 2 --ifuel 0"
val lemma_node_shape (s:S.checked_schema) (assertions:list expr) (node:U.proof_node)
  : Lemma (SP.check_node_cached s assertions node ==
           SP.check_node_cached s assertions ({ node with U.kind = rule_shape node.U.kind }))

#pop-options

val lemma_entries_read_view (s:S.checked_schema) (assertions:list expr)
                                (cache:Z3.Proof.Index.index_tree U.checked_fact) (next pending:nat)
                                (entries:list P.entry)
  : Lemma (ensures SP.check_entries s assertions cache next pending entries ==
                   SP.check_entries s assertions cache next pending (L.map shape_entry entries))


val lemma_document_read_view (schema:S.schema) (doc:P.document)
  : Lemma (SP.check_document schema doc == SP.check_document schema (read_view doc))

let rule_terms (r:U.rule) : list expr =
  match r with
  | U.QuantifierInstantiation args -> args
  | U.ArithmeticLattice c -> [c.split]
  | _ -> []

(* Every entry formula and every binder sort list of a certificate. *)
let rec binder_entries_covered (sigma:V.signature) (bs:list U.binder_entry) : Tot bool (decreases bs) =
  match bs with
  | [] -> true
  | b :: rest ->
    TR.supported_expression sigma b.U.binder_formula &&
    (match b.U.binder_sorts with Some ss -> TR.supported_sorts sigma ss | None -> true) &&
    binder_entries_covered sigma rest

(* A certificate the replay consumes (NR.consumed_root: an NNF root or a
   quant-intro root): every internal term covered, and the scope guard
   (NR.certificate_scoped: every entry the root uses is typed by D.scoped
   at EVERY scope assigned to it) passes. Other certificates are not read
   by the Sorted route and are not gated. *)
let certificate_covered (sigma:V.signature) (r:U.rule) : bool =
  match r with
  | U.QuantifierIntroduction c ->
    not (NR.consumed_root c) || (binder_entries_covered sigma c.U.binder_entries && NR.certificate_scoped c)
  | _ -> true

(* TYPING (D.scoped) and COVERAGE (TR.supported_expression: every sort of
   every node, at every depth, is supported and SMT-shaped, and an array
   sort is datatype-free with at least one index) are checked SEPARATELY on
   the actual entry data, never on the native `expressions` table. *)
let entry_covered (sigma:V.signature) (e:P.entry) : bool =
  D.scoped [] e.P.formula && TR.supported_expression sigma e.P.formula &&
  D.scoped_args [] (rule_terms e.P.rule) && TR.supported_expressions sigma (rule_terms e.P.rule) &&
  certificate_covered sigma e.P.rule

let rec entries_covered (sigma:V.signature) (es:list P.entry) : Tot bool (decreases es) =
  match es with [] -> true | e :: rest -> entry_covered sigma e && entries_covered sigma rest

(* The covered fragment of a document: a supported schema (S.valid plus the
   root's own schema checks), and every original assertion, every entry
   formula and every instantiation argument typed and covered. Only the
   assertions are needed for the SMT reading of the conclusion; the entry
   and argument checks are deliberately conservative, so that a certified
   proof never reads a DOCUMENT term outside the covered fragment (terms the
   kernels build internally are not gated, see above). *)
let root_covered (schema:S.schema) (doc:P.document) : bool =
  TR.supported schema &&
  D.scoped_args [] doc.P.assertions &&
  TR.supported_expressions (S.signature schema) doc.P.assertions &&
  entries_covered (S.signature schema) doc.P.entries

type root_verdict =
  | RootCertified                            (* check_document = Some 0 and root_covered *)
  | RootUncovered                            (* check_document = Some 0, outside the covered fragment *)
  | RootPending : count:pos -> root_verdict  (* check_document = Some count, count > 0 *)
  | RootRejected                             (* check_document = None: the unchanged Sorted rejection *)

(* The gate. The decision of Z3.Proof.Checker.check_document is reused
   unchanged; coverage only NARROWS certification (an uncovered document is
   reported RootUncovered, never as a rejected proof). No route calls it. *)
let check_root_document (schema:S.schema) (doc:P.document) : root_verdict =
  match SP.check_document schema doc with
  | None -> RootRejected
  | Some n ->
    if n > 0 then RootPending n
    else if root_covered schema doc then RootCertified
    else RootUncovered

val lemma_certified_schema (schema:S.schema) (doc:P.document)
  : Lemma (requires check_root_document schema doc == RootCertified)
          (ensures S.valid schema /\ TR.supported schema /\ SP.check_document schema doc == Some 0 /\
                   root_covered schema doc)

val lemma_entries_covered_view (sigma:V.signature) (es:list P.entry)
  : Lemma (entries_covered sigma (L.map shape_entry es) == entries_covered sigma es)

val lemma_root_read_view (schema:S.schema) (doc:P.document)
  : Lemma (check_root_document schema doc == check_root_document schema (read_view doc))

val lemma_scoped_mem (es:list expr) (e:expr)
  : Lemma (requires D.scoped_args [] es /\ L.mem e es) (ensures D.scoped [] e)

val lemma_entries_covered_mem (sigma:V.signature) (es:list P.entry) (e:P.entry)
  : Lemma (requires entries_covered sigma es /\ L.mem e es) (ensures entry_covered sigma e)

val lemma_certified_assertion_node (schema:S.schema) (doc:P.document) (a x:expr)
  : Lemma (requires check_root_document schema doc == RootCertified /\ L.mem a doc.P.assertions /\ TR.occurs x a)
          (ensures TR.supported schema /\ D.scoped [] a /\
                   TR.supported_expression (S.signature schema) x /\ TR.node_ready (S.signature schema) x)

val lemma_certified_entry_node (schema:S.schema) (doc:P.document) (e:P.entry) (t x:expr)
  : Lemma (requires check_root_document schema doc == RootCertified /\ L.mem e doc.P.entries /\
                    (t == e.P.formula \/ L.mem t (rule_terms e.P.rule)) /\ TR.occurs x t)
          (ensures D.scoped [] t /\
                   TR.supported_expression (S.signature schema) x /\ TR.node_ready (S.signature schema) x)

val lemma_binder_entry_covered (sigma:V.signature) (bs:list U.binder_entry) (b:U.binder_entry)
  : Lemma (requires binder_entries_covered sigma bs /\ L.mem b bs)
          (ensures TR.supported_expression sigma b.U.binder_formula)


val lemma_certified_certificate_node (schema:S.schema) (doc:P.document) (e:P.entry)
                                     (c:U.binder_certificate) (b:U.binder_entry) (x:expr)
  : Lemma (requires check_root_document schema doc == RootCertified /\ L.mem e doc.P.entries /\
                    e.P.rule == U.QuantifierIntroduction c /\ NR.consumed_root c /\
                    L.mem b c.U.binder_entries /\ TR.occurs x b.U.binder_formula)
          (ensures NR.certificate_scoped c /\
                   TR.supported_expression (S.signature schema) x /\ TR.node_ready (S.signature schema) x)

val lemma_binder_sorts_covered (sigma:V.signature) (bs:list U.binder_entry) (b:U.binder_entry) (ss:list sort)
  : Lemma (requires binder_entries_covered sigma bs /\ L.mem b bs /\ b.U.binder_sorts == Some ss)
          (ensures TR.supported_sorts sigma ss)


val lemma_certified_certificate_sorts (schema:S.schema) (doc:P.document) (e:P.entry)
                                      (c:U.binder_certificate) (b:U.binder_entry) (ss:list sort)
  : Lemma (requires check_root_document schema doc == RootCertified /\ L.mem e doc.P.entries /\
                    e.P.rule == U.QuantifierIntroduction c /\ NR.consumed_root c /\
                    L.mem b c.U.binder_entries /\ b.U.binder_sorts == Some ss)
          (ensures TR.supported_sorts (S.signature schema) ss)

let rec typed_assertions (es:list expr) : Tot bool (decreases es) =
  match es with [] -> true | e :: rest -> D.scoped [] e && get_sort e = bool_sort && typed_assertions rest

val lemma_typed_assertions (s:S.checked_schema) (es:list expr)
  : Lemma (requires SP.boolean_expressions s es) (ensures typed_assertions es)

val lemma_checked_assertions_typed (schema:S.schema) (doc:P.document)
  : Lemma (requires Some? (SP.check_document schema doc)) (ensures typed_assertions doc.P.assertions)

val lemma_false_member (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch) (es:list expr)
  : Lemma (requires typed_assertions es /\ not (root_truths u sch i es))
          (ensures exists (a:expr). L.mem a es /\ D.scoped [] a /\ get_sort a == bool_sort /\
                                    not (root_holds u sch i a))


val lemma_root_certified (u:TR.uninterpreted) (sch:S.checked_schema) (doc:P.document) (i:TR.interp u sch)
  : Lemma (requires check_root_document sch doc == RootCertified /\ TR.root_model u sch i)
          (ensures TR.supported sch /\ root_covered sch doc /\ typed_assertions doc.P.assertions /\
                   not (root_truths u sch i doc.P.assertions) /\
                   (exists (a:expr). L.mem a doc.P.assertions /\ D.scoped [] a /\ get_sort a == bool_sort /\
                                     not (root_holds u sch i a)))

val lemma_standard_certified (u:TR.uninterpreted) (sch:S.checked_schema) (uf:TR.symbols u sch)
                             (doc:P.document)
  : Lemma (requires check_root_document sch doc == RootCertified)
          (ensures TR.root_model u sch (TR.standard u sch uf) /\
                   not (root_truths u sch (TR.standard u sch uf) doc.P.assertions))

let root_choice (u:TR.uninterpreted) (sch:S.checked_schema) : E.hilbert_choice (TR.carrier u) sch =
  E.ghost_choice sch (TR.default_value u)

(* Positivity, for the production E.selected and E.goal: in a root model i
   where the source of a Skolem definition holds, the ONE tuple chosen by
   root_choice satisfies the whole definition body jointly (every witness
   coordinate at its declared sort, in the same i); the quantifier laws it
   needs are derived from R1 of that i. *)
val lemma_root_selected (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                        (d:E.definition sch)
  : Lemma (requires TR.root_model u sch i /\
                    T.truth sch (TR.booleans u) (SR.root_scalars u) i (SK.source d))
          (ensures E.goal sch (TR.booleans u) (SR.root_scalars u) i d
                     (E.selected sch (TR.booleans u) (SR.root_scalars u) (root_choice u sch) i d))

val lemma_standard_selected (u:TR.uninterpreted) (sch:S.checked_schema) (uf:TR.symbols u sch)
                            (d:E.definition sch)
  : Lemma (requires T.truth sch (TR.booleans u) (SR.root_scalars u) (TR.standard u sch uf) (SK.source d))
          (ensures TR.root_model u sch (TR.standard u sch uf) /\
                   E.goal sch (TR.booleans u) (SR.root_scalars u) (TR.standard u sch uf) d
                     (E.selected sch (TR.booleans u) (SR.root_scalars u) (root_choice u sch)
                        (TR.standard u sch uf) d))

val lemma_root_check_document_epsilon (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                                      (doc:P.document)
  : Lemma (requires TR.root_model u sch i /\ SP.check_document_epsilon sch doc == Some 0)
          (ensures not (root_truths u sch i doc.P.assertions))

val lemma_witness_safe (sch:S.checked_schema) (ws:list SK.witness) (f:func_decl)
  : Lemma (requires E.safe_witnesses sch ws /\ Some? (SK.component f ws))
          (ensures E.constant_safe sch f)


val lemma_free_declaration (sigma:V.signature) (f:func_decl)
  : Lemma (requires f.interp == None) (ensures TR.classify sigma f == TR.Other)

val lemma_override_application (u:TR.uninterpreted) (sch:S.checked_schema) (d:E.definition sch)
                               (vs:V.arguments (TR.carrier u) (S.signature sch) (L.rev d.SK.bound_sorts))
                               (i:TR.interp u sch) (f:func_decl)
                               (xs:V.arguments (TR.carrier u) (S.signature sch) f.domain)
  : Lemma (requires SK.component f d.SK.witnesses == None)
          (ensures (E.override sch d vs i).V.application f xs == i.V.application f xs)

val lemma_override_quantifier_laws (u:TR.uninterpreted) (sch:S.checked_schema) (d:E.definition sch)
                                   (vs:V.arguments (TR.carrier u) (S.signature sch) (L.rev d.SK.bound_sorts))
                                   (i:TR.interp u sch)
  : Lemma (requires TR.quantifier_laws u sch i /\ TR.lambda_law u sch i)
          (ensures TR.quantifier_laws u sch (E.override sch d vs i) /\
                   TR.lambda_law u sch (E.override sch d vs i))

val lemma_override_operator_law (u:TR.uninterpreted) (sch:S.checked_schema) (d:E.definition sch)
                                (vs:V.arguments (TR.carrier u) (S.signature sch) (L.rev d.SK.bound_sorts))
                                (i:TR.interp u sch)
  : Lemma (requires TR.operator_law u sch i /\ TR.constructor_law u sch i)
          (ensures TR.operator_law u sch (E.override sch d vs i) /\
                   TR.constructor_law u sch (E.override sch d vs i))

val lemma_override_recognizer_at (u:TR.uninterpreted) (sch:S.checked_schema) (d:E.definition sch)
                                 (vs:V.arguments (TR.carrier u) (S.signature sch) (L.rev d.SK.bound_sorts))
                                 (i:TR.interp u sch) (f:func_decl)
  : Lemma (requires TR.recognizer_at u sch i f)
          (ensures TR.recognizer_at u sch (E.override sch d vs i) f)

val lemma_override_accessor_at (u:TR.uninterpreted) (sch:S.checked_schema) (d:E.definition sch)
                               (vs:V.arguments (TR.carrier u) (S.signature sch) (L.rev d.SK.bound_sorts))
                               (i:TR.interp u sch) (f:func_decl)
  : Lemma (requires TR.accessor_at u sch i f)
          (ensures TR.accessor_at u sch (E.override sch d vs i) f)

val lemma_root_override (u:TR.uninterpreted) (sch:S.checked_schema) (d:E.definition sch)
                        (vs:V.arguments (TR.carrier u) (S.signature sch) (L.rev d.SK.bound_sorts))
                        (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i)
          (ensures TR.root_model u sch (E.override sch d vs i))

val lemma_root_build (u:TR.uninterpreted) (sch:S.checked_schema)
                         (bc:S.boolean_carrier (TR.carrier u)) (eq:T.scalar_model (TR.carrier u))
                         (choice:E.hilbert_choice (TR.carrier u) sch) (ds:list (E.definition sch))
                         (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i)
          (ensures TR.root_model u sch (E.build sch bc eq choice ds i))


val lemma_doverride_application (u:TR.uninterpreted) (sch:S.checked_schema)
                                (bc:S.boolean_carrier (TR.carrier u)) (eq:T.scalar_model (TR.carrier u))
                                (choice:E.hilbert_choice (TR.carrier u) sch) (d:DS.definition sch)
                                (i:TR.interp u sch) (f:func_decl)
                                (xs:V.arguments (TR.carrier u) (S.signature sch) f.domain)
  : Lemma (requires SK.component f d.SK.witnesses == None)
          (ensures (DS.doverride sch bc eq choice d i).V.application f xs == i.V.application f xs)

val lemma_doverride_recognizer_at (u:TR.uninterpreted) (sch:S.checked_schema)
                                  (bc:S.boolean_carrier (TR.carrier u)) (eq:T.scalar_model (TR.carrier u))
                                  (choice:E.hilbert_choice (TR.carrier u) sch) (d:DS.definition sch)
                                  (i:TR.interp u sch) (f:func_decl)
  : Lemma (requires TR.recognizer_at u sch i f)
          (ensures TR.recognizer_at u sch (DS.doverride sch bc eq choice d i) f)

val lemma_doverride_accessor_at (u:TR.uninterpreted) (sch:S.checked_schema)
                                (bc:S.boolean_carrier (TR.carrier u)) (eq:T.scalar_model (TR.carrier u))
                                (choice:E.hilbert_choice (TR.carrier u) sch) (d:DS.definition sch)
                                (i:TR.interp u sch) (f:func_decl)
  : Lemma (requires TR.accessor_at u sch i f)
          (ensures TR.accessor_at u sch (DS.doverride sch bc eq choice d i) f)

val lemma_doverride_operator_law (u:TR.uninterpreted) (sch:S.checked_schema)
                                 (bc:S.boolean_carrier (TR.carrier u)) (eq:T.scalar_model (TR.carrier u))
                                 (choice:E.hilbert_choice (TR.carrier u) sch) (d:DS.definition sch)
                                 (i:TR.interp u sch)
  : Lemma (requires TR.operator_law u sch i /\ TR.constructor_law u sch i)
          (ensures TR.operator_law u sch (DS.doverride sch bc eq choice d i) /\
                   TR.constructor_law u sch (DS.doverride sch bc eq choice d i))

val lemma_root_doverride (u:TR.uninterpreted) (sch:S.checked_schema)
                         (bc:S.boolean_carrier (TR.carrier u)) (eq:T.scalar_model (TR.carrier u))
                         (choice:E.hilbert_choice (TR.carrier u) sch) (d:DS.definition sch)
                         (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i)
          (ensures TR.root_model u sch (DS.doverride sch bc eq choice d i))

val lemma_root_dbuild (u:TR.uninterpreted) (sch:S.checked_schema)
                          (bc:S.boolean_carrier (TR.carrier u)) (eq:T.scalar_model (TR.carrier u))
                          (choice:E.hilbert_choice (TR.carrier u) sch) (ds:list (DS.definition sch))
                          (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i)
          (ensures TR.root_model u sch (DS.build sch bc eq choice ds i))


let epsilon_extension (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch) (doc:P.document)
  : GTot (TR.interp u sch) =
  SP.full_extension sch (TR.booleans u) (SR.root_scalars u) (root_choice u sch) doc i

val lemma_root_epsilon_extension (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                                 (doc:P.document)
  : Lemma (requires TR.root_model u sch i)
          (ensures TR.root_model u sch (epsilon_extension u sch i doc) /\
                   root_truths u sch (epsilon_extension u sch i doc) doc.P.assertions ==
                     root_truths u sch i doc.P.assertions /\
                   root_truths u sch (epsilon_extension u sch i doc)
                     (SP.epsilon_equations sch (SP.epsilon_context sch doc) doc.P.entries) /\
                   root_truths u sch (epsilon_extension u sch i doc)
                     (DS.closures sch (SP.dependent_context sch doc (SP.epsilon_context sch doc))))

val lemma_epsilon_real_laws (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                            (doc:P.document)
  : Lemma (requires TR.root_model u sch i /\ RL.real_primitive sch)
          (ensures RL.real_laws sch (TR.booleans u) (SR.root_scalars u)
                     (epsilon_extension u sch i doc) (RR.root_reals u))

val lemma_epsilon_real_agreement (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                                 (doc:P.document) (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (requires TR.root_model u sch i /\ RL.real_primitive sch /\
                    (RL.Numeral? (RL.classify f) \/ RL.Calculate? (RL.classify f) \/
                     RL.ToReal? (RL.classify f) \/ RL.Compare? (RL.classify f)))
          (ensures T.application sch (TR.booleans u) (SR.root_scalars u) (epsilon_extension u sch i doc) f xs ==
                   T.application sch (TR.booleans u) (SR.root_scalars u) i f xs)

let dependent_closures (schema:S.schema) (doc:P.document) : list expr =
  if S.valid schema then DS.closures schema (SP.dependent_context schema doc (SP.epsilon_context schema doc))
  else []

let check_root_document_epsilon (schema:S.schema) (doc:P.document) : root_verdict =
  match SP.check_document_epsilon schema doc with
  | None -> RootRejected
  | Some n ->
    if n > 0 then RootPending n
    else if root_covered schema doc && TR.supported_expressions (S.signature schema) (dependent_closures schema doc)
    then RootCertified
    else RootUncovered

val lemma_closures_scoped (s:S.checked_schema) (ds:list (DS.definition s))
  : Lemma (D.scoped_args [] (DS.closures s ds))

val lemma_oeq_sides (sigma:V.signature) (formula a b:expr)
  : Lemma (requires U.classify_fact formula == Some (U.Observational a b) /\
                    TR.supported_expression sigma formula)
          (ensures TR.supported_sort sigma bool_sort /\ TR.supported_expression sigma a /\
                   TR.supported_expression sigma b)

val lemma_boolean_equation_covered (sigma:V.signature) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ get_sort a == bool_sort /\ get_sort b == bool_sort /\
                    TR.supported_sort sigma bool_sort /\ TR.supported_expression sigma a /\
                    TR.supported_expression sigma b)
          (ensures D.scoped [] (R.mk_eq_expr a b) /\ TR.supported_expression sigma (R.mk_eq_expr a b))

val lemma_equation_covered (s:S.checked_schema) (e:P.entry) (d:E.definition s) (a b:expr)
  : Lemma (requires entry_covered (S.signature s) e /\
                    U.classify_fact e.P.formula == Some (U.Observational a b) /\
                    E.definition_of s a b == Some d)
          (ensures D.scoped [] (R.mk_eq_expr a b) /\
                   TR.supported_expression (S.signature s) (R.mk_eq_expr a b))

val lemma_inner_equations_covered (s:S.checked_schema) (ds:list (E.definition s))
                                      (bs:list U.binder_entry) (acc:list expr)
  : Lemma (requires binder_entries_covered (S.signature s) bs /\
                    D.scoped_args [] acc /\ TR.supported_expressions (S.signature s) acc)
          (ensures D.scoped_args [] (SP.inner_equations s ds bs acc) /\
                   TR.supported_expressions (S.signature s) (SP.inner_equations s ds bs acc))


val lemma_epsilon_equations_covered (s:S.checked_schema) (ds:list (E.definition s)) (es:list P.entry)
  : Lemma (requires entries_covered (S.signature s) es)
          (ensures D.scoped_args [] (SP.epsilon_equations s ds es) /\
                   TR.supported_expressions (S.signature s) (SP.epsilon_equations s ds es))


val lemma_typed_prefix (xs ys:list expr)
  : Lemma (requires typed_assertions (xs @ ys)) (ensures typed_assertions xs)

val lemma_checked_assertions_typed_epsilon (schema:S.schema) (doc:P.document)
  : Lemma (requires Some? (SP.check_document_epsilon schema doc))
          (ensures typed_assertions doc.P.assertions)

val lemma_root_certified_epsilon (u:TR.uninterpreted) (sch:S.checked_schema) (doc:P.document)
                                 (i:TR.interp u sch)
  : Lemma (requires check_root_document_epsilon sch doc == RootCertified /\ TR.root_model u sch i)
          (ensures TR.supported sch /\ root_covered sch doc /\ typed_assertions doc.P.assertions /\
                   D.scoped_args [] (SP.epsilon_equations sch (SP.epsilon_context sch doc) doc.P.entries) /\
                   TR.supported_expressions (S.signature sch)
                     (SP.epsilon_equations sch (SP.epsilon_context sch doc) doc.P.entries) /\
                   D.scoped_args [] (dependent_closures sch doc) /\
                   TR.supported_expressions (S.signature sch) (dependent_closures sch doc) /\
                   not (root_truths u sch i doc.P.assertions) /\
                   (exists (a:expr). L.mem a doc.P.assertions /\ D.scoped [] a /\ get_sort a == bool_sort /\
                                     not (root_holds u sch i a)))

val lemma_standard_certified_epsilon (u:TR.uninterpreted) (sch:S.checked_schema) (uf:TR.symbols u sch)
                                     (doc:P.document)
  : Lemma (requires check_root_document_epsilon sch doc == RootCertified)
          (ensures TR.root_model u sch (TR.standard u sch uf) /\
                   not (root_truths u sch (TR.standard u sch uf) doc.P.assertions))

val lemma_epsilon_definition_view (s:S.checked_schema) (e:P.entry)
  : Lemma (SP.epsilon_definition s (shape_entry e) == SP.epsilon_definition s e)

val lemma_certificate_view (e:P.entry)
  : Lemma (SP.nnf_certificate (shape_entry e) == SP.nnf_certificate e)

val lemma_collect_view (s:S.checked_schema) (defs:list SK.definition) (es:list P.entry)
  : Lemma (ensures SP.collect_epsilon s defs (L.map shape_entry es) == SP.collect_epsilon s defs es)


val lemma_merged_view (s:S.checked_schema) (defs:list SK.definition) (es:list P.entry)
  : Lemma (ensures SP.collect_merged s defs (L.map shape_entry es) == SP.collect_merged s defs es)


val lemma_equations_view (s:S.checked_schema) (ds:list (E.definition s)) (es:list P.entry)
  : Lemma (ensures SP.epsilon_equations s ds (L.map shape_entry es) == SP.epsilon_equations s ds es)


val lemma_epsilon_entries_view (s:S.checked_schema) (ds:list (E.definition s)) (es:list P.entry)
  : Lemma (ensures SP.epsilon_entries s ds (L.map shape_entry es) ==
                   L.map shape_entry (SP.epsilon_entries s ds es))


val lemma_dependents_view (s:S.checked_schema) (defs:list SK.definition) (es:list P.entry)
  : Lemma (ensures SP.collect_dependents s defs (L.map shape_entry es) == SP.collect_dependents s defs es)


val lemma_certified_context_view (s:S.checked_schema) (doc:P.document)
                                 (collected:option (list SK.definition))
  : Lemma (SP.certified_context s (read_view doc) collected == SP.certified_context s doc collected)

val lemma_document_read_view_epsilon (schema:S.schema) (doc:P.document)
  : Lemma (SP.check_document_epsilon schema doc == SP.check_document_epsilon schema (read_view doc) /\
           dependent_closures schema doc == dependent_closures schema (read_view doc))

val lemma_root_read_view_epsilon (schema:S.schema) (doc:P.document)
  : Lemma (check_root_document_epsilon schema doc == check_root_document_epsilon schema (read_view doc))
