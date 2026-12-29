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
let lemma_forall_case (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                      (bound:list sort) (body:TR.body_of u sch bound bool_sort)
  : Lemma (requires TR.root_model u sch i)
          (ensures T.truth_value sch (TR.booleans u) (i.V.quantification Forall_k bound bool_sort body) <==>
                   (forall (vs:TR.targuments u sch (L.rev bound)). T.truth_value sch (TR.booleans u) (body vs))) =
  assert (TR.forall_case u sch i bound body);
  SR.lemma_truth_value sch (i.V.quantification Forall_k bound bool_sort body);
  let pointwise (vs:TR.targuments u sch (L.rev bound))
    : Lemma (T.truth_value sch (TR.booleans u) (body vs) == TR.truth sch (body vs)) =
    SR.lemma_truth_value sch (body vs) in
  FStar.Classical.forall_intro pointwise

(* One case of Q.forall_model (Q's named forall_case, at Q's named body
   type), from R1 at the same binder list and body. *)
let lemma_q_forall_case (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                        (bound:list sort) (body:Q.ghost_body (TR.carrier u) sch bound)
  : Lemma (requires TR.root_model u sch i)
          (ensures Q.forall_case sch (TR.booleans u) i bound body) =
  lemma_forall_case u sch i bound body

(* The universal semantics needed by flattening (Q.lemma_check_flatten),
   for EVERY binder list and EVERY ghost body. *)
let lemma_forall_model (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i)
          (ensures Q.forall_model sch (TR.booleans u) i) =
  introduce forall (bound:list sort) (body:Q.ghost_body (TR.carrier u) sch bound).
    Q.forall_case sch (TR.booleans u) i bound body
  with lemma_q_forall_case u sch i bound body

(* The elimination semantics needed by instantiation (Q.lemma_check): the
   same R1 fact read in one direction, for every typed argument list. *)
let lemma_q_elimination_case (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                             (bound:list sort) (body:Q.ghost_body (TR.carrier u) sch bound)
                             (vs:V.arguments (TR.carrier u) (S.signature sch) (L.rev bound))
  : Lemma (requires TR.root_model u sch i)
          (ensures Q.elimination_case sch (TR.booleans u) i bound body vs) =
  lemma_forall_case u sch i bound body

let lemma_forall_elimination_model (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i)
          (ensures Q.forall_elimination_model sch (TR.booleans u) i) =
  introduce forall (bound:list sort) (body:Q.ghost_body (TR.carrier u) sch bound)
                   (vs:V.arguments (TR.carrier u) (S.signature sch) (L.rev bound)).
    Q.elimination_case sch (TR.booleans u) i bound body vs
  with lemma_q_elimination_case u sch i bound body vs

(* The existential law (R1 exists_case read through the Sorted carrier),
   for EVERY binder list and EVERY ghost body: the existential hypothesis
   of the epsilon theorem (E.exists_model), for the same i. *)
let lemma_exists_case (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                      (bound:list sort) (body:TR.body_of u sch bound bool_sort)
  : Lemma (requires TR.root_model u sch i)
          (ensures T.truth_value sch (TR.booleans u) (i.V.quantification Exists_k bound bool_sort body) <==>
                   (exists (vs:TR.targuments u sch (L.rev bound)). T.truth_value sch (TR.booleans u) (body vs))) =
  assert (TR.exists_case u sch i bound body);
  SR.lemma_truth_value sch (i.V.quantification Exists_k bound bool_sort body);
  let pointwise (vs:TR.targuments u sch (L.rev bound))
    : Lemma (T.truth_value sch (TR.booleans u) (body vs) == TR.truth sch (body vs)) =
    SR.lemma_truth_value sch (body vs) in
  FStar.Classical.forall_intro pointwise

let lemma_e_exists_case (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                        (bound:list sort) (body:Q.ghost_body (TR.carrier u) sch bound)
  : Lemma (requires TR.root_model u sch i)
          (ensures E.exists_case sch (TR.booleans u) i bound body) =
  lemma_exists_case u sch i bound body

let lemma_exists_model (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i)
          (ensures E.exists_model sch (TR.booleans u) i) =
  introduce forall (bound:list sort) (body:Q.ghost_body (TR.carrier u) sch bound).
    E.exists_case sch (TR.booleans u) i bound body
  with lemma_e_exists_case u sch i bound body

(* ---------------------------------------------------------------------- *)
(* 2. Root truth of the original assertions                                 *)
(* ---------------------------------------------------------------------- *)

let lemma_holds_agreement (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch) (e:expr)
  : Lemma (requires TR.root_model u sch i)
          (ensures T.truth sch (TR.booleans u) (SR.root_scalars u) i e == root_holds u sch i e) =
  if D.scoped [] e && get_sort e = bool_sort then
    SR.lemma_truth_agreement u sch i [] (empty_root u sch) e

let rec lemma_truths_agreement (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch) (es:list expr)
  : Lemma (requires TR.root_model u sch i)
          (ensures T.truths sch (TR.booleans u) (SR.root_scalars u) i es == root_truths u sch i es)
          (decreases es) =
  match es with
  | [] -> ()
  | e :: rest -> lemma_holds_agreement u sch i e; lemma_truths_agreement u sch i rest

(* ---------------------------------------------------------------------- *)
(* 3. The node theorem: one checked rule application under ONE root model  *)
(* ---------------------------------------------------------------------- *)

(* Every rule path of Z3.Proof.Checker.check_node_cached that reports no
   pending obligation (Asserted, Hypothesis, quantifier instantiation,
   flattening, lemma discharge, the NNF certificate replay, the
   propositional, equality, congruence, Int-arithmetic, typed Int/Real
   Farkas and datatype consequence kernels, and the recomputed linear Int
   consequence) preserves the truth of the checked fact in the
   Sorted interpretation over i. Its quantifier hypotheses (universal,
   elimination and existential) are DERIVED from R1 (section 1) and its Real
   laws from R2 (Z3.Arith.Real.ModelAgreement), both of the same i. This is the
   NODE theorem; the document theorem (section 4) is its induction over the
   actual DAG. *)
let lemma_root_check_node (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                          (assertions:list expr) (node:U.proof_node) (fact:U.checked_fact)
  : Lemma (requires TR.root_model u sch i /\
                    T.truths sch (TR.booleans u) (SR.root_scalars u) i assertions /\
                    SP.facts_hold sch (TR.booleans u) (SR.root_scalars u) i node.U.premises /\
                    SP.facts_valid sch node.U.premises /\
                    SP.check_node_cached sch assertions node == Some (fact, 0))
          (ensures SP.fact_holds sch (TR.booleans u) (SR.root_scalars u) i fact) =
  lemma_forall_model u sch i;
  lemma_forall_elimination_model u sch i;
  lemma_exists_model u sch i;
  if RL.real_primitive sch then RR.lemma_root_real_model u sch i;
  DR.lemma_root_division_laws u sch i;
  SP.lemma_check_node_cached sch (TR.booleans u) (SR.root_scalars u) i assertions node fact

(* ---------------------------------------------------------------------- *)
(* 4. The document theorem over the ACTUAL checker (Z3.Proof.Checker)          *)
(* ---------------------------------------------------------------------- *)

(* For EVERY root model i (R1-R6) over a checked schema: if the actual
   Z3.Proof.Checker.check_document (the real DAG walk: original assertions,
   entries in order, premises looked up among EARLIER entries only, the
   root fact `false` with no open hypothesis, total pending count 0)
   returns Some 0, then the original assertions are not all true in i.
   Proved by the existing induction SP.lemma_check_document; its only model
   hypotheses (forall semantics, Real laws) are derived from R1 and R2; no
   cache or body truth is assumed. *)
let lemma_root_check_document (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                              (doc:P.document)
  : Lemma (requires TR.root_model u sch i /\ SP.check_document sch doc == Some 0)
          (ensures not (root_truths u sch i doc.P.assertions)) =
  lemma_forall_model u sch i;
  lemma_forall_elimination_model u sch i;
  lemma_exists_model u sch i;
  if RL.real_primitive sch then RR.lemma_root_real_model u sch i;
  if SP.needs_real_semantics sch doc.P.entries then SP.lemma_needs_real_primitive sch doc.P.entries;
  DR.lemma_root_division_laws u sch i;
  SP.lemma_check_document sch (TR.booleans u) (SR.root_scalars u) i doc;
  lemma_truths_agreement u sch i doc.P.assertions

(* The array replay route adds its checked array kernel explicitly; the root
   model contract above remains unchanged. *)
let lemma_root_check_document_array (u:TR.uninterpreted) (sch:S.checked_schema)
                              (i:TR.interp u sch)
                              (arrays:SP.array_kernel sch (TR.booleans u) (SR.root_scalars u) i)
                              (doc:P.document)
  : Lemma (requires TR.root_model u sch i /\ SP.check_document_array sch doc == Some 0)
          (ensures not (root_truths u sch i doc.P.assertions)) =
  lemma_forall_model u sch i;
  lemma_forall_elimination_model u sch i;
  lemma_exists_model u sch i;
  if RL.real_primitive sch then RR.lemma_root_real_model u sch i;
  if SP.needs_real_semantics sch doc.P.entries then SP.lemma_needs_real_primitive sch doc.P.entries;
  DR.lemma_root_division_laws u sch i;
  SP.lemma_check_document_array sch (TR.booleans u) (SR.root_scalars u) i arrays doc;
  lemma_truths_agreement u sch i doc.P.assertions

(* ---------------------------------------------------------------------- *)
(* 5. L2: the root-specific document gate (pure, OFF the default route)     *)
(* ---------------------------------------------------------------------- *)

(* --- What Z3.Proof.Checker actually READS of a document (proved, not
   assumed). Z3.Proof.Checker.check_document reads the schema, the original
   assertions, the root index and, for each entry, its formula, its
   premise ids and its rule; there is no definition expansion and no
   normalization of entry terms before the kernels (SP.prepare_entry_from
   only checks D.scoped/in_context of e.formula and classifies it). Of the
   rule it distinguishes exactly ten shapes (check_node_cached:
   Asserted, Hypothesis, LemmaRule, PullQuantifier, QuantifierInstantiation
   with its argument list, ArithmeticFarkas and ArithmeticBound WITH their
   coefficient lists, which SP.arithmetic_farkas and SP.real_farkas replay, RewriteRule, which
   SP.real_rewrite, SP.ite_rewrite and SP.product_rewrite read for premise-free closed equations,
   ElimUnused and DestructiveEquality, which SP.unused_elimination and
   SP.der_rewrite read for premise-free closed equations, and
   QuantifierIntroduction WITH its
   binder certificate, which the certificate replay (Z3.Quantifier.NnfReplay,
   SP.nnf_verdict) reads when its root is nnf-neg, nnf-pos or quant-intro);
   the epsilon route (check_document_epsilon, section 6) also distinguishes
   Skolemization and collects the closed Skolem steps inside consumed NNF
   certificates.
   Every other rule, with every other payload (Gomory, PAC, rule names), is
   judged identically; in particular the coefficient-free linear Int
   consequence (SP.linear_consequence) reads only the entry formula and the
   premise propositions (the formulas
   of earlier entries) and recomputes its weights, never a payload, and the
   closed Real order clauses (SP.real_order) read only the entry formula (any
   rule but the leaves and the lemma rule), whose terms are covered below. The read
   view KEEPS the Farkas coefficients, the RewriteRule, ElimUnused and DestructiveEquality labels,
   the ApplyDefinition and th-lemma labels used by replay kernels,
   the binder certificates and the Skolemization label (erasing them would
   change the decision); lemma_document_read_view proves that the decision
   equals the decision on the read view, which drops the
   declarations/expressions tables and every other payload. So the covered
   terms below (assertions, entry formulas, instantiation arguments and the
   entry formulas of consumed certificates) are all DOCUMENT terms the
   checker reads; the Farkas coefficients are numbers, not terms, and the
   atoms of a typed Int/Real Farkas replay are subterms of covered premise
   and conclusion formulas. The
   checker also builds internal terms of its own
   (the canonical false, equality and Boolean wrappers, field equalities, the
   instances of instantiation and the Int bounds x <= y, x >= y of the linear
   consequence); those are not gated, and need not be: the
   falsity proof above (lemma_root_check_document) holds in every root
   model for every document with Some 0, covered or not. Coverage only
   restricts which certified documents are read as SMT queries; it is not
   used by the abstract root-class falsity proof. *)
#push-options "--fuel 2 --ifuel 0"
let lemma_node_shape (s:S.checked_schema) (assertions:list expr) (node:U.proof_node)
  : Lemma (SP.check_node_cached s assertions node ==
           SP.check_node_cached s assertions ({ node with U.kind = rule_shape node.U.kind })) =
  if node.U.kind = U.Unverified "th-lemma" then () else match node.U.kind with
  | U.Asserted | U.Hypothesis | U.LemmaRule | U.PullQuantifier | U.QuantifierInstantiation _
  | U.ArithmeticFarkas _ | U.ArithmeticBound _ | U.ArithmeticLattice _ | U.ApplyDefinition | U.DefAxiom | U.DefinitionIntroduction | U.RewriteRule | U.ElimUnused | U.DestructiveEquality | U.Skolemization
  | U.QuantifierIntroduction _ -> ()
  | _ ->
    let node' = { node with U.kind = rule_shape node.U.kind } in
    assert (not (SP.arithmetic_farkas node) /\ not (SP.arithmetic_farkas node'));
    assert (not (SP.arithmetic_lattice node) /\ not (SP.arithmetic_lattice node'));
    assert (not (SP.expanded_definition_axiom node) /\ not (SP.expanded_definition_axiom node'));
    assert (not (SP.definition_axiom_search node) /\ not (SP.definition_axiom_search node'));
    assert (not (SP.conditional_definition node) /\ not (SP.conditional_definition node'));
    assert (not (SP.int_bounds_rewrite node) /\ not (SP.int_bounds_rewrite node'));
    assert (not (SP.sorted_rewrite node) /\ not (SP.sorted_rewrite node'));
    assert (not (SP.real_farkas s node) /\ not (SP.real_farkas s node'));
    assert (not (SP.real_rewrite s node) /\ not (SP.real_rewrite s node'));
    assert (not (SP.real_product s node) /\ not (SP.real_product s node'));
    assert (SP.real_product_clause s node == SP.real_product_clause s node');
    assert (not (SP.integer_product node) /\ not (SP.integer_product node'));
    assert (SP.real_equality s node == SP.real_equality s node');
    assert (SP.real_order s node == SP.real_order s node');
    assert (SP.division_order node == SP.division_order node');
    assert (SP.nnf_verdict s assertions node == SP.nnf_verdict s assertions node');
    assert (not (SP.ite_rewrite node) /\ not (SP.ite_rewrite node'));
    assert (not (SP.product_rewrite node) /\ not (SP.product_rewrite node'));
    assert (not (SP.unused_elimination node) /\ not (SP.unused_elimination node'));
    assert (not (SP.der_rewrite node) /\ not (SP.der_rewrite node'));
    assert (not (SP.lemma_step node) /\ not (SP.lemma_step node'));
    assert (not (SP.quantifier_instantiation node) /\ not (SP.quantifier_instantiation node'));
    assert (not (SP.quantifier_flattening node) /\ not (SP.quantifier_flattening node'));
    ()
#pop-options

let rec lemma_entries_read_view (s:S.checked_schema) (assertions:list expr)
                                (cache:Z3.Proof.Index.index_tree U.checked_fact) (next pending:nat)
                                (entries:list P.entry)
  : Lemma (ensures SP.check_entries s assertions cache next pending entries ==
                   SP.check_entries s assertions cache next pending (L.map shape_entry entries))
          (decreases entries) =
  match entries with
  | [] -> ()
  | e :: rest ->
    (match SP.prepare_entry s cache e with
     | None -> ()
     | Some node ->
       assert (SP.prepare_entry s cache (shape_entry e) ==
               Some ({ node with U.kind = rule_shape node.U.kind }));
       lemma_node_shape s assertions node;
       (match SP.check_node_cached s assertions node with
        | None -> ()
        | Some (fact, local) ->
          lemma_entries_read_view s assertions (Z3.Proof.Index.index_put cache next fact) (next + 1)
            (pending + local) rest))

let lemma_document_read_view (schema:S.schema) (doc:P.document)
  : Lemma (SP.check_document schema doc == SP.check_document schema (read_view doc)) =
  if S.valid schema then lemma_entries_read_view schema doc.P.assertions Z3.Proof.Index.Empty 0 0 doc.P.entries

(* The terms carried by a rule shape: the instantiation arguments (the
   entry formulas of a binder certificate are covered separately, at the
   scopes the guard assigns them, by certificate_covered). *)
let lemma_certified_schema (schema:S.schema) (doc:P.document)
  : Lemma (requires check_root_document schema doc == RootCertified)
          (ensures S.valid schema /\ TR.supported schema /\ SP.check_document schema doc == Some 0 /\
                   root_covered schema doc) = ()

(* The gate, too, reads only the read view: the native declarations and
   expressions tables and every rule payload other than instantiation
   arguments and Farkas coefficients never change its verdict. *)
let rec lemma_entries_covered_view (sigma:V.signature) (es:list P.entry)
  : Lemma (entries_covered sigma (L.map shape_entry es) == entries_covered sigma es) (decreases es) =
  match es with [] -> () | _ :: rest -> lemma_entries_covered_view sigma rest

let lemma_root_read_view (schema:S.schema) (doc:P.document)
  : Lemma (check_root_document schema doc == check_root_document schema (read_view doc)) =
  lemma_document_read_view schema doc;
  lemma_entries_covered_view (S.signature schema) doc.P.entries

(* Coverage consequences on the actual document data: every node occurring
   in an original assertion, an entry formula or an instantiation argument
   is supported and law-ready (TR.lemma_document_node), and the term is
   typed (D.scoped). *)
let rec lemma_scoped_mem (es:list expr) (e:expr)
  : Lemma (requires D.scoped_args [] es /\ L.mem e es) (ensures D.scoped [] e) (decreases es) =
  match es with [] -> () | d :: rest -> if d = e then () else lemma_scoped_mem rest e

let rec lemma_entries_covered_mem (sigma:V.signature) (es:list P.entry) (e:P.entry)
  : Lemma (requires entries_covered sigma es /\ L.mem e es) (ensures entry_covered sigma e) (decreases es) =
  match es with [] -> () | d :: rest -> if d = e then () else lemma_entries_covered_mem sigma rest e

let lemma_certified_assertion_node (schema:S.schema) (doc:P.document) (a x:expr)
  : Lemma (requires check_root_document schema doc == RootCertified /\ L.mem a doc.P.assertions /\ TR.occurs x a)
          (ensures TR.supported schema /\ D.scoped [] a /\
                   TR.supported_expression (S.signature schema) x /\ TR.node_ready (S.signature schema) x) =
  lemma_scoped_mem doc.P.assertions a;
  TR.lemma_document_node schema doc.P.assertions a x

let lemma_certified_entry_node (schema:S.schema) (doc:P.document) (e:P.entry) (t x:expr)
  : Lemma (requires check_root_document schema doc == RootCertified /\ L.mem e doc.P.entries /\
                    (t == e.P.formula \/ L.mem t (rule_terms e.P.rule)) /\ TR.occurs x t)
          (ensures D.scoped [] t /\
                   TR.supported_expression (S.signature schema) x /\ TR.node_ready (S.signature schema) x) =
  lemma_entries_covered_mem (S.signature schema) doc.P.entries e;
  if t = e.P.formula then TR.lemma_document_node schema [t] t x
  else begin
    lemma_scoped_mem (rule_terms e.P.rule) t;
    TR.lemma_document_node schema (rule_terms e.P.rule) t x
  end

let rec lemma_binder_entry_covered (sigma:V.signature) (bs:list U.binder_entry) (b:U.binder_entry)
  : Lemma (requires binder_entries_covered sigma bs /\ L.mem b bs)
          (ensures TR.supported_expression sigma b.U.binder_formula)
          (decreases bs) =
  match bs with [] -> () | d :: rest -> if d = b then () else lemma_binder_entry_covered sigma rest b

(* The internal terms of a certificate the replay consumes (NNF or
   quant-intro root): in a certified document the certificate passed the
   scope guard and every node of every one of its entry formulas is
   supported and law-ready. *)
let lemma_certified_certificate_node (schema:S.schema) (doc:P.document) (e:P.entry)
                                     (c:U.binder_certificate) (b:U.binder_entry) (x:expr)
  : Lemma (requires check_root_document schema doc == RootCertified /\ L.mem e doc.P.entries /\
                    e.P.rule == U.QuantifierIntroduction c /\ NR.consumed_root c /\
                    L.mem b c.U.binder_entries /\ TR.occurs x b.U.binder_formula)
          (ensures NR.certificate_scoped c /\
                   TR.supported_expression (S.signature schema) x /\ TR.node_ready (S.signature schema) x) =
  lemma_entries_covered_mem (S.signature schema) doc.P.entries e;
  lemma_binder_entry_covered (S.signature schema) c.U.binder_entries b;
  TR.lemma_document_node schema [b.U.binder_formula] b.U.binder_formula x

(* The binder sorts of every entry of a consumed certificate are supported
   too (quant-intro and quantifier steps read their bodies at
   `L.rev bs @ scope`, so every sort a body is typed at is covered). *)
let rec lemma_binder_sorts_covered (sigma:V.signature) (bs:list U.binder_entry) (b:U.binder_entry) (ss:list sort)
  : Lemma (requires binder_entries_covered sigma bs /\ L.mem b bs /\ b.U.binder_sorts == Some ss)
          (ensures TR.supported_sorts sigma ss)
          (decreases bs) =
  match bs with [] -> () | d :: rest -> if d = b then () else lemma_binder_sorts_covered sigma rest b ss

let lemma_certified_certificate_sorts (schema:S.schema) (doc:P.document) (e:P.entry)
                                      (c:U.binder_certificate) (b:U.binder_entry) (ss:list sort)
  : Lemma (requires check_root_document schema doc == RootCertified /\ L.mem e doc.P.entries /\
                    e.P.rule == U.QuantifierIntroduction c /\ NR.consumed_root c /\
                    L.mem b c.U.binder_entries /\ b.U.binder_sorts == Some ss)
          (ensures TR.supported_sorts (S.signature schema) ss) =
  lemma_entries_covered_mem (S.signature schema) doc.P.entries e;
  lemma_binder_sorts_covered (S.signature schema) c.U.binder_entries b ss

(* The original assertions of an accepted document are closed Boolean
   terms: DERIVED from the checker's own result (SP.check_document tests
   SP.boolean_expressions on them), so the falsification below is never
   the vacuous falsity of an ill-scoped or non-Boolean assertion. *)
let rec lemma_typed_assertions (s:S.checked_schema) (es:list expr)
  : Lemma (requires SP.boolean_expressions s es) (ensures typed_assertions es) (decreases es) =
  match es with [] -> () | _ :: rest -> lemma_typed_assertions s rest

let lemma_checked_assertions_typed (schema:S.schema) (doc:P.document)
  : Lemma (requires Some? (SP.check_document schema doc)) (ensures typed_assertions doc.P.assertions) =
  lemma_typed_assertions schema doc.P.assertions

(* Among typed assertions that are not all root-true, one is root-FALSE:
   its (well-typed) root evaluation has truth false. *)
let rec lemma_false_member (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch) (es:list expr)
  : Lemma (requires typed_assertions es /\ not (root_truths u sch i es))
          (ensures exists (a:expr). L.mem a es /\ D.scoped [] a /\ get_sort a == bool_sort /\
                                    not (root_holds u sch i a))
          (decreases es) =
  match es with
  | [] -> ()
  | e :: rest -> if root_holds u sch i e then lemma_false_member u sch i rest

(* L2, the certified document theorem, for ANY checked schema: a
   RootCertified verdict implies the schema is supported and the original
   assertions are typed (both derived from the verdict), and in EVERY root
   model i, for every carrier choice u, some original assertion is false. *)
let lemma_root_certified (u:TR.uninterpreted) (sch:S.checked_schema) (doc:P.document) (i:TR.interp u sch)
  : Lemma (requires check_root_document sch doc == RootCertified /\ TR.root_model u sch i)
          (ensures TR.supported sch /\ root_covered sch doc /\ typed_assertions doc.P.assertions /\
                   not (root_truths u sch i doc.P.assertions) /\
                   (exists (a:expr). L.mem a doc.P.assertions /\ D.scoped [] a /\ get_sort a == bool_sort /\
                                     not (root_holds u sch i a))) =
  lemma_checked_assertions_typed sch doc;
  lemma_root_check_document u sch i doc;
  lemma_false_member u sch i doc.P.assertions

(* Unconditional standard corollary: for EVERY u and EVERY free choice uf,
   the standard root model (L1) falsifies a certified document. No legacy
   model_sound, no assumed hypothesis. *)
let lemma_standard_certified (u:TR.uninterpreted) (sch:S.checked_schema) (uf:TR.symbols u sch)
                             (doc:P.document)
  : Lemma (requires check_root_document sch doc == RootCertified)
          (ensures TR.root_model u sch (TR.standard u sch uf) /\
                   not (root_truths u sch (TR.standard u sch uf) doc.P.assertions)) =
  TR.lemma_standard_root u sch uf;
  lemma_root_certified u sch doc (TR.standard u sch uf)

(* ---------------------------------------------------------------------- *)
(* 6. The Hilbert-epsilon route (SP.check_document_epsilon)                 *)
(* ---------------------------------------------------------------------- *)

(* 6a. The choice: ONE ghost choice of a whole typed witness tuple over the
   root carriers (E.ghost_choice, built from the installed
   FStar.IndefiniteDescription ghost API only), with the root default
   values as the fallback tuple. No axiom, no hypothesis on i. *)
let lemma_root_selected (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                        (d:E.definition sch)
  : Lemma (requires TR.root_model u sch i /\
                    T.truth sch (TR.booleans u) (SR.root_scalars u) i (SK.source d))
          (ensures E.goal sch (TR.booleans u) (SR.root_scalars u) i d
                     (E.selected sch (TR.booleans u) (SR.root_scalars u) (root_choice u sch) i d)) =
  lemma_forall_model u sch i;
  lemma_exists_model u sch i;
  E.lemma_source_goal sch (TR.booleans u) (SR.root_scalars u) i d

(* A realizable instance: the standard root model, for EVERY u and uf. *)
let lemma_standard_selected (u:TR.uninterpreted) (sch:S.checked_schema) (uf:TR.symbols u sch)
                            (d:E.definition sch)
  : Lemma (requires T.truth sch (TR.booleans u) (SR.root_scalars u) (TR.standard u sch uf) (SK.source d))
          (ensures TR.root_model u sch (TR.standard u sch uf) /\
                   E.goal sch (TR.booleans u) (SR.root_scalars u) (TR.standard u sch uf) d
                     (E.selected sch (TR.booleans u) (SR.root_scalars u) (root_choice u sch)
                        (TR.standard u sch uf) d)) =
  TR.lemma_standard_root u sch uf;
  lemma_root_selected u sch (TR.standard u sch uf) d

(* 6b. The epsilon document theorem, for EVERY root model i: if the actual
   epsilon route accepts (Some 0), the ORIGINAL assertions are not all
   root-true in i. SP.lemma_check_document_epsilon is instantiated with
   root_choice and with the universal AND existential laws of the SAME i
   (derived from R1, never assumed) and its Real laws (derived from R2 when
   the schema gate holds); its fresh extensions of i are internal to its
   proof (6c shows they are root models again; the Real laws transfer by
   SP.lemma_full_extension_real_model). *)
let lemma_root_check_document_epsilon (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                                      (doc:P.document)
  : Lemma (requires TR.root_model u sch i /\ SP.check_document_epsilon sch doc == Some 0)
          (ensures not (root_truths u sch i doc.P.assertions)) =
  lemma_forall_model u sch i;
  lemma_exists_model u sch i;
  if RL.real_primitive sch then RR.lemma_root_real_model u sch i;
  DR.lemma_root_division_laws u sch i;
  SP.lemma_check_document_epsilon sch (TR.booleans u) (SR.root_scalars u) (root_choice u sch) i doc;
  lemma_truths_agreement u sch i doc.P.assertions

(* 6c. Choice extensions preserve the root laws. A witness is an
   uninterpreted constant outside the schema, with no recognizer and no
   accessor (E.constant_safe), so overriding it changes no law of R1-R6. *)
let rec lemma_witness_safe (sch:S.checked_schema) (ws:list SK.witness) (f:func_decl)
  : Lemma (requires E.safe_witnesses sch ws /\ Some? (SK.component f ws))
          (ensures E.constant_safe sch f)
          (decreases ws) =
  match ws with
  | [] -> ()
  | (_, g) :: rest -> if f <> g then lemma_witness_safe sch rest f

(* An uninterpreted declaration is outside every root theory operator. *)
#push-options "--z3rlimit_factor 4"
let lemma_free_declaration (sigma:V.signature) (f:func_decl)
  : Lemma (requires f.interp == None) (ensures TR.classify sigma f == TR.Other) =
  assert (TR.connective f == TR.Other);
  assert (Z3.Arith.Linear.Syntax.numeral (App f []) == None);
  assert (Z3.Arith.Linear.Syntax.operation_of f (S.dummy_fields f.domain) == None);
  assert (not (TR.canonical_int_division f false) /\ not (TR.canonical_int_division f true));
  (match f.domain with
   | [a; _] -> assert (Z3.Arith.Linear.Syntax.comparison (App f [Var 0 a; Var 0 a]) == None)
   | _ -> ());
  assert (TR.numeric sigma f == TR.Other);
  assert (TR.array_op sigma f == TR.Other)
#pop-options

let lemma_override_application (u:TR.uninterpreted) (sch:S.checked_schema) (d:E.definition sch)
                               (vs:V.arguments (TR.carrier u) (S.signature sch) (L.rev d.SK.bound_sorts))
                               (i:TR.interp u sch) (f:func_decl)
                               (xs:V.arguments (TR.carrier u) (S.signature sch) f.domain)
  : Lemma (requires SK.component f d.SK.witnesses == None)
          (ensures (E.override sch d vs i).V.application f xs == i.V.application f xs) =
  ()

let lemma_override_quantifier_laws (u:TR.uninterpreted) (sch:S.checked_schema) (d:E.definition sch)
                                   (vs:V.arguments (TR.carrier u) (S.signature sch) (L.rev d.SK.bound_sorts))
                                   (i:TR.interp u sch)
  : Lemma (requires TR.quantifier_laws u sch i /\ TR.lambda_law u sch i)
          (ensures TR.quantifier_laws u sch (E.override sch d vs i) /\
                   TR.lambda_law u sch (E.override sch d vs i)) =
  let j = E.override sch d vs i in
  assert (j.V.quantification == i.V.quantification);
  introduce forall (bound:list sort) (body:TR.body_of u sch bound bool_sort).
    TR.forall_case u sch j bound body
  with assert (TR.forall_case u sch i bound body);
  introduce forall (bound:list sort) (body:TR.body_of u sch bound bool_sort).
    TR.exists_case u sch j bound body
  with assert (TR.exists_case u sch i bound body)

let lemma_override_operator_law (u:TR.uninterpreted) (sch:S.checked_schema) (d:E.definition sch)
                                (vs:V.arguments (TR.carrier u) (S.signature sch) (L.rev d.SK.bound_sorts))
                                (i:TR.interp u sch)
  : Lemma (requires TR.operator_law u sch i /\ TR.constructor_law u sch i)
          (ensures TR.operator_law u sch (E.override sch d vs i) /\
                   TR.constructor_law u sch (E.override sch d vs i)) =
  let j = E.override sch d vs i in
  introduce forall (f:func_decl) (xs:TR.targuments u sch f.domain).
    (not (TR.datatype_kind f) /\ Some? (TR.interpreted u sch f xs)) ==>
    j.V.application f xs == Some?.v (TR.interpreted u sch f xs)
  with (
    if Some? (SK.component f d.SK.witnesses) then (
      lemma_witness_safe sch d.SK.witnesses f;
      lemma_free_declaration (S.signature sch) f)
    else lemma_override_application u sch d vs i f xs);
  introduce forall (f:func_decl{L.mem f (S.signature sch)}) (xs:TR.targuments u sch f.domain).
    j.V.application f xs == V.construct (S.signature sch) f xs
  with (
    if Some? (SK.component f d.SK.witnesses) then lemma_witness_safe sch d.SK.witnesses f
    else lemma_override_application u sch d vs i f xs)

let lemma_override_recognizer_at (u:TR.uninterpreted) (sch:S.checked_schema) (d:E.definition sch)
                                 (vs:V.arguments (TR.carrier u) (S.signature sch) (L.rev d.SK.bound_sorts))
                                 (i:TR.interp u sch) (f:func_decl)
  : Lemma (requires TR.recognizer_at u sch i f)
          (ensures TR.recognizer_at u sch (E.override sch d vs i) f) =
  if Some? (SK.component f d.SK.witnesses) then lemma_witness_safe sch d.SK.witnesses f
  else match S.find_recognizer f sch.S.cases with
  | None -> ()
  | Some c ->
    introduce forall (v:TR.tvalue u sch c.S.constructor.range).
      TR.recognizer_case u sch (E.override sch d vs i) f c v
    with (
      assert (f.domain == [c.S.constructor.range]);
      assert_norm (V.fields_have_sorts (S.signature sch) [c.S.constructor.range] [v] ==
                   V.has_sort (S.signature sch) c.S.constructor.range v);
      lemma_override_application u sch d vs i f [v])

let lemma_override_accessor_at (u:TR.uninterpreted) (sch:S.checked_schema) (d:E.definition sch)
                               (vs:V.arguments (TR.carrier u) (S.signature sch) (L.rev d.SK.bound_sorts))
                               (i:TR.interp u sch) (f:func_decl)
  : Lemma (requires TR.accessor_at u sch i f)
          (ensures TR.accessor_at u sch (E.override sch d vs i) f) =
  if Some? (SK.component f d.SK.witnesses) then lemma_witness_safe sch d.SK.witnesses f
  else match S.find_accessor f sch.S.cases with
  | None -> ()
  | Some r ->
    introduce forall (ys:TR.targuments u sch r.S.matched_case.S.constructor.domain).
      TR.accessor_case u sch (E.override sch d vs i) f r ys
    with (
      assert (f.domain == [r.S.matched_case.S.constructor.range]);
      let v = S.constructor_value sch r.S.matched_case ys in
      assert_norm (V.fields_have_sorts (S.signature sch) [r.S.matched_case.S.constructor.range] [v] ==
                   V.has_sort (S.signature sch) r.S.matched_case.S.constructor.range v);
      lemma_override_application u sch d vs i f [v])

let lemma_override_remainder_zero (u:TR.uninterpreted) (sch:S.checked_schema) (d:E.definition sch)
    (vs:V.arguments (TR.carrier u) (S.signature sch) (L.rev d.SK.bound_sorts)) (i:TR.interp u sch)
  : Lemma (requires TR.remainder_zero_law u sch i)
          (ensures TR.remainder_zero_law u sch (E.override sch d vs i)) =
  introduce forall (f:func_decl) (xs:TR.targuments u sch f.domain).
    TR.remainder_zero_case u sch (E.override sch d vs i) f xs
  with (
    if TR.classify (S.signature sch) f = TR.IntRem then (
      TR.lemma_int_rem_alias sch f;
      if Some? (SK.component f d.SK.witnesses) then lemma_witness_safe sch d.SK.witnesses f
      else lemma_override_application u sch d vs i f xs;
      let g = TR.modulo_alias f in
      if Some? (SK.component g d.SK.witnesses) then lemma_witness_safe sch d.SK.witnesses g
      else lemma_override_application u sch d vs i g xs;
      assert (TR.remainder_zero_case u sch i f xs)))

let lemma_root_override (u:TR.uninterpreted) (sch:S.checked_schema) (d:E.definition sch)
                        (vs:V.arguments (TR.carrier u) (S.signature sch) (L.rev d.SK.bound_sorts))
                        (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i)
          (ensures TR.root_model u sch (E.override sch d vs i)) =
  lemma_override_quantifier_laws u sch d vs i;
  lemma_override_operator_law u sch d vs i;
  lemma_override_remainder_zero u sch d vs i;
  introduce forall (f:func_decl). TR.recognizer_at u sch (E.override sch d vs i) f
  with (assert (TR.recognizer_at u sch i f); lemma_override_recognizer_at u sch d vs i f);
  introduce forall (f:func_decl). TR.accessor_at u sch (E.override sch d vs i) f
  with (assert (TR.accessor_at u sch i f); lemma_override_accessor_at u sch d vs i f)

(* Every iterated choice extension (E.build: one fresh override per
   definition, in context order) of a root model is a root model. *)
let rec lemma_root_build (u:TR.uninterpreted) (sch:S.checked_schema)
                         (bc:S.boolean_carrier (TR.carrier u)) (eq:T.scalar_model (TR.carrier u))
                         (choice:E.hilbert_choice (TR.carrier u) sch) (ds:list (E.definition sch))
                         (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i)
          (ensures TR.root_model u sch (E.build sch bc eq choice ds i))
          (decreases ds) =
  match ds with
  | [] -> ()
  | d :: rest ->
    lemma_root_build u sch bc eq choice rest i;
    let older = E.build sch bc eq choice rest i in
    lemma_root_override u sch d (E.selected sch bc eq choice older d) older

(* 6c'. The same for the dependent extension (Z3.Quantifier.DependentSkolem): a
   dependent witness is an uninterpreted FUNCTION outside the schema, with
   no recognizer and no accessor and no theory classification
   (DS.function_safe), so overriding it changes no law of R1-R6. *)
let lemma_doverride_application (u:TR.uninterpreted) (sch:S.checked_schema)
                                (bc:S.boolean_carrier (TR.carrier u)) (eq:T.scalar_model (TR.carrier u))
                                (choice:E.hilbert_choice (TR.carrier u) sch) (d:DS.definition sch)
                                (i:TR.interp u sch) (f:func_decl)
                                (xs:V.arguments (TR.carrier u) (S.signature sch) f.domain)
  : Lemma (requires SK.component f d.SK.witnesses == None)
          (ensures (DS.doverride sch bc eq choice d i).V.application f xs == i.V.application f xs) =
  ()

let lemma_doverride_recognizer_at (u:TR.uninterpreted) (sch:S.checked_schema)
                                  (bc:S.boolean_carrier (TR.carrier u)) (eq:T.scalar_model (TR.carrier u))
                                  (choice:E.hilbert_choice (TR.carrier u) sch) (d:DS.definition sch)
                                  (i:TR.interp u sch) (f:func_decl)
  : Lemma (requires TR.recognizer_at u sch i f)
          (ensures TR.recognizer_at u sch (DS.doverride sch bc eq choice d i) f) =
  if Some? (SK.component f d.SK.witnesses) then DS.lemma_safe_component sch d.SK.witnesses f
  else match S.find_recognizer f sch.S.cases with
  | None -> ()
  | Some c ->
    introduce forall (v:TR.tvalue u sch c.S.constructor.range).
      TR.recognizer_case u sch (DS.doverride sch bc eq choice d i) f c v
    with (
      assert (f.domain == [c.S.constructor.range]);
      assert_norm (V.fields_have_sorts (S.signature sch) [c.S.constructor.range] [v] ==
                   V.has_sort (S.signature sch) c.S.constructor.range v);
      lemma_doverride_application u sch bc eq choice d i f [v])

let lemma_doverride_accessor_at (u:TR.uninterpreted) (sch:S.checked_schema)
                                (bc:S.boolean_carrier (TR.carrier u)) (eq:T.scalar_model (TR.carrier u))
                                (choice:E.hilbert_choice (TR.carrier u) sch) (d:DS.definition sch)
                                (i:TR.interp u sch) (f:func_decl)
  : Lemma (requires TR.accessor_at u sch i f)
          (ensures TR.accessor_at u sch (DS.doverride sch bc eq choice d i) f) =
  if Some? (SK.component f d.SK.witnesses) then DS.lemma_safe_component sch d.SK.witnesses f
  else match S.find_accessor f sch.S.cases with
  | None -> ()
  | Some r ->
    introduce forall (ys:TR.targuments u sch r.S.matched_case.S.constructor.domain).
      TR.accessor_case u sch (DS.doverride sch bc eq choice d i) f r ys
    with (
      assert (f.domain == [r.S.matched_case.S.constructor.range]);
      let v = S.constructor_value sch r.S.matched_case ys in
      assert_norm (V.fields_have_sorts (S.signature sch) [r.S.matched_case.S.constructor.range] [v] ==
                   V.has_sort (S.signature sch) r.S.matched_case.S.constructor.range v);
      lemma_doverride_application u sch bc eq choice d i f [v])

let lemma_doverride_operator_law (u:TR.uninterpreted) (sch:S.checked_schema)
                                 (bc:S.boolean_carrier (TR.carrier u)) (eq:T.scalar_model (TR.carrier u))
                                 (choice:E.hilbert_choice (TR.carrier u) sch) (d:DS.definition sch)
                                 (i:TR.interp u sch)
  : Lemma (requires TR.operator_law u sch i /\ TR.constructor_law u sch i)
          (ensures TR.operator_law u sch (DS.doverride sch bc eq choice d i) /\
                   TR.constructor_law u sch (DS.doverride sch bc eq choice d i)) =
  let j = DS.doverride sch bc eq choice d i in
  introduce forall (f:func_decl) (xs:TR.targuments u sch f.domain).
    (not (TR.datatype_kind f) /\ Some? (TR.interpreted u sch f xs)) ==>
    j.V.application f xs == Some?.v (TR.interpreted u sch f xs)
  with (
    if Some? (SK.component f d.SK.witnesses) then (
      DS.lemma_safe_component sch d.SK.witnesses f;
      lemma_free_declaration (S.signature sch) f)
    else lemma_doverride_application u sch bc eq choice d i f xs);
  introduce forall (f:func_decl{L.mem f (S.signature sch)}) (xs:TR.targuments u sch f.domain).
    j.V.application f xs == V.construct (S.signature sch) f xs
  with (
    if Some? (SK.component f d.SK.witnesses) then DS.lemma_safe_component sch d.SK.witnesses f
    else lemma_doverride_application u sch bc eq choice d i f xs)

let lemma_doverride_remainder_zero (u:TR.uninterpreted) (sch:S.checked_schema)
    (bc:S.boolean_carrier (TR.carrier u)) (eq:T.scalar_model (TR.carrier u))
    (choice:E.hilbert_choice (TR.carrier u) sch) (d:DS.definition sch) (i:TR.interp u sch)
  : Lemma (requires TR.remainder_zero_law u sch i)
          (ensures TR.remainder_zero_law u sch (DS.doverride sch bc eq choice d i)) =
  introduce forall (f:func_decl) (xs:TR.targuments u sch f.domain).
    TR.remainder_zero_case u sch (DS.doverride sch bc eq choice d i) f xs
  with (
    if TR.classify (S.signature sch) f = TR.IntRem then (
      TR.lemma_int_rem_alias sch f;
      if Some? (SK.component f d.SK.witnesses) then DS.lemma_safe_component sch d.SK.witnesses f
      else lemma_doverride_application u sch bc eq choice d i f xs;
      let g = TR.modulo_alias f in
      if Some? (SK.component g d.SK.witnesses) then DS.lemma_safe_component sch d.SK.witnesses g
      else lemma_doverride_application u sch bc eq choice d i g xs;
      assert (TR.remainder_zero_case u sch i f xs)))

let lemma_root_doverride (u:TR.uninterpreted) (sch:S.checked_schema)
                         (bc:S.boolean_carrier (TR.carrier u)) (eq:T.scalar_model (TR.carrier u))
                         (choice:E.hilbert_choice (TR.carrier u) sch) (d:DS.definition sch)
                         (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i)
          (ensures TR.root_model u sch (DS.doverride sch bc eq choice d i)) =
  let j = DS.doverride sch bc eq choice d i in
  assert (j.V.quantification == i.V.quantification);
  introduce forall (bound:list sort) (body:TR.body_of u sch bound bool_sort).
    TR.forall_case u sch j bound body
  with assert (TR.forall_case u sch i bound body);
  introduce forall (bound:list sort) (body:TR.body_of u sch bound bool_sort).
    TR.exists_case u sch j bound body
  with assert (TR.exists_case u sch i bound body);
  lemma_doverride_operator_law u sch bc eq choice d i;
  lemma_doverride_remainder_zero u sch bc eq choice d i;
  introduce forall (f:func_decl). TR.recognizer_at u sch j f
  with (assert (TR.recognizer_at u sch i f); lemma_doverride_recognizer_at u sch bc eq choice d i f);
  introduce forall (f:func_decl). TR.accessor_at u sch j f
  with (assert (TR.accessor_at u sch i f); lemma_doverride_accessor_at u sch bc eq choice d i f)

let rec lemma_root_dbuild (u:TR.uninterpreted) (sch:S.checked_schema)
                          (bc:S.boolean_carrier (TR.carrier u)) (eq:T.scalar_model (TR.carrier u))
                          (choice:E.hilbert_choice (TR.carrier u) sch) (ds:list (DS.definition sch))
                          (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i)
          (ensures TR.root_model u sch (DS.build sch bc eq choice ds i))
          (decreases ds) =
  match ds with
  | [] -> ()
  | d :: rest ->
    lemma_root_dbuild u sch bc eq choice rest i;
    lemma_root_doverride u sch bc eq choice d (DS.build sch bc eq choice rest i)

(* 6d. The joint positive model of the elaborated document: the root_choice
   extension of a root model i by the definitions the epsilon route
   actually uses (SP.full_extension: the closed context SP.epsilon_context,
   then the dependent context SP.dependent_context on top of it, ONE
   extension per document) is a root model, gives every ORIGINAL assertion
   the same root truth as i (freshness, over every typed binder
   environment), and makes every generated choice equation and every
   dependent closure root-true. *)
let lemma_root_epsilon_extension (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                                 (doc:P.document)
  : Lemma (requires TR.root_model u sch i)
          (ensures TR.root_model u sch (epsilon_extension u sch i doc) /\
                   root_truths u sch (epsilon_extension u sch i doc) doc.P.assertions ==
                     root_truths u sch i doc.P.assertions /\
                   root_truths u sch (epsilon_extension u sch i doc)
                     (SP.epsilon_equations sch (SP.epsilon_context sch doc) doc.P.entries) /\
                   root_truths u sch (epsilon_extension u sch i doc)
                     (DS.closures sch (SP.dependent_context sch doc (SP.epsilon_context sch doc)))) =
  let bc = TR.booleans u in
  let eq = SR.root_scalars u in
  let ds = SP.epsilon_context sch doc in
  let dds = SP.dependent_context sch doc ds in
  let j = epsilon_extension u sch i doc in
  lemma_forall_model u sch i;
  lemma_exists_model u sch i;
  lemma_root_build u sch bc eq (root_choice u sch) ds i;
  lemma_root_dbuild u sch bc eq (root_choice u sch) dds (E.build sch bc eq (root_choice u sch) ds i);
  SP.lemma_full_extension sch bc eq (root_choice u sch) doc i;
  lemma_truths_agreement u sch i doc.P.assertions;
  lemma_truths_agreement u sch j doc.P.assertions;
  lemma_truths_agreement u sch j (SP.epsilon_equations sch ds doc.P.entries);
  lemma_truths_agreement u sch j (DS.closures sch dds)

(* 6d'. The same extension keeps every canonical Real operator: in i and in
   its epsilon extension, every Real numeral, sum, difference, product,
   to_real and comparison has the same Sorted application, and the Real laws
   derived from R2 hold in the extension too (it is a root model again). *)
let lemma_epsilon_real_laws (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                            (doc:P.document)
  : Lemma (requires TR.root_model u sch i /\ RL.real_primitive sch)
          (ensures RL.real_laws sch (TR.booleans u) (SR.root_scalars u)
                     (epsilon_extension u sch i doc) (RR.root_reals u)) =
  lemma_root_epsilon_extension u sch i doc;
  RR.lemma_root_real_laws u sch (epsilon_extension u sch i doc)

#push-options "--z3rlimit_factor 4"
let lemma_epsilon_real_agreement (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                                 (doc:P.document) (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (requires TR.root_model u sch i /\ RL.real_primitive sch /\
                    (RL.Numeral? (RL.classify f) \/ RL.Calculate? (RL.classify f) \/
                     RL.ToReal? (RL.classify f) \/ RL.Compare? (RL.classify f)))
          (ensures T.application sch (TR.booleans u) (SR.root_scalars u) (epsilon_extension u sch i doc) f xs ==
                   T.application sch (TR.booleans u) (SR.root_scalars u) i f xs) =
  let j = epsilon_extension u sch i doc in
  lemma_root_epsilon_extension u sch i doc;
  SR.lemma_application_agreement u sch i f xs;
  SR.lemma_application_agreement u sch j f xs;
  RR.lemma_real_classify sch f;
  match RL.classify f with
  | RL.Numeral _ _ | RL.Calculate _ | RL.ToReal | RL.Compare _ ->
    TR.lemma_operator i f xs;
    TR.lemma_operator j f xs
  | _ -> ()
#pop-options

(* 6e. The root gate of the epsilon route (pure, OFF the default route): the
   decision of SP.check_document_epsilon is reused unchanged; coverage is
   checked on the ORIGINAL document (assertions, every entry formula,
   including the Skolemization entries whose formulas carry the consumed
   definition source, body, binders and witness constants, and the formulas
   of consumed certificates, whose open `sk` steps carry the dependent
   definitions) and on the GENERATED dependent closures (their dependency
   scope adds binder sorts), never on the native tables. *)
let rec lemma_closures_scoped (s:S.checked_schema) (ds:list (DS.definition s))
  : Lemma (D.scoped_args [] (DS.closures s ds)) (decreases ds) =
  match ds with [] -> () | _ :: rest -> lemma_closures_scoped s rest

(* The generated choice equations are built from covered entry formulas:
   each is closed and covered (the equality of the two closed Boolean
   sides of a covered Skolemization formula). *)
let lemma_oeq_sides (sigma:V.signature) (formula a b:expr)
  : Lemma (requires U.classify_fact formula == Some (U.Observational a b) /\
                    TR.supported_expression sigma formula)
          (ensures TR.supported_sort sigma bool_sort /\ TR.supported_expression sigma a /\
                   TR.supported_expression sigma b) =
  match formula with
  | App f [x; y] -> assert (Z3.Proof.Observation.Syntax.is_oeq formula == Some (x, y))
  | _ -> ()

let lemma_boolean_equation_covered (sigma:V.signature) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ get_sort a == bool_sort /\ get_sort b == bool_sort /\
                    TR.supported_sort sigma bool_sort /\ TR.supported_expression sigma a /\
                    TR.supported_expression sigma b)
          (ensures D.scoped [] (R.mk_eq_expr a b) /\ TR.supported_expression sigma (R.mk_eq_expr a b)) =
  assert (TR.supported_sorts sigma [bool_sort; bool_sort]);
  assert (TR.supported_expressions sigma [a; b]);
  assert (D.scoped_args [] [a; b])

let lemma_equation_covered (s:S.checked_schema) (e:P.entry) (d:E.definition s) (a b:expr)
  : Lemma (requires entry_covered (S.signature s) e /\
                    U.classify_fact e.P.formula == Some (U.Observational a b) /\
                    E.definition_of s a b == Some d)
          (ensures D.scoped [] (R.mk_eq_expr a b) /\
                   TR.supported_expression (S.signature s) (R.mk_eq_expr a b)) =
  E.lemma_definition_parts s a b d;
  lemma_oeq_sides (S.signature s) e.P.formula a b;
  lemma_boolean_equation_covered (S.signature s) a b

let rec lemma_inner_equations_covered (s:S.checked_schema) (ds:list (E.definition s))
                                      (bs:list U.binder_entry) (acc:list expr)
  : Lemma (requires binder_entries_covered (S.signature s) bs /\
                    D.scoped_args [] acc /\ TR.supported_expressions (S.signature s) acc)
          (ensures D.scoped_args [] (SP.inner_equations s ds bs acc) /\
                   TR.supported_expressions (S.signature s) (SP.inner_equations s ds bs acc))
          (decreases bs) =
  match bs with
  | [] -> ()
  | b :: rest ->
    if SP.inner_entry s ds b then (
      match SP.inner_definition s b, U.classify_fact b.U.binder_formula with
      | Some d, Some (U.Observational x y) ->
        E.lemma_definition_parts s x y d;
        lemma_oeq_sides (S.signature s) b.U.binder_formula x y;
        lemma_boolean_equation_covered (S.signature s) x y;
        lemma_inner_equations_covered s ds rest (SP.proposition (U.Observational x y) :: acc)
      | _, _ -> ())
    else lemma_inner_equations_covered s ds rest acc

let rec lemma_epsilon_equations_covered (s:S.checked_schema) (ds:list (E.definition s)) (es:list P.entry)
  : Lemma (requires entries_covered (S.signature s) es)
          (ensures D.scoped_args [] (SP.epsilon_equations s ds es) /\
                   TR.supported_expressions (S.signature s) (SP.epsilon_equations s ds es))
          (decreases es) =
  match es with
  | [] -> ()
  | e :: rest ->
    lemma_epsilon_equations_covered s ds rest;
    (match SP.nnf_certificate e with
     | Some c -> lemma_inner_equations_covered s ds c.U.binder_entries (SP.epsilon_equations s ds rest)
     | None -> ());
    if SP.epsilon_entry s ds e then (
      match SP.epsilon_definition s e, U.classify_fact e.P.formula with
      | Some d, Some (U.Observational a b) -> lemma_equation_covered s e d a b
      | _, _ -> ())

let rec lemma_typed_prefix (xs ys:list expr)
  : Lemma (requires typed_assertions (xs @ ys)) (ensures typed_assertions xs) (decreases xs) =
  match xs with [] -> () | _ :: rest -> lemma_typed_prefix rest ys

let lemma_checked_assertions_typed_epsilon (schema:S.schema) (doc:P.document)
  : Lemma (requires Some? (SP.check_document_epsilon schema doc))
          (ensures typed_assertions doc.P.assertions) =
  let ds = SP.epsilon_context schema doc in
  let dds = SP.dependent_context schema doc ds in
  let closed = SP.elaborate_epsilon schema ds doc in
  lemma_checked_assertions_typed schema (SP.elaborate_full schema doc);
  if dds <> [] then lemma_typed_prefix closed.P.assertions (DS.closures schema dds);
  if ds <> [] then lemma_typed_prefix doc.P.assertions (SP.epsilon_equations schema ds doc.P.entries)

(* The certified epsilon theorem, for ANY checked schema and EVERY root
   model i: the schema is supported, the original assertions (and the
   generated equations and dependent closures) are typed and covered, and
   some ORIGINAL assertion is root-false in i. *)
let lemma_root_certified_epsilon (u:TR.uninterpreted) (sch:S.checked_schema) (doc:P.document)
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
                                     not (root_holds u sch i a))) =
  lemma_checked_assertions_typed_epsilon sch doc;
  lemma_epsilon_equations_covered sch (SP.epsilon_context sch doc) doc.P.entries;
  lemma_closures_scoped sch (SP.dependent_context sch doc (SP.epsilon_context sch doc));
  lemma_root_check_document_epsilon u sch i doc;
  lemma_false_member u sch i doc.P.assertions

(* Unconditional standard corollary of the epsilon gate (every u, uf). *)
let lemma_standard_certified_epsilon (u:TR.uninterpreted) (sch:S.checked_schema) (uf:TR.symbols u sch)
                                     (doc:P.document)
  : Lemma (requires check_root_document_epsilon sch doc == RootCertified)
          (ensures TR.root_model u sch (TR.standard u sch uf) /\
                   not (root_truths u sch (TR.standard u sch uf) doc.P.assertions)) =
  TR.lemma_standard_root u sch uf;
  lemma_root_certified_epsilon u sch doc (TR.standard u sch uf)

(* The epsilon route, too, reads only the read view: the Skolemization label,
   the binder certificates and the Farkas coefficients are kept, the native
   tables and every other payload never change its decision or the gate's
   verdict. *)
let lemma_epsilon_definition_view (s:S.checked_schema) (e:P.entry)
  : Lemma (SP.epsilon_definition s (shape_entry e) == SP.epsilon_definition s e) =
  ()

let lemma_certificate_view (e:P.entry)
  : Lemma (SP.nnf_certificate (shape_entry e) == SP.nnf_certificate e) =
  ()

let rec lemma_collect_view (s:S.checked_schema) (defs:list SK.definition) (es:list P.entry)
  : Lemma (ensures SP.collect_epsilon s defs (L.map shape_entry es) == SP.collect_epsilon s defs es)
          (decreases es) =
  match es with
  | [] -> ()
  | e :: rest ->
    lemma_epsilon_definition_view s e;
    (match SP.epsilon_definition s e with
     | None -> lemma_collect_view s defs rest
     | Some d ->
       (match SK.add_definition defs d with
        | None -> ()
        | Some more -> lemma_collect_view s more rest))

let rec lemma_merged_view (s:S.checked_schema) (defs:list SK.definition) (es:list P.entry)
  : Lemma (ensures SP.collect_merged s defs (L.map shape_entry es) == SP.collect_merged s defs es)
          (decreases es) =
  match es with
  | [] -> ()
  | e :: rest ->
    lemma_epsilon_definition_view s e;
    lemma_certificate_view e;
    let here =
      match SP.epsilon_definition s e with
      | None -> Some defs
      | Some d -> SK.add_definition defs d in
    (match here with
     | None -> ()
     | Some defs' ->
       (match SP.nnf_certificate e with
        | None -> lemma_merged_view s defs' rest
        | Some c ->
          (match SP.collect_inner s defs' c.U.binder_entries with
           | None -> ()
           | Some more -> lemma_merged_view s more rest)))

let rec lemma_equations_view (s:S.checked_schema) (ds:list (E.definition s)) (es:list P.entry)
  : Lemma (ensures SP.epsilon_equations s ds (L.map shape_entry es) == SP.epsilon_equations s ds es)
          (decreases es) =
  match es with
  | [] -> ()
  | e :: rest ->
    lemma_epsilon_definition_view s e; lemma_certificate_view e; lemma_equations_view s ds rest

let rec lemma_epsilon_entries_view (s:S.checked_schema) (ds:list (E.definition s)) (es:list P.entry)
  : Lemma (ensures SP.epsilon_entries s ds (L.map shape_entry es) ==
                   L.map shape_entry (SP.epsilon_entries s ds es))
          (decreases es) =
  match es with
  | [] -> ()
  | e :: rest -> lemma_epsilon_definition_view s e; lemma_epsilon_entries_view s ds rest

(* The dependent collection reads the same consumed certificates. *)
let rec lemma_dependents_view (s:S.checked_schema) (defs:list SK.definition) (es:list P.entry)
  : Lemma (ensures SP.collect_dependents s defs (L.map shape_entry es) == SP.collect_dependents s defs es)
          (decreases es) =
  match es with
  | [] -> ()
  | e :: rest ->
    lemma_certificate_view e;
    (match SP.nnf_certificate e with
     | None -> lemma_dependents_view s defs rest
     | Some c ->
       (match SP.collect_dependent s defs c.U.binder_entries with
        | None -> ()
        | Some more -> lemma_dependents_view s more rest))

(* The certified epsilon context reads the document only through its
   assertions, which the read view keeps. *)
let lemma_certified_context_view (s:S.checked_schema) (doc:P.document)
                                 (collected:option (list SK.definition))
  : Lemma (SP.certified_context s (read_view doc) collected == SP.certified_context s doc collected) =
  ()

let lemma_document_read_view_epsilon (schema:S.schema) (doc:P.document)
  : Lemma (SP.check_document_epsilon schema doc == SP.check_document_epsilon schema (read_view doc) /\
           dependent_closures schema doc == dependent_closures schema (read_view doc)) =
  if S.valid schema then (
    lemma_collect_view schema [] doc.P.entries;
    lemma_merged_view schema [] doc.P.entries;
    lemma_dependents_view schema [] doc.P.entries;
    let ds = SP.epsilon_context schema doc in
    lemma_certified_context_view schema doc (SP.collect_merged schema [] doc.P.entries);
    lemma_certified_context_view schema doc (SP.collect_epsilon schema [] doc.P.entries);
    assert (SP.epsilon_context schema (read_view doc) == ds);
    let dds = SP.dependent_context schema doc ds in
    assert (SP.dependent_context schema (read_view doc) ds == dds);
    lemma_equations_view schema ds doc.P.entries;
    lemma_epsilon_entries_view schema ds doc.P.entries;
    assert (SP.elaborate_epsilon schema ds (read_view doc) == read_view (SP.elaborate_epsilon schema ds doc));
    assert (SP.elaborate_full schema (read_view doc) == read_view (SP.elaborate_full schema doc));
    lemma_document_read_view schema (SP.elaborate_full schema doc))

let lemma_root_read_view_epsilon (schema:S.schema) (doc:P.document)
  : Lemma (check_root_document_epsilon schema doc == check_root_document_epsilon schema (read_view doc)) =
  lemma_document_read_view_epsilon schema doc;
  lemma_entries_covered_view (S.signature schema) doc.P.entries
