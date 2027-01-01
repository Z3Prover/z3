module Z3.Semantics.Model

(* Constructible typed-root semantics used by the production proof checker.

   A constructible typed carrier family and one standard ghost interpretation
   over the production sort-indexed value framework (Z3.Datatype.Value trees,
   arguments and environments) and the production AST (Z3.Ast.Syntax sort/expr).

   Carriers (structural recursion on the sort, independent of the schema):
     Bool  -> bool
     Int   -> int
     Real  -> FStar.Real.real (every real)
     (Array d1 .. dn r) -> func_space (d1 * .. * dn) r: restricted ghost
                           functions over the index carriers (all functions,
                           no finite-store or constant-array restriction)
     Char  -> integer code points from 0 through 196607 (native Unicode encoding;
              the bridges keep non-Unicode character sorts opaque)
     BV w  -> the width-indexed bit-vector carrier
     FF p  -> residues modulo p (field laws require a separate checked contract)
     Seq s -> lists over the carrier of s, including array-valued elements
     other sorts -> u.sort_carrier s, an arbitrary nonempty Type0 chosen by
                    the model; structured identity does not supply theory laws
   Datatype sorts never use their carrier: their values are the existing
   checked constructor trees (V.has_sort rejects a Scalar at a datatype sort).
   Arrays whose sort mentions a datatype (V.contains_datatype) are OUTSIDE the
   supported domain: their carrier is a nonempty PLACEHOLDER. On it, select,
   store, lambda and every other array/theory symbol are free model choices
   with no array law, but `=`, `ite` and forall/exists are still interpreted
   (equality, choice and quantification over the placeholder carrier). That
   is sound (L1), but has no SMT meaning, so `supported_expression` rejects
   every term that mentions such a sort. Zero-index arrays (ArraySort [] r,
   at any depth) have a carrier and satisfy the array laws below, but are
   not SMT-LIB sorts and are likewise rejected by the support checks.

   Interpreted operators (canonical metadata only, see `classify`): true, false,
   not, =>, n-ary and/or/xor, = and distinct (pairwise, every arity) at every sort, ite at every
   sort, Int and Real
   numerals (op_num_rational), + * - over Int or Real (n-ary, including the
   native binary Int op_plus/op_mul records; nullary + and * are the empty
   sum 0 and empty product 1: at Int exactly as Z3.Arith.Integer.Semantics.classify
   computes them, at Real by R2 through i itself, because the Sorted layers
   classify no Real operator), Real / with a nonzero
   divisor, Int div and mod (the canonical SMT-LIB declarations, with a
   nonzero divisor: Euclidean division, the quotient x / y and the
   remainder x % y of F*, x = y * (x / y) + x % y and 0 <= x % y < |y|),
   divisor-signed Int rem at a nonzero divisor (sharing mod's arbitrary
   choice at zero, not assigning a numeric zero),
   Int abs, canonical sequence/string length, to_real, floor-valued to_int, is_int, <= < >= > over Int or Real, select and store at every
   datatype-free array sort (any arity, nested), lambda at every
   datatype-free array sort, forall/exists over every sort. Everything else
   is a free choice in `symbols` (uninterpreted symbols, Int div
   and mod by ZERO, const-array, array-ext, BV/FF/FP
   operators and Seq operators other than canonical length,
   real division by zero, ill-matched datatype selectors, and
   select/store/lambda at array sorts mentioning a datatype). Int div/mod
   were free at every divisor until the run e78cd96c model-contract change:
   the root class now fixes them at a nonzero divisor (and only there), so
   every model that interprets a canonical div or mod differently at a
   nonzero divisor, e.g. mod as the constant -1, left the class.
   Canonical unary Int abs likewise now has its standard absolute-value
   meaning; it was previously free. Its exact declaration is A.int_abs_decl;
   lookalikes with another name, tag, domain, range or parameters stay free.
   Canonical str.len/seq.len now denotes list length, not a free Int-valued
   function. Constructor trees at schema-registered Seq sorts receive zero;
   those nonstandard datatype/Seq overlaps are outside the supported SMT domain.

   Contract (corrected): `root_model` = R1 quantifiers, R2 operators (single
   definitional source `interpreted`), R3 lambdas, R4 constructors, R5
   recognizers (constructor identity, via S.find_recognizer), R6 matched
   accessors (exact field, via S.find_accessor; unmatched selectors stay free),
   R7 rem/mod zero coherence.
   Kernels use the NAMED laws (the law_ and lemma_eval_ lemmas), proved for
   EVERY model of root_model, never the definition of `interpreted` or `standard`.

   L1 `lemma_standard_root`: `standard u sch uf` satisfies root_model for EVERY
   u and uf over every checked schema (constructibility). The STANDARD (SMT)
   meaning is claimed only for `supported` schemas and expressions passing
   `supported_expression`; both are pure executable checks.
   Built-in sort symbols are imported structurally;
   BaseSort identities never acquire interpreted meaning from their names. *)

open Z3.Ast.Syntax
open Z3.Ast.Tags
open FStar.List.Tot
open FStar.Real
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module A = Z3.Arith.Linear.Syntax
module IP = Z3.Arith.Integer.Power
module IX = Z3.Arith.Integer.Indexed
module RP = Z3.Arith.Real.Power.Model
module R = Z3.Proof.Clause
module B = Z3.Bool.TruthTable
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module FE = FStar.FunctionalExtensionality
module ID = FStar.IndefiniteDescription
module IDV = Z3.Ast.Tags

(* ---------------------------------------------------------------------- *)
(* Carriers                                                                 *)
(* ---------------------------------------------------------------------- *)

(* The only model-owned carriers: arbitrary nonempty families. *)
let lemma_carriers (u:uninterpreted)
  : Lemma (carrier u bool_sort == bool /\ carrier u int_s == int /\ carrier u real_s == real /\
           carrier u (ArraySort [int_s] real_s) == FE.restricted_g_t (int & unit) (fun _ -> real)) =
  assert_norm (carrier u bool_sort == bool);
  assert_norm (carrier u int_s == int);
  assert_norm (carrier u real_s == real);
  assert_norm (carrier u (ArraySort [int_s] real_s) == FE.restricted_g_t (int & unit) (fun _ -> real))

let lemma_array_carrier (u:uninterpreted) (ds:list sort) (r:sort)
  : Lemma (carrier u (ArraySort ds r) == func_space (indices u ds) (carrier u r))
          [SMTPat (carrier u (ArraySort ds r))] =
  assert_norm (carrier u (ArraySort ds r) == func_space (indices u ds) (carrier u r))

let lemma_indices_cons (u:uninterpreted) (d:sort) (rest:list sort)
  : Lemma (indices u (d :: rest) == (carrier u d & indices u rest))
          [SMTPat (indices u (d :: rest))] =
  assert_norm (indices u (d :: rest) == (carrier u d & indices u rest))

(* Every carrier is inhabited (a Tot witness, no choice). *)
let rec lemma_registered (sigma:V.signature) (f:func_decl)
  : Lemma (requires L.mem f sigma) (ensures V.datatype_sort sigma f.range) (decreases sigma) =
  match sigma with [] -> () | g :: rest -> if f <> g then lemma_registered rest f

let lemma_scalar_make (#u:uninterpreted) (#sigma:V.signature) (t:sort{not (V.datatype_sort sigma t)})
                      (x:carrier u t)
  : Lemma (scalar #u #sigma t (make t x) == x) [SMTPat (scalar #u #sigma t (make t x))] = ()

let lemma_make_scalar (#u:uninterpreted) (#sigma:V.signature) (t:sort{not (V.datatype_sort sigma t)})
                      (v:V.value (carrier u) sigma t)
  : Lemma (make t (scalar t v) == v) [SMTPat (scalar #u #sigma t v)] =
  match v with
  | V.Scalar _ _ -> ()
  | V.Constructor f _ -> lemma_registered sigma f

let rec lemma_to_from (#u:uninterpreted) (#sigma:V.signature)
                      (ds:list sort{not (V.contains_datatype_args sigma ds)})
                      (ix:indices u ds)
  : Lemma (ensures to_indices #u #sigma ds (from_indices #u #sigma ds ix) == ix) (decreases ds) =
  match ds with
  | [] -> ()
  | d :: rest ->
    let p = coerce_eq #(indices u ds) #(carrier u d & indices u rest) () ix in
    lemma_to_from #u #sigma rest (snd p)

let rec lemma_from_to (#u:uninterpreted) (#sigma:V.signature)
                      (ds:list sort{not (V.contains_datatype_args sigma ds)})
                      (xs:V.arguments (carrier u) sigma ds)
  : Lemma (ensures from_indices #u #sigma ds (to_indices #u #sigma ds xs) == xs) (decreases ds) =
  match ds, xs with
  | [], [] -> ()
  | d :: rest, x :: tail ->
    lemma_from_to #u #sigma rest tail;
    lemma_make_scalar #u #sigma d x;
    assert (to_indices #u #sigma ds xs == (scalar #u #sigma d x, to_indices #u #sigma rest tail))
  | _, _ -> ()

let lemma_holds (#u:uninterpreted) (sch:S.checked_schema) (v:tvalue u sch bool_sort)
  : Lemma (holds v <==> truth sch v == true) =
  match v with
  | V.Scalar _ _ -> ()
  | V.Constructor f _ -> lemma_registered (S.signature sch) f

let lemma_truth_boolean (#u:uninterpreted) (sch:S.checked_schema) (b:bool)
  : Lemma (truth #u sch (boolean sch b) == b) [SMTPat (truth #u sch (boolean sch b))] = ()

let rec lemma_no_recognizer (f:func_decl) (cs:list S.constructor_case)
  : Lemma (requires not (datatype_kind f)) (ensures None? (S.find_recognizer f cs)) (decreases cs) =
  match cs with [] -> () | _ :: rest -> lemma_no_recognizer f rest

let rec lemma_no_accessor (f:func_decl) (cs:list S.constructor_case)
  : Lemma (requires not (datatype_kind f)) (ensures None? (S.find_accessor f cs)) (decreases cs) =
  match cs with [] -> () | _ :: rest -> lemma_no_accessor f rest

let lemma_not_constructor (sch:S.checked_schema) (f:func_decl)
  : Lemma (requires not (datatype_kind f)) (ensures not (L.mem f (S.signature sch))) =
  if L.mem f (S.signature sch) then begin
    S.lemma_case_of sch.cases f;
    let c = Some?.v (S.case_of sch.cases f) in
    S.lemma_case_member (S.signature sch) sch.sorts sch.cases c
  end

let lemma_standard_application (u:uninterpreted) (sch:S.checked_schema) (uf:symbols u sch)
                               (f:func_decl) (xs:targuments u sch f.domain)
  : Lemma (requires not (datatype_kind f))
          (ensures (standard u sch uf).application f xs == theory_application u sch uf f xs) =
  lemma_not_constructor sch f;
  lemma_no_recognizer f sch.cases;
  lemma_no_accessor f sch.cases

let lemma_forall_case (u:uninterpreted) (sch:S.checked_schema) (uf:symbols u sch)
                      (bound:list sort) (body:body_of u sch bound bool_sort)
  : Lemma (forall_case u sch (standard u sch uf) bound body) =
  let aux (vs:targuments u sch (L.rev bound)) : Lemma (holds (body vs) <==> truth sch (body vs) == true) =
    lemma_holds sch (body vs) in
  FStar.Classical.forall_intro aux

let lemma_exists_case (u:uninterpreted) (sch:S.checked_schema) (uf:symbols u sch)
                      (bound:list sort) (body:body_of u sch bound bool_sort)
  : Lemma (exists_case u sch (standard u sch uf) bound body) =
  let aux (vs:targuments u sch (L.rev bound)) : Lemma (holds (body vs) <==> truth sch (body vs) == true) =
    lemma_holds sch (body vs) in
  FStar.Classical.forall_intro aux

let lemma_quantifier_laws (u:uninterpreted) (sch:S.checked_schema) (uf:symbols u sch)
  : Lemma (quantifier_laws u sch (standard u sch uf)) =
  FStar.Classical.forall_intro_2 (lemma_forall_case u sch uf);
  FStar.Classical.forall_intro_2 (lemma_exists_case u sch uf)

let lemma_int_rem_alias (sch:S.checked_schema) (f:func_decl)
  : Lemma (requires classify (S.signature sch) f == IntRem)
          (ensures canonical_int_rem f /\ classify (S.signature sch) (modulo_alias f) == IntMod /\
                   not (datatype_kind f) /\ not (datatype_kind (modulo_alias f))) =
  assert (canonical_int_rem f);
  assert (not (Z3.Ast.Operators.canonical_length (modulo_alias f)));
  assert (canonical_int_division (modulo_alias f) true);
  assert (not (V.datatype_sort (S.signature sch) int_s));
  assert (numeric (S.signature sch) (modulo_alias f) == IntMod)

let lemma_remainder_zero_law (u:uninterpreted) (sch:S.checked_schema) (uf:symbols u sch)
  : Lemma (remainder_zero_law u sch (standard u sch uf)) =
  let aux (f:func_decl) (xs:targuments u sch f.domain)
    : Lemma (remainder_zero_case u sch (standard u sch uf) f xs) =
    match classify (S.signature sch) f with
    | IntRem ->
      lemma_int_rem_alias sch f;
      lemma_standard_application u sch uf f xs;
      lemma_standard_application u sch uf (modulo_alias f) xs;
      (match xs with
       | [x; y] ->
         if scalar #u #(S.signature sch) int_s y = 0 then (
           assert (interpreted u sch f xs == None);
           assert (interpreted u sch (modulo_alias f) xs == None))
       | _ -> ())
    | _ -> () in
  FStar.Classical.forall_intro_2 aux

let lemma_operator_law (u:uninterpreted) (sch:S.checked_schema) (uf:symbols u sch)
  : Lemma (operator_law u sch (standard u sch uf)) =
  let aux (f:func_decl) (xs:targuments u sch f.domain)
    : Lemma ((not (datatype_kind f) /\ Some? (interpreted u sch f xs)) ==>
             (standard u sch uf).application f xs == Some?.v (interpreted u sch f xs)) =
    if not (datatype_kind f) then lemma_standard_application u sch uf f xs in
  FStar.Classical.forall_intro_2 aux

let lemma_lambda_law (u:uninterpreted) (sch:S.checked_schema) (uf:symbols u sch)
  : Lemma (lambda_law u sch (standard u sch uf)) = ()

let lemma_constructor_law (u:uninterpreted) (sch:S.checked_schema) (uf:symbols u sch)
  : Lemma (constructor_law u sch (standard u sch uf)) = ()

(* Metadata facts: the three datatype kinds are told apart by their interp
   tag, so a recognizer or an accessor is never a registered constructor,
   and an accessor is never a recognizer. *)
let lemma_constructor_interp (sch:S.checked_schema) (f:func_decl)
  : Lemma (requires L.mem f (S.signature sch)) (ensures f.interp == Some Z3.Datatype.Syntax.op_constructor) =
  S.lemma_case_of sch.cases f;
  let c = Some?.v (S.case_of sch.cases f) in
  S.lemma_case_member (S.signature sch) sch.sorts sch.cases c

let rec lemma_recognizer_interp (f:func_decl) (cs:list S.constructor_case)
  : Lemma (requires Some? (S.find_recognizer f cs))
          (ensures f.interp == Some Z3.Datatype.Syntax.op_recognizer) (decreases cs) =
  match cs with
  | [] -> ()
  | c :: rest -> if Some? (S.find_recognizer f rest) then lemma_recognizer_interp f rest

let rec lemma_accessor_interp (f:func_decl) (cs:list S.constructor_case)
  : Lemma (requires Some? (S.find_accessor f cs))
          (ensures f.interp == Some Z3.Datatype.Syntax.op_accessor) (decreases cs) =
  match cs with
  | [] -> ()
  | c :: rest -> if Some? (S.find_accessor f rest) then lemma_accessor_interp f rest

let lemma_recognizer_at (u:uninterpreted) (sch:S.checked_schema) (uf:symbols u sch) (f:func_decl)
  : Lemma (recognizer_at u sch (standard u sch uf) f) =
  match S.find_recognizer f sch.cases with
  | None -> ()
  | Some c ->
    lemma_recognizer_interp f sch.cases;
    if L.mem f (S.signature sch) then lemma_constructor_interp sch f

let lemma_recognizer_law (u:uninterpreted) (sch:S.checked_schema) (uf:symbols u sch)
  : Lemma (recognizer_law u sch (standard u sch uf)) =
  FStar.Classical.forall_intro (lemma_recognizer_at u sch uf)

let lemma_accessor_at (u:uninterpreted) (sch:S.checked_schema) (uf:symbols u sch) (f:func_decl)
  : Lemma (accessor_at u sch (standard u sch uf) f) =
  match S.find_accessor f sch.cases with
  | None -> ()
  | Some r ->
    lemma_accessor_interp f sch.cases;
    if L.mem f (S.signature sch) then lemma_constructor_interp sch f;
    if Some? (S.find_recognizer f sch.cases) then lemma_recognizer_interp f sch.cases;
    let c = r.matched_case in
    let aux (ys:targuments u sch c.constructor.domain)
      : Lemma (accessor_case u sch (standard u sch uf) f r ys) =
      S.lemma_signature_member sch.cases c;
      V.lemma_fields_index (S.signature sch) c.constructor.domain ys r.field in
    FStar.Classical.forall_intro aux

let lemma_accessor_law (u:uninterpreted) (sch:S.checked_schema) (uf:symbols u sch)
  : Lemma (accessor_law u sch (standard u sch uf)) =
  FStar.Classical.forall_intro (lemma_accessor_at u sch uf)

(* L1. No hypothesis on u or uf: one joint positive model of the CORRECTED
   contract R1-R7 for every free choice. Constructibility holds for every
   checked schema (`supported` is not needed for it); the STANDARD meaning
   of the root class is claimed only on supported schemas and supported
   expressions (see the support section and the law preconditions). *)
let lemma_standard_root (u:uninterpreted) (sch:S.checked_schema) (uf:symbols u sch)
  : Lemma (root_model u sch (standard u sch uf)) =
  lemma_quantifier_laws u sch uf;
  lemma_operator_law u sch uf;
  lemma_lambda_law u sch uf;
  lemma_constructor_law u sch uf;
  lemma_recognizer_law u sch uf;
  lemma_accessor_law u sch uf;
  lemma_remainder_zero_law u sch uf

(* Non-vacuity: the class of root models is inhabited for every checked
   schema and every choice of uninterpreted carriers. *)
let lemma_root_inhabited (u:uninterpreted) (sch:S.checked_schema)
  : Lemma (exists (i:interp u sch). root_model u sch i) =
  let uf : symbols u sch = {
    apply = (fun f _ -> S.value_inhabitant sch (default_value u) f.range);
    lambda = (fun bound t _ -> S.value_inhabitant sch (default_value u) (ArraySort bound t));
  } in
  lemma_standard_root u sch uf

(* ---------------------------------------------------------------------- *)
(* Free choices of the standard family (standard-specific, by design)      *)
(* ---------------------------------------------------------------------- *)

(* In the standard family an application that SMT-LIB leaves open (an
   operator outside the interpreted set, a real division by zero, an
   unmatched selector at the theory layer) is exactly the free choice.
   Rem at zero instead reads modulo's choice, as proved separately. *)
let lemma_eval_free_choice (u:uninterpreted) (sch:S.checked_schema) (uf:symbols u sch)
                           (scope:list sort) (rho:V.environment (carrier u) (S.signature sch) scope)
                           (f:func_decl) (args:list expr)
  : Lemma (requires D.scoped scope (App f args) /\ not (datatype_kind f) /\
                    classify (S.signature sch) f <> IntRem /\
                    None? (interpreted u sch f
                      (V.evaluate_args (S.signature sch) (standard u sch uf) scope rho args f.domain)))
          (ensures V.evaluate (S.signature sch) (standard u sch uf) scope rho (App f args) ==
                   uf.apply f (V.evaluate_args (S.signature sch) (standard u sch uf) scope rho args f.domain)) =
  lemma_not_constructor sch f;
  lemma_standard_application u sch uf f
    (V.evaluate_args (S.signature sch) (standard u sch uf) scope rho args f.domain)

(* ---------------------------------------------------------------------- *)
(* Function-space facts behind the array laws (no hypothesis)               *)
(* ---------------------------------------------------------------------- *)

let lemma_read_write_same (#a #b:Type0) (fn:func_space a b) (i:a) (v:b)
  : Lemma (read (write fn i v) i == v) = ()

let lemma_read_write_other (#a #b:Type0) (fn:func_space a b) (i j:a) (v:b)
  : Lemma (requires ~(j == i)) (ensures read (write fn i v) j == read fn j) = ()

let lemma_function_extensionality (#a #b:Type0) (fn gn:func_space a b)
  : Lemma ((forall (x:a). read fn x == read gn x) <==> fn == gn) =
  FE.extensionality_g a (fun _ -> b) fn gn

(* Extensionality of array VALUES at every supported sort (any arity). *)
let lemma_array_extensionality (#u:uninterpreted) (#sigma:V.signature) (ds:list sort) (r:sort)
                               (x y:V.value (carrier u) sigma (ArraySort ds r))
  : Lemma (requires free sigma (ArraySort ds r))
          (ensures x == y <==>
                   (forall (ix:indices u ds).
                      read #(indices u ds) #(carrier u r) (scalar #u #sigma (ArraySort ds r) x) ix ==
                      read #(indices u ds) #(carrier u r) (scalar #u #sigma (ArraySort ds r) y) ix)) =
  lemma_function_extensionality #(indices u ds) #(carrier u r)
    (scalar #u #sigma (ArraySort ds r) x) (scalar #u #sigma (ArraySort ds r) y);
  lemma_make_scalar #u #sigma (ArraySort ds r) x;
  lemma_make_scalar #u #sigma (ArraySort ds r) y

(* The array-ext difference witness, by the library's ghost indefinite
   description (no new axiom). Not wired to the array-ext operator, which
   stays a FREE symbol in this correction. *)
let lemma_difference (#a #b:Type0) (fn gn:func_space a b) (fallback:a)
  : Lemma (fn == gn \/ ~(read fn (difference fn gn fallback) == read gn (difference fn gn fallback))) = ()

(* ====================================================================== *)
(* NAMED LAWS, proved for EVERY model i of root_model (not only standard).  *)
(* Each law is stated with the executable classifier fact that identifies  *)
(* the operator (or the canonical array declaration) as its precondition   *)
(* and the expected mathematical value (F* bool/int/FStar.Real operators,  *)
(* typed argument lists, constructor trees) as its conclusion. Kernels     *)
(* cite these laws; they never need to unfold `interpreted`/`standard`.    *)
(* Operators outside this list (op_num_int numerals,                       *)
(* Int div/mod by ZERO, to_int/is_int, const-array, array-ext, op_oeq,     *)
(* n-ary =, n-ary =>, BV/FF/Seq/FP/String/Regex, real x/0, unmatched       *)
(* selectors,                                                              *)
(* select/store/lambda at array sorts mentioning a datatype) are FREE: no  *)
(* law is claimed. Some laws (law_equality, law_ite, R1) also hold at such *)
(* placeholder sorts, but with no SMT meaning there: the support checks   *)
(* exclude those terms. The preconditions of each law are stated in it    *)
(* (domain shape, supported_schema, free array sort, nonzero divisor,      *)
(* distinct index tuples), not only the classifier fact.                   *)
(* ====================================================================== *)

(* Every classified (non-Other) operator carries a theory interp tag, so it
   is never a datatype operation and never a registered constructor. *)
let lemma_connective_theory (f:func_decl)
  : Lemma (requires ~(Other? (connective f))) (ensures not (datatype_kind f)) = ()

let lemma_numeric_theory (sigma:V.signature) (f:func_decl)
  : Lemma (requires ~(Other? (numeric sigma f))) (ensures not (datatype_kind f)) =
  match f.interp with
  | Some 200 | Some 201 | Some 202 -> assert (numeric sigma f == Other)
  | _ -> ()

let lemma_array_theory (sigma:V.signature) (f:func_decl)
  : Lemma (requires ~(Other? (array_op sigma f))) (ensures not (datatype_kind f)) = ()

let lemma_classified_theory (sch:S.checked_schema) (f:func_decl)
  : Lemma (requires ~(Other? (classify (S.signature sch) f)))
          (ensures not (datatype_kind f) /\ not (L.mem f (S.signature sch))) =
  let sigma = S.signature sch in
  (if not (Other? (connective f)) then lemma_connective_theory f
   else if not (Other? (numeric sigma f)) then lemma_numeric_theory sigma f
   else lemma_array_theory sigma f);
  lemma_not_constructor sch f

(* The single use of R2 (internal: the laws below are the interface). *)
let lemma_operator (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch)
                   (f:func_decl) (xs:targuments u sch f.domain)
  : Lemma (requires root_model u sch i /\ ~(Other? (classify (S.signature sch) f)) /\
                    Some? (interpreted u sch f xs))
          (ensures i.application f xs == Some?.v (interpreted u sch f xs)) =
  lemma_classified_theory sch f

(* Primitive values of a tree. Int is never a datatype of a checked schema
   (S.valid); Real is not a datatype of a supported schema. *)
let law_constant (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl) (b:bool)
                 (xs:targuments u sch f.domain)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Constant b)
          (ensures truth sch (i.application f xs) == b) =
  lemma_operator i f xs

let law_not (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
            (x:tvalue u sch bool_sort)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Negation)
          (ensures truth sch (i.application f [x]) == not (truth sch x)) =
  lemma_operator i f [x]

let law_implies (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
                (x y:tvalue u sch bool_sort)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Implication)
          (ensures truth sch (i.application f [x; y]) == (not (truth sch x) || truth sch y)) =
  lemma_operator i f [x; y]

let law_and (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
            (x y:tvalue u sch bool_sort)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Nary B.And /\
                    f.domain == [bool_sort; bool_sort])
          (ensures truth sch (i.application f [x; y]) == (truth sch x && truth sch y)) =
  lemma_operator i f [x; y]

let law_or (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
           (x y:tvalue u sch bool_sort)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Nary B.Or /\
                    f.domain == [bool_sort; bool_sort])
          (ensures truth sch (i.application f [x; y]) == (truth sch x || truth sch y)) =
  lemma_operator i f [x; y]

let law_xor (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
            (x y:tvalue u sch bool_sort)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Nary B.Xor /\
                    f.domain == [bool_sort; bool_sort])
          (ensures truth sch (i.application f [x; y]) == (truth sch x <> truth sch y)) =
  lemma_operator i f [x; y]

(* n-ary and/or/xor: the fold of the production Boolean semantics
   (B.combine/B.neutral), i.e. conjunction, disjunction, parity. *)
let law_nary (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl) (op:B.nary_op)
             (xs:targuments u sch f.domain)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Nary op)
          (ensures truth sch (i.application f xs) == combine op (truths sch f.domain xs)) =
  lemma_operator i f xs

let rec lemma_combine_and (bs:list bool)
  : Lemma (combine B.And bs == true <==> (forall (b:bool). L.mem b bs ==> b)) (decreases bs) =
  match bs with [] -> () | _ :: rest -> lemma_combine_and rest

let rec lemma_combine_or (bs:list bool)
  : Lemma (combine B.Or bs == true <==> L.mem true bs) (decreases bs) =
  match bs with [] -> () | _ :: rest -> lemma_combine_or rest

(* --- Equality and if-then-else at every sort --------------------------- *)

let law_equality (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl) (s:sort)
                 (x y:tvalue u sch s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Equality s)
          (ensures truth sch (i.application f [x; y]) == true <==> x == y) =
  lemma_operator i f [x; y]

#push-options "--fuel 3"
let lemma_pairwise_pair (#a:Type) (x y:a)
  : Lemma (pairwise_distinct [x; y] == not (decide (x == y))) = ()
#pop-options

let law_distinct (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl) (s:sort)
                 (x y:tvalue u sch s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Distinct s /\
                    f.domain == [s; s])
          (ensures truth sch (i.application f [x; y]) == true <==> not (x == y)) =
  lemma_operator i f [x; y];
  lemma_truth_boolean #u sch (pairwise_distinct #(V.tree (carrier u)) [x; y]);
  lemma_pairwise_pair #(V.tree (carrier u)) x y

let law_distinct_values (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
                        (s:sort) (xs:targuments u sch f.domain)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Distinct s)
          (ensures truth sch (i.application f xs) == pairwise_distinct #(V.tree (carrier u)) xs) =
  lemma_operator i f xs;
  lemma_truth_boolean #u sch (pairwise_distinct #(V.tree (carrier u)) xs)

let law_ite (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl) (s:sort)
            (c:tvalue u sch bool_sort) (x y:tvalue u sch s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Choice s)
          (ensures i.application f [c; x; y] == (if truth sch c then x else y)) =
  lemma_operator i f [c; x; y]

(* --- Numerals (op_num_rational [n; d], d > 0; Int numerals have d = 1) -- *)

let law_int_numeral (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
                    (n:int) (d:pos) (xs:targuments u sch f.domain)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Numeral int_s n d)
          (ensures d == 1 /\ int_of sch (i.application f xs) == n) =
  lemma_operator i f xs

let law_real_numeral (#u:uninterpreted) (#sch:supported_schema) (i:interp u sch) (f:func_decl)
                     (n:int) (d:pos) (xs:targuments u sch f.domain)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Numeral real_s n d)
          (ensures real_of sch (i.application f xs) == of_int n /. of_int d) =
  lemma_operator i f xs

(* --- Integer arithmetic ------------------------------------------------- *)

let law_int_add (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
                (x y:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Arith int_s A.Add /\
                    f.domain == [int_s; int_s])
          (ensures int_of sch (i.application f [x; y]) == int_of sch x + int_of sch y) =
  lemma_operator i f [x; y]

let law_int_mul (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
                (x y:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Arith int_s A.Mul /\
                    f.domain == [int_s; int_s])
          (ensures int_of sch (i.application f [x; y]) == int_of sch x * int_of sch y) =
  lemma_operator i f [x; y]

let law_int_sub (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
                (x y:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Arith int_s A.Sub /\
                    f.domain == [int_s; int_s])
          (ensures int_of sch (i.application f [x; y]) == int_of sch x - int_of sch y) =
  lemma_operator i f [x; y]

let law_int_negate (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
                   (x:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Arith int_s A.Sub /\
                    f.domain == [int_s])
          (ensures int_of sch (i.application f [x]) == - (int_of sch x)) =
  lemma_operator i f [x]

(* n-ary: sum, product, x1 - (x2 + ... + xn) *)
let law_int_nary (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
                 (o:A.operation) (xs:targuments u sch f.domain)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Arith int_s o)
          (ensures int_of sch (i.application f xs) ==
                   (match o with
                    | A.Add -> isum (ints sch f.domain xs)
                    | A.Mul -> iproduct (ints sch f.domain xs)
                    | _ -> isubtract (ints sch f.domain xs))) =
  lemma_operator i f xs

(* --- Real arithmetic, division, conversion ------------------------------ *)

let law_real_add (#u:uninterpreted) (#sch:supported_schema) (i:interp u sch) (f:func_decl)
                 (x y:tvalue u sch real_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Arith real_s A.Add /\
                    f.domain == [real_s; real_s])
          (ensures real_of sch (i.application f [x; y]) == real_of sch x +. real_of sch y) =
  lemma_operator i f [x; y]

let law_real_mul (#u:uninterpreted) (#sch:supported_schema) (i:interp u sch) (f:func_decl)
                 (x y:tvalue u sch real_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Arith real_s A.Mul /\
                    f.domain == [real_s; real_s])
          (ensures real_of sch (i.application f [x; y]) == real_of sch x *. real_of sch y) =
  lemma_operator i f [x; y]

let law_real_sub (#u:uninterpreted) (#sch:supported_schema) (i:interp u sch) (f:func_decl)
                 (x y:tvalue u sch real_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Arith real_s A.Sub /\
                    f.domain == [real_s; real_s])
          (ensures real_of sch (i.application f [x; y]) == real_of sch x -. real_of sch y) =
  lemma_operator i f [x; y]

let law_real_negate (#u:uninterpreted) (#sch:supported_schema) (i:interp u sch) (f:func_decl)
                    (x:tvalue u sch real_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Arith real_s A.Sub /\
                    f.domain == [real_s])
          (ensures real_of sch (i.application f [x]) == 0.0R -. real_of sch x) =
  lemma_operator i f [x]

let law_real_nary (#u:uninterpreted) (#sch:supported_schema) (i:interp u sch) (f:func_decl)
                  (o:A.operation) (xs:targuments u sch f.domain)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Arith real_s o)
          (ensures real_of sch (i.application f xs) ==
                   (match o with
                    | A.Add -> rsum (reals sch f.domain xs)
                    | A.Mul -> rproduct (reals sch f.domain xs)
                    | _ -> rsubtract (reals sch f.domain xs))) =
  lemma_operator i f xs

(* Division by a NONZERO divisor only. x/0 has no law: it stays a free,
   argument-dependent model choice. *)
let law_real_divide (#u:uninterpreted) (#sch:supported_schema) (i:interp u sch) (f:func_decl)
                    (x y:tvalue u sch real_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Divide /\
                    ~(real_of sch y == 0.0R))
          (ensures real_of sch (i.application f [x; y]) == real_of sch x /. real_of sch y) =
  lemma_operator i f [x; y]

(* Int div and mod by a NONZERO divisor only (SMT-LIB Euclidean division, F*'s
   own / and % on int). div and mod by zero have no law: they stay free,
   argument-dependent model choices. *)
let law_int_div (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
                (x y:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == IntDiv /\ int_of sch y <> 0)
          (ensures int_of sch (i.application f [x; y]) == int_of sch x / int_of sch y) =
  lemma_operator i f [x; y]

let law_int_mod (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
                (x y:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == IntMod /\ int_of sch y <> 0)
          (ensures int_of sch (i.application f [x; y]) == int_of sch x % int_of sch y) =
  lemma_operator i f [x; y]

let law_int_rem (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
                (x y:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == IntRem /\ int_of sch y <> 0)
          (ensures int_of sch (i.application f [x; y]) ==
                   (if int_of sch y < 0 then -(int_of sch x % int_of sch y)
                    else int_of sch x % int_of sch y)) =
  lemma_operator i f [x; y]

let law_int_rem_zero (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
                     (x y:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == IntRem /\ int_of sch y == 0)
          (ensures i.application f [x; y] == i.application (modulo_alias f) [x; y]) =
  assert (remainder_zero_case u sch i f [x; y])

let law_int_divisible (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch)
                      (f:func_decl) (k:pos) (x:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == IntDivisible k)
          (ensures truth sch (i.application f [x]) == (int_of sch x % k = 0)) =
  lemma_operator i f [x]

let law_int_abs (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch)
                (f:func_decl) (x:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == IntAbs)
          (ensures int_of sch (i.application f [x]) == abs (int_of sch x)) =
  lemma_operator i f [x]

let law_int_power (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch)
                  (f:func_decl) (x y:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == IntPower)
          (ensures int_of sch (i.application f [x; y]) == IP.exp (int_of sch x) (int_of sch y)) =
  lemma_operator i f [x; y]

let law_int_indexed (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch)
                    (f:func_decl) (width:nat) (op:IX.operation) (x y:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == IntIndexed width op)
          (ensures int_of sch (i.application f [x; y]) ==
                   IX.value width op (int_of sch x) (int_of sch y)) =
  lemma_operator i f [x; y]

let law_real_power (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch)
                   (f:func_decl) (x y:tvalue u sch real_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == RealPower)
          (ensures scalar #u #(S.signature sch) real_s (i.application f [x; y]) ==
                   RP.value (scalar #u #(S.signature sch) real_s x)
                            (scalar #u #(S.signature sch) real_s y)) =
  lemma_operator i f [x; y]

let law_sequence_length (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch)
    (element:sort) (f:func_decl) (x:tvalue u sch (SortApp SeqSymbol [element]))
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == SeqLength /\
                    f.domain == [SortApp SeqSymbol [element]])
          (ensures int_of sch (i.application f [x]) == sequence_length u x) =
  lemma_operator i f [x]

let law_to_real (#u:uninterpreted) (#sch:supported_schema) (i:interp u sch) (f:func_decl)
                (x:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == ToReal)
          (ensures real_of sch (i.application f [x]) == of_int (int_of sch x)) =
  lemma_operator i f [x]

(* --- Comparisons --------------------------------------------------------- *)

let law_int_le (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
               (x y:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Compare int_s A.Le)
          (ensures truth sch (i.application f [x; y]) == (int_of sch x <= int_of sch y)) =
  lemma_operator i f [x; y]

let law_int_lt (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
               (x y:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Compare int_s A.Lt)
          (ensures truth sch (i.application f [x; y]) == (int_of sch x < int_of sch y)) =
  lemma_operator i f [x; y]

let law_int_ge (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
               (x y:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Compare int_s A.Ge)
          (ensures truth sch (i.application f [x; y]) == (int_of sch x >= int_of sch y)) =
  lemma_operator i f [x; y]

let law_int_gt (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (f:func_decl)
               (x y:tvalue u sch int_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Compare int_s A.Gt)
          (ensures truth sch (i.application f [x; y]) == (int_of sch x > int_of sch y)) =
  lemma_operator i f [x; y]

let law_real_le (#u:uninterpreted) (#sch:supported_schema) (i:interp u sch) (f:func_decl)
                (x y:tvalue u sch real_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Compare real_s A.Le)
          (ensures truth sch (i.application f [x; y]) == true <==> real_of sch x <=. real_of sch y) =
  lemma_operator i f [x; y]

let law_real_lt (#u:uninterpreted) (#sch:supported_schema) (i:interp u sch) (f:func_decl)
                (x y:tvalue u sch real_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Compare real_s A.Lt)
          (ensures truth sch (i.application f [x; y]) == true <==> real_of sch x <. real_of sch y) =
  lemma_operator i f [x; y]

let law_real_ge (#u:uninterpreted) (#sch:supported_schema) (i:interp u sch) (f:func_decl)
                (x y:tvalue u sch real_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Compare real_s A.Ge)
          (ensures truth sch (i.application f [x; y]) == true <==> real_of sch x >=. real_of sch y) =
  lemma_operator i f [x; y]

let law_real_gt (#u:uninterpreted) (#sch:supported_schema) (i:interp u sch) (f:func_decl)
                (x y:tvalue u sch real_s)
  : Lemma (requires root_model u sch i /\ classify (S.signature sch) f == Compare real_s A.Gt)
          (ensures truth sch (i.application f [x; y]) == true <==> real_of sch x >. real_of sch y) =
  lemma_operator i f [x; y]

(* --- Arrays of any arity at supported (datatype-free) sorts ------------- *)
(* The laws are stated for every index list ds, including ds = [] (carrier:
   functions from unit): a root model also exists for that non-SMT sort, but
   it is NOT an SMT-LIB sort and supported_sort (smt_shaped) rejects it at
   any depth, so no coverage claim is made for it. *)

let lemma_classify_select (sigma:V.signature) (ds:list sort) (r:sort)
  : Lemma (requires free sigma (ArraySort ds r))
          (ensures classify sigma (select_decl ds r) == Select ds r) = ()

let lemma_classify_store (sigma:V.signature) (ds:list sort) (r:sort)
  : Lemma (requires free sigma (ArraySort ds r))
          (ensures classify sigma (store_decl ds r) == Store ds r) = ()

(* The argument list of store(a, i1..in, v). *)
let rec lemma_split_store (#u:uninterpreted) (#sigma:V.signature)
                          (ds:list sort{not (V.contains_datatype_args sigma ds)})
                          (r:sort{not (V.datatype_sort sigma r)})
                          (ix:V.arguments (carrier u) sigma ds) (v:V.value (carrier u) sigma r)
  : Lemma (ensures split_store #u #sigma ds r (append_arguments sigma ds [r] ix [v]) ==
                   (to_indices #u #sigma ds ix, scalar #u #sigma r v)) (decreases ds) =
  match ds, ix with
  | [], [] -> ()
  | d :: rest, x :: tail -> lemma_split_store #u #sigma rest r tail v
  | _, _ -> ()

let lemma_store_value (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (ds:list sort) (r:sort)
                      (a:tvalue u sch (ArraySort ds r)) (ix:targuments u sch ds) (v:tvalue u sch r)
  : Lemma (requires root_model u sch i /\ free (S.signature sch) (ArraySort ds r))
          (ensures i.application (store_decl ds r) (store_arguments ds r a ix v) ==
                   make #u #(S.signature sch) (ArraySort ds r)
                     (write #(indices u ds) #(carrier u r) (scalar #u #(S.signature sch) (ArraySort ds r) a)
                       (to_indices #u #(S.signature sch) ds ix) (scalar #u #(S.signature sch) r v))) =
  lemma_classify_store (S.signature sch) ds r;
  lemma_operator i (store_decl ds r) (store_arguments ds r a ix v);
  lemma_split_store #u #(S.signature sch) ds r ix v

let lemma_select_value (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (ds:list sort) (r:sort)
                       (a:tvalue u sch (ArraySort ds r)) (ix:targuments u sch ds)
  : Lemma (requires root_model u sch i /\ free (S.signature sch) (ArraySort ds r))
          (ensures i.application (select_decl ds r) (a :: ix) ==
                   make #u #(S.signature sch) r
                     (read #(indices u ds) #(carrier u r) (scalar #u #(S.signature sch) (ArraySort ds r) a)
                       (to_indices #u #(S.signature sch) ds ix))) =
  lemma_classify_select (S.signature sch) ds r;
  lemma_operator i (select_decl ds r) (a :: ix)

(* select(store(a, i, v), i) = v, every arity *)
let law_select_store_same (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (ds:list sort) (r:sort)
                          (a:tvalue u sch (ArraySort ds r)) (ix:targuments u sch ds) (v:tvalue u sch r)
  : Lemma (requires root_model u sch i /\ free (S.signature sch) (ArraySort ds r))
          (ensures i.application (select_decl ds r)
                     (i.application (store_decl ds r) (store_arguments ds r a ix v) :: ix) == v) =
  let sigma = S.signature sch in
  lemma_store_value i ds r a ix v;
  lemma_select_value i ds r (i.application (store_decl ds r) (store_arguments ds r a ix v)) ix;
  lemma_make_scalar #u #sigma r v

(* i <> j (as typed index tuples)  ==>  select(store(a, i, v), j) = select(a, j), every arity *)
let law_select_store_other (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (ds:list sort) (r:sort)
                           (a:tvalue u sch (ArraySort ds r)) (ix jx:targuments u sch ds) (v:tvalue u sch r)
  : Lemma (requires root_model u sch i /\ free (S.signature sch) (ArraySort ds r) /\ ~(ix == jx))
          (ensures i.application (select_decl ds r)
                     (i.application (store_decl ds r) (store_arguments ds r a ix v) :: jx) ==
                   i.application (select_decl ds r) (a :: jx)) =
  let sigma = S.signature sch in
  lemma_store_value i ds r a ix v;
  lemma_select_value i ds r (i.application (store_decl ds r) (store_arguments ds r a ix v)) jx;
  lemma_select_value i ds r a jx;
  lemma_from_to #u #sigma ds ix;
  lemma_from_to #u #sigma ds jx

(* Extensionality: arrays that agree on every typed index tuple are equal. *)
let law_array_extensionality (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (ds:list sort) (r:sort)
                             (a b:tvalue u sch (ArraySort ds r))
  : Lemma (requires root_model u sch i /\ free (S.signature sch) (ArraySort ds r) /\
                    (forall (jx:targuments u sch ds).
                       i.application (select_decl ds r) (a :: jx) == i.application (select_decl ds r) (b :: jx)))
          (ensures a == b) =
  let sigma = S.signature sch in
  let pointwise (ix:indices u ds)
    : Lemma (read #(indices u ds) #(carrier u r) (scalar #u #sigma (ArraySort ds r) a) ix ==
             read #(indices u ds) #(carrier u r) (scalar #u #sigma (ArraySort ds r) b) ix) =
    let jx = from_indices #u #sigma ds ix in
    lemma_to_from #u #sigma ds ix;
    lemma_select_value i ds r a jx;
    lemma_select_value i ds r b jx in
  FStar.Classical.forall_intro pointwise;
  lemma_array_extensionality #u #sigma ds r a b

(* beta: select(lambda bound. body, i1..in) = body at the REVERSED typed
   arguments (the body sees the innermost binder, the last index, as Var 0). *)
let law_select_lambda (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch) (bound:list sort) (t:sort)
                      (body:body_of u sch bound t) (ix:targuments u sch bound)
  : Lemma (requires root_model u sch i /\ free (S.signature sch) (ArraySort bound t))
          (ensures i.application (select_decl bound t) (i.quantification Lambda_k bound t body :: ix) ==
                   body (reverse_arguments (S.signature sch) bound ix)) =
  let sigma = S.signature sch in
  lemma_select_value i bound t (i.quantification Lambda_k bound t body) ix;
  lemma_from_to #u #sigma bound ix;
  assert (i.quantification Lambda_k bound t body ==
          make #u #sigma (ArraySort bound t) (graph u sch bound t body));
  lemma_scalar_make #u #sigma (ArraySort bound t) (graph u sch bound t body);
  assert_norm (read #(indices u bound) #(carrier u t) (graph u sch bound t body)
                 (to_indices #u #sigma bound ix) ==
               scalar #u #sigma t
                 (body (reverse_arguments sigma bound (from_indices #u #sigma bound
                   (to_indices #u #sigma bound ix)))));
  assert (read #(indices u bound) #(carrier u t)
            (scalar #u #sigma (ArraySort bound t) (i.quantification Lambda_k bound t body))
            (to_indices #u #sigma bound ix) ==
          scalar #u #sigma t (body (reverse_arguments sigma bound ix)));
  lemma_make_scalar #u #sigma t (body (reverse_arguments sigma bound ix))

(* --- The free choices of the STANDARD family (by design not root laws) --- *)

(* x/0 is uf.apply at the division symbol, a function of both arguments. *)
let lemma_standard_divide_by_zero (u:uninterpreted) (sch:supported_schema) (uf:symbols u sch) (f:func_decl)
                                  (x y:tvalue u sch real_s)
  : Lemma (requires classify (S.signature sch) f == Divide /\ real_of sch y == 0.0R)
          (ensures (standard u sch uf).application f [x; y] == uf.apply f [x; y]) =
  lemma_classified_theory sch f;
  lemma_standard_application u sch uf f [x; y]

(* Int div and mod by zero are uf.apply at the division symbol too. *)
let lemma_standard_int_divide_by_zero (u:uninterpreted) (sch:S.checked_schema) (uf:symbols u sch) (f:func_decl)
                                      (x y:tvalue u sch int_s)
  : Lemma (requires (classify (S.signature sch) f == IntDiv \/ classify (S.signature sch) f == IntMod) /\
                    int_of sch y == 0)
          (ensures (standard u sch uf).application f [x; y] == uf.apply f [x; y]) =
  lemma_classified_theory sch f;
  lemma_standard_application u sch uf f [x; y]

let lemma_standard_int_rem_by_zero (u:uninterpreted) (sch:S.checked_schema) (uf:symbols u sch) (f:func_decl)
                                   (x y:tvalue u sch int_s)
  : Lemma (requires classify (S.signature sch) f == IntRem /\ int_of sch y == 0)
          (ensures (standard u sch uf).application f [x; y] == uf.apply (modulo_alias f) [x; y]) =
  lemma_int_rem_alias sch f;
  lemma_standard_application u sch uf f [x; y]

(* --- Datatypes: constructor identity and matched fields ----------------- *)

(* A recognizer applied to a constructor tree is true exactly for its own
   constructor (and false for every other constructor of the sort). *)
let law_recognizer (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch)
                   (f:func_decl{Some? (S.find_recognizer f sch.cases)})
                   (d:S.registered_case sch{d.constructor.range ==
                                            (Some?.v (S.find_recognizer f sch.cases)).constructor.range})
                   (ys:targuments u sch d.constructor.domain)
  : Lemma (requires root_model u sch i)
          (ensures truth sch (i.application f [S.constructor_value sch d ys]) ==
                   (d.constructor = (Some?.v (S.find_recognizer f sch.cases)).constructor)) =
  let c = Some?.v (S.find_recognizer f sch.cases) in
  assert (recognizer_at u sch i f);
  assert (recognizer_case u sch i f c (S.constructor_value sch d ys))

(* A matched selector applied to its constructor returns the exact field. *)
let law_accessor (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch)
                 (f:func_decl{Some? (S.find_accessor f sch.cases)})
                 (ys:targuments u sch (Some?.v (S.find_accessor f sch.cases)).matched_case.constructor.domain)
  : Lemma (requires root_model u sch i)
          (ensures i.application f [S.constructor_value sch (Some?.v (S.find_accessor f sch.cases)).matched_case ys] ==
                   field_of #u #sch (Some?.v (S.find_accessor f sch.cases)).matched_case.constructor.domain ys
                     (Some?.v (S.find_accessor f sch.cases)).field) =
  let r = Some?.v (S.find_accessor f sch.cases) in
  assert (accessor_at u sch i f);
  assert (accessor_case u sch i f r ys)

(* ---------------------------------------------------------------------- *)
(* Evaluation of production AST under ANY root model: the evaluator layer  *)
(* ---------------------------------------------------------------------- *)

(* Registered constructors are built by the evaluator (consistent with R4). *)
let lemma_eval_constructor (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch)
                           (scope:list sort) (rho:V.environment (carrier u) (S.signature sch) scope)
                           (f:func_decl) (args:list expr)
  : Lemma (requires D.scoped scope (App f args) /\ L.mem f (S.signature sch))
          (ensures V.evaluate (S.signature sch) i scope rho (App f args) ==
                   V.construct (S.signature sch) f (V.evaluate_args (S.signature sch) i scope rho args f.domain)) = ()

(* Every other application is the interpretation's application. *)
let lemma_eval_application (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch)
                           (scope:list sort) (rho:V.environment (carrier u) (S.signature sch) scope)
                           (f:func_decl) (args:list expr)
  : Lemma (requires D.scoped scope (App f args) /\ not (L.mem f (S.signature sch)))
          (ensures V.evaluate (S.signature sch) i scope rho (App f args) ==
                   i.application f (V.evaluate_args (S.signature sch) i scope rho args f.domain)) = ()

(* Classified theory operators, recognizers and accessors are never
   registered constructors. *)
let lemma_not_registered (sch:S.checked_schema) (f:func_decl)
  : Lemma (requires ~(Other? (classify (S.signature sch) f)) \/ Some? (S.find_recognizer f sch.cases) \/
                    Some? (S.find_accessor f sch.cases))
          (ensures not (L.mem f (S.signature sch))) =
  if L.mem f (S.signature sch) then begin
    lemma_constructor_interp sch f;
    if Some? (S.find_recognizer f sch.cases) then lemma_recognizer_interp f sch.cases;
    if Some? (S.find_accessor f sch.cases) then lemma_accessor_interp f sch.cases;
    if not (Other? (classify (S.signature sch) f)) then lemma_classified_theory sch f
  end

(* R1 at production quantifier nodes, for any root model. *)
let lemma_eval_forall (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch)
                      (scope:list sort) (rho:V.environment (carrier u) (S.signature sch) scope)
                      (bound:list sort) (body:expr)
  : Lemma (requires root_model u sch i /\ D.scoped scope (Quantifier Forall_k bound bool_sort body))
          (ensures truth sch (V.evaluate (S.signature sch) i scope rho
                               (Quantifier Forall_k bound bool_sort body)) == true <==>
                   (forall (vs:targuments u sch (L.rev bound)).
                      truth sch (V.evaluate (S.signature sch) i (L.rev bound @ scope)
                                   (V.extend (S.signature sch) scope (L.rev bound) vs rho) body) == true)) =
  let sigma = S.signature sch in
  let fbody = V.typed_body sigma bound bool_sort (V.evaluate_body sigma i scope rho bound body) in
  assert (forall_case u sch i bound fbody)

let lemma_eval_exists (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch)
                      (scope:list sort) (rho:V.environment (carrier u) (S.signature sch) scope)
                      (bound:list sort) (body:expr)
  : Lemma (requires root_model u sch i /\ D.scoped scope (Quantifier Exists_k bound bool_sort body))
          (ensures truth sch (V.evaluate (S.signature sch) i scope rho
                               (Quantifier Exists_k bound bool_sort body)) == true <==>
                   (exists (vs:targuments u sch (L.rev bound)).
                      truth sch (V.evaluate (S.signature sch) i (L.rev bound @ scope)
                                   (V.extend (S.signature sch) scope (L.rev bound) vs rho) body) == true)) =
  let sigma = S.signature sch in
  let fbody = V.typed_body sigma bound bool_sort (V.evaluate_body sigma i scope rho bound body) in
  assert (exists_case u sch i bound fbody)

(* select of a production lambda node, for any root model and any arity:
   the body is evaluated under the REVERSED typed index arguments. *)
let lemma_eval_select_lambda (#u:uninterpreted) (#sch:S.checked_schema) (i:interp u sch)
                             (scope:list sort) (rho:V.environment (carrier u) (S.signature sch) scope)
                             (bound:list sort) (t:sort) (body:expr) (ix:targuments u sch bound)
  : Lemma (requires root_model u sch i /\ free (S.signature sch) (ArraySort bound t) /\
                    D.scoped scope (Quantifier Lambda_k bound (ArraySort bound t) body) /\ get_sort body == t)
          (ensures i.application (select_decl bound t)
                     (V.evaluate (S.signature sch) i scope rho (Quantifier Lambda_k bound (ArraySort bound t) body) :: ix) ==
                   V.evaluate (S.signature sch) i (L.rev bound @ scope)
                     (V.extend (S.signature sch) scope (L.rev bound)
                       (reverse_arguments (S.signature sch) bound ix) rho) body) =
  let sigma = S.signature sch in
  let fbody = V.typed_body sigma bound t (V.evaluate_body sigma i scope rho bound body) in
  law_select_lambda i bound t fbody ix

(* ---------------------------------------------------------------------- *)
(* The support predicates imply the law preconditions                      *)
(* ---------------------------------------------------------------------- *)

let rec lemma_base_owned (sigma:V.signature) (ds:list sort) (r:sort)
  : Lemma (requires base_owned sigma) (ensures not (V.datatype_sort sigma (ArraySort ds r))) (decreases sigma) =
  match sigma with [] -> () | _ :: rest -> lemma_base_owned rest ds r

(* Bool, Int and Real are the theory sorts of a supported schema. *)
let lemma_supported_primitives (sch:supported_schema)
  : Lemma (not (V.datatype_sort (S.signature sch) bool_sort) /\ not (V.datatype_sort (S.signature sch) int_s) /\
           not (V.datatype_sort (S.signature sch) real_s)) = ()

(* A supported array sort is SMT-shaped (at least one index) and
   datatype-free: select/store are the theory operators and the lambda and
   extensionality laws apply. *)
let lemma_supported_array (sch:supported_schema) (ds:list sort) (r:sort)
  : Lemma (requires supported_sort (S.signature sch) (ArraySort ds r))
          (ensures Cons? ds /\ smt_shaped_all ds /\ smt_shaped r /\ free (S.signature sch) (ArraySort ds r) /\
                   classify (S.signature sch) (select_decl ds r) == Select ds r /\
                   classify (S.signature sch) (store_decl ds r) == Store ds r) =
  lemma_base_owned (S.signature sch) ds r

(* A supported lambda node has a datatype-free array sort. *)
let lemma_supported_lambda (sch:supported_schema) (scope:list sort) (bound:list sort) (s:sort) (body:expr)
  : Lemma (requires supported_expression (S.signature sch) (Quantifier Lambda_k bound s body) /\
                    D.scoped scope (Quantifier Lambda_k bound s body))
          (ensures s == ArraySort bound (get_sort body) /\ free (S.signature sch) (ArraySort bound (get_sort body))) =
  lemma_base_owned (S.signature sch) bound (get_sort body)

(* Every binder of a supported quantifier is a supported sort. *)
let lemma_supported_binders (sigma:V.signature) (k:quantifier_kind) (bound:list sort) (s:sort) (body:expr)
  : Lemma (requires supported_expression sigma (Quantifier k bound s body))
          (ensures supported_sorts sigma bound /\ supported_expression sigma body) = ()

(* Every declaration of a supported application has supported domain and range. *)
let lemma_supported_application (sigma:V.signature) (f:func_decl) (args:list expr)
  : Lemma (requires supported_expression sigma (App f args))
          (ensures supported_sort sigma f.range /\ supported_sorts sigma f.domain /\
                   supported_expressions sigma args) = ()

(* --- Document-level support induction ---------------------------------- *)

(* x occurs in e: the reflexive subterm relation of the production AST
   (every argument of an application, the body of every quantifier and
   lambda, at every depth). *)
let rec lemma_supported_occurs (sigma:V.signature) (x e:expr)
  : Lemma (requires supported_expression sigma e /\ occurs x e)
          (ensures supported_expression sigma x) (decreases e) =
  if x = e then ()
  else match e with
  | Var _ _ -> ()
  | App _ args -> lemma_supported_occurs_in sigma x args
  | Quantifier _ _ _ body -> lemma_supported_occurs sigma x body

and lemma_supported_occurs_in (sigma:V.signature) (x:expr) (es:list expr)
  : Lemma (requires supported_expressions sigma es /\ occurs_in x es)
          (ensures supported_expression sigma x) (decreases es) =
  match es with
  | [] -> ()
  | e :: rest -> if occurs x e then lemma_supported_occurs sigma x e else lemma_supported_occurs_in sigma x rest

(* List membership. *)
let rec lemma_supported_sorts_mem (sigma:V.signature) (ss:list sort) (s:sort)
  : Lemma (requires supported_sorts sigma ss /\ L.mem s ss) (ensures supported_sort sigma s) (decreases ss) =
  match ss with [] -> () | t :: rest -> if t = s then () else lemma_supported_sorts_mem sigma rest s

let rec lemma_supported_expressions_mem (sigma:V.signature) (es:list expr) (e:expr)
  : Lemma (requires supported_expressions sigma es /\ L.mem e es) (ensures supported_expression sigma e)
          (decreases es) =
  match es with [] -> () | d :: rest -> if d = e then () else lemma_supported_expressions_mem sigma rest e

(* What the laws need of a sort occurring in a supported term over a
   supported schema: support, SMT shape, and an array sort is datatype-free
   with at least one index (so select/store classify as the theory
   operators and the array/lambda laws apply, with an SMT meaning). *)
let lemma_sort_ready (sch:supported_schema) (s:sort)
  : Lemma (requires supported_sort (S.signature sch) s) (ensures sort_ready (S.signature sch) s) =
  match s with ArraySort ds r -> lemma_base_owned (S.signature sch) ds r | _ -> ()

let rec lemma_sorts_ready (sch:supported_schema) (ss:list sort)
  : Lemma (requires supported_sorts (S.signature sch) ss)
          (ensures forall (s:sort). L.mem s ss ==> sort_ready (S.signature sch) s) (decreases ss) =
  match ss with [] -> () | s :: rest -> lemma_sort_ready sch s; lemma_sorts_ready sch rest

let lemma_node_ready (sch:supported_schema) (x:expr)
  : Lemma (requires supported_expression (S.signature sch) x) (ensures node_ready (S.signature sch) x) =
  match x with
  | Var _ s -> lemma_sort_ready sch s
  | App f _ -> lemma_sort_ready sch f.range; lemma_sorts_ready sch f.domain
  | Quantifier _ bound s _ -> lemma_sort_ready sch s; lemma_sorts_ready sch bound

(* THE document-level lemma: every node occurring in any expression of a
   supported document is supported and law-ready. Coverage only: a future
   L2 must ALSO establish D.scoped (typing) for the same document. *)
let lemma_document_node (sch:S.schema) (es:list expr) (e x:expr)
  : Lemma (requires supported_document sch es /\ L.mem e es /\ occurs x e)
          (ensures supported sch /\ supported_expression (S.signature sch) x /\ node_ready (S.signature sch) x) =
  lemma_supported_expressions_mem (S.signature sch) es e;
  lemma_supported_occurs (S.signature sch) x e;
  lemma_node_ready sch x

(* Every constructor field of a supported schema is law-ready (the values
   quantified over at a datatype sort only contain law-ready scalars). *)
let rec lemma_fields_ready_in (sch:supported_schema) (cs:list S.constructor_case) (c:S.constructor_case)
  : Lemma (requires fields_supported (S.signature sch) cs /\ L.mem c cs)
          (ensures forall (s:sort). L.mem s c.S.constructor.domain ==> sort_ready (S.signature sch) s)
          (decreases cs) =
  match cs with
  | [] -> ()
  | d :: rest ->
    if d = c then lemma_sorts_ready sch c.S.constructor.domain else lemma_fields_ready_in sch rest c

let lemma_fields_ready (sch:supported_schema) (c:S.constructor_case)
  : Lemma (requires L.mem c sch.S.cases)
          (ensures forall (s:sort). L.mem s c.S.constructor.domain ==> sort_ready (S.signature sch) s) =
  lemma_fields_ready_in sch sch.S.cases c

(* Canonical declarations of the interpreted primitive operators. *)
let lemma_classify_booleans (sigma:V.signature) (s:sort)
  : Lemma (classify sigma true_decl == Constant true /\ classify sigma false_decl == Constant false /\
           classify sigma not_decl == Negation /\ classify sigma implies_decl == Implication /\
           classify sigma (bool2_decl "and" op_and) == Nary B.And /\
           classify sigma (bool2_decl "or" op_or) == Nary B.Or /\
           classify sigma (bool2_decl "xor" op_xor) == Nary B.Xor /\
           classify sigma (R.eq_decl s) == Equality s /\ classify sigma (ite_decl s) == Choice s) = ()

let lemma_classify_numerals (sch:supported_schema) (n:int) (d:pos)
  : Lemma (classify (S.signature sch) (int_numeral n) == Numeral int_s n 1 /\
           classify (S.signature sch) (real_numeral n d) == Numeral real_s n d) = ()

let lemma_classify_plus (sch:supported_schema) (s:numeric_sort)
  : Lemma (classify (S.signature sch) (plus_decl s) == Arith s A.Add) = ()
let lemma_classify_times (sch:supported_schema) (s:numeric_sort)
  : Lemma (classify (S.signature sch) (times_decl s) == Arith s A.Mul) =
  lemma_supported_primitives sch;
  assert_norm (A.operation_of (times_decl s) (S.dummy_fields [s; s]) == Some A.Mul);
  assert (numeric (S.signature sch) (times_decl s) == Arith s A.Mul)
let lemma_classify_minus (sch:supported_schema) (s:numeric_sort)
  : Lemma (classify (S.signature sch) (minus_decl s) == Arith s A.Sub) =
  lemma_supported_primitives sch;
  assert_norm (A.operation_of (minus_decl s) (S.dummy_fields [s; s]) == Some A.Sub);
  assert (numeric (S.signature sch) (minus_decl s) == Arith s A.Sub)
let lemma_classify_negate (sch:supported_schema) (s:numeric_sort)
  : Lemma (classify (S.signature sch) (negate_decl s) == Arith s A.Sub) = ()
let lemma_classify_le (sch:supported_schema) (s:numeric_sort)
  : Lemma (classify (S.signature sch) (le_decl s) == Compare s A.Le) =
  lemma_supported_primitives sch;
  assert_norm (A.comparison (App (le_decl s) [Var 0 s; Var 0 s]) == Some (A.Le, Var 0 s, Var 0 s));
  assert (numeric (S.signature sch) (le_decl s) == Compare s A.Le)
let lemma_classify_lt (sch:supported_schema) (s:numeric_sort)
  : Lemma (classify (S.signature sch) (lt_decl s) == Compare s A.Lt) =
  lemma_supported_primitives sch;
  assert_norm (A.comparison (App (lt_decl s) [Var 0 s; Var 0 s]) == Some (A.Lt, Var 0 s, Var 0 s));
  assert (numeric (S.signature sch) (lt_decl s) == Compare s A.Lt)
let lemma_classify_ge (sch:supported_schema) (s:numeric_sort)
  : Lemma (classify (S.signature sch) (ge_decl s) == Compare s A.Ge) =
  lemma_supported_primitives sch;
  assert_norm (A.comparison (App (ge_decl s) [Var 0 s; Var 0 s]) == Some (A.Ge, Var 0 s, Var 0 s));
  assert (numeric (S.signature sch) (ge_decl s) == Compare s A.Ge)
let lemma_classify_gt (sch:supported_schema) (s:numeric_sort)
  : Lemma (classify (S.signature sch) (gt_decl s) == Compare s A.Gt) =
  lemma_supported_primitives sch;
  assert_norm (A.comparison (App (gt_decl s) [Var 0 s; Var 0 s]) == Some (A.Gt, Var 0 s, Var 0 s));
  assert (numeric (S.signature sch) (gt_decl s) == Compare s A.Gt)
let lemma_classify_divide (sch:supported_schema)
  : Lemma (classify (S.signature sch) divide_decl == Divide) =
  lemma_supported_primitives sch;
  assert_norm (A.operation_of divide_decl (S.dummy_fields [real_s; real_s]) == Some A.Div);
  assert (numeric (S.signature sch) divide_decl == Divide)
let lemma_classify_to_real (sch:supported_schema)
  : Lemma (classify (S.signature sch) to_real_decl == ToReal) =
  lemma_supported_primitives sch;
  assert_norm (A.operation_of to_real_decl (S.dummy_fields [int_s]) == Some A.ToReal);
  assert (numeric (S.signature sch) to_real_decl == ToReal)

(* The canonical Int division declarations (kind tags op_idiv 33 / op_mod 34). *)
let lemma_classify_idiv (sch:S.checked_schema)
  : Lemma (classify (S.signature sch) idiv_decl == IntDiv) = ()
let lemma_classify_imod (sch:S.checked_schema)
  : Lemma (classify (S.signature sch) imod_decl == IntMod) = ()

let lemma_classify_irem (sch:S.checked_schema)
  : Lemma (classify (S.signature sch) irem_decl == IntRem) = ()

(* Native records. Z3.Native.Proof.operator_tag gives binary Int + and * the
   tags op_plus/op_mul (every other arity, and every Real +/*, gets
   op_arith_add/op_arith_mul, covered by plus_decl/times_decl above and the
   n-ary laws); the native exporter gives them the Z3 names "+"/"*" and no
   parameters (Z3.Native.Api.view_expression). Name, tag, sorts and parameters
   are all checked: any mismatch classifies Other (pinned in the tests). *)
let lemma_classify_native_plus (sch:S.checked_schema)
  : Lemma (classify (S.signature sch) native_plus_int == Arith int_s A.Add) = ()
let lemma_classify_native_times (sch:S.checked_schema)
  : Lemma (classify (S.signature sch) native_times_int == Arith int_s A.Mul) = ()

(* Nullary policy: canonical nullary + and * are the empty sum and the
   empty product (law_int_nary/law_real_nary then give 0 and 1); nullary -
   stays free. See `numeric`. *)
let lemma_classify_empty_sum (sch:supported_schema) (s:numeric_sort)
  : Lemma (classify (S.signature sch) (empty_sum_decl s) == Arith s A.Add) = ()
let lemma_classify_empty_product (sch:supported_schema) (s:numeric_sort)
  : Lemma (classify (S.signature sch) (empty_product_decl s) == Arith s A.Mul) = ()
let lemma_classify_nullary_minus (sch:supported_schema) (s:numeric_sort)
  : Lemma (classify (S.signature sch) (nullary_decl s "-" op_arith_sub) == Other) = ()
