module Z3.Quantifier.SkolemSoundness

open Z3.Ast.Syntax
open FStar.List.Tot
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module I = Z3.Arith.Integer.Semantics
module Q = Z3.Quantifier.Semantics
module SK = Z3.Quantifier.Skolem
module Scope = Z3.Ast.Scope
module SB = Z3.Ast.Substitution
module R = Z3.Proof.Clause
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module FE = FStar.FunctionalExtensionality
module ID = FStar.IndefiniteDescription

let constant_safe (s:S.checked_schema) (f:func_decl) : bool =
  f.domain = [] && f.interp = None && f.int_params = [] &&
  not (L.mem f (S.signature s)) && T.classify f = T.Other &&
  I.classify f = I.Other && S.find_recognizer f s.cases = None &&
  S.find_accessor f s.cases = None

let rec safe_witnesses (s:S.checked_schema) (ws:list SK.witness) : Tot bool (decreases ws) =
  match ws with [] -> true | (_, f) :: rest -> constant_safe s f && safe_witnesses s rest

let variables (d:SK.definition) : list nat = L.map fst d.witnesses
let terms (d:SK.definition) : list expr = L.map (fun (_, f) -> App f []) d.witnesses

let eligible (s:S.checked_schema) (d:SK.definition) : bool =
  SK.valid d && d.dependencies = [] && safe_witnesses s d.witnesses &&
  Scope.scoped (L.rev d.bound_sorts) d.body &&
  (match SK.instantiation d, SK.substitute 0 (L.length d.bound_sorts) [] d.witnesses d.body with
   | Some b, Some target ->
     Scope.scoped [] b && Scope.scoped [] target &&
     SK.definition_of (SK.source d) b = Some d &&
     SB.instantiate 0 (variables d) (terms d) d.body = Some target
   | _, _ -> false)

type definition (s:S.checked_schema) = d:SK.definition{eligible s d}

let definition_of (s:S.checked_schema) (a b:expr) : option (definition s) =
  match SK.definition_of a b with
  | Some d ->
    if eligible s d && Scope.scoped [] a && Scope.scoped [] b
    then Some d else None
  | None -> None

(* Typed-root G2: a Hilbert choice is a GHOST function that picks ONE whole
   typed tuple for a joint predicate over all witness coordinates (never one
   coordinate at a time). The model side of the Sorted semantics is ghost,
   so the predicates it is applied to are ghost propositions; a Tot choice
   over `prop` would not be constructible. `ghost_choice` below constructs
   one from the installed FStar.IndefiniteDescription ghost API only. *)
noeq
type hilbert_choice (base:sort -> Type0) (s:S.checked_schema) = {
  epsilon: ss:list sort ->
    predicate:(V.arguments base (S.signature s) ss -> prop) ->
    GTot (vs:V.arguments base (S.signature s) ss{
      (exists (ws:V.arguments base (S.signature s) ss). predicate ws) ==> predicate vs});
}

(* A typed inhabitant of every argument list, from an inhabitant of every
   base carrier (S.value_inhabitant also covers datatype sorts). *)
noextract
let rec arguments_inhabitant (#base:sort -> Type0) (s:S.checked_schema)
                             (base_value:(t:sort -> base t)) (ss:list sort)
  : Tot (V.arguments base (S.signature s) ss) (decreases ss) =
  match ss with
  | [] -> []
  | t :: rest -> S.value_inhabitant s base_value t :: arguments_inhabitant s base_value rest

(* ONE choice of the whole tuple: a satisfying tuple when one exists,
   otherwise the default tuple. No axiom beyond the library's ghost
   strong_excluded_middle / indefinite_description_ghost. *)
noextract
let ghost_epsilon (#base:sort -> Type0) (s:S.checked_schema) (base_value:(t:sort -> base t))
                  (ss:list sort) (predicate:V.arguments base (S.signature s) ss -> prop)
  : GTot (vs:V.arguments base (S.signature s) ss{
      (exists (ws:V.arguments base (S.signature s) ss). predicate ws) ==> predicate vs}) =
  if ID.strong_excluded_middle (exists (ws:V.arguments base (S.signature s) ss). predicate ws)
  then ID.indefinite_description_ghost (V.arguments base (S.signature s) ss) predicate
  else arguments_inhabitant s base_value ss

noextract
let ghost_choice (#base:sort -> Type0) (s:S.checked_schema) (base_value:(t:sort -> base t))
  : hilbert_choice base s =
  { epsilon = (fun ss predicate -> ghost_epsilon s base_value ss predicate) }

let rec tuple_at (#base:sort -> Type0) (sigma:V.signature) (ss:list sort)
                 (vs:V.arguments base sigma ss) (n:nat{n < L.length ss})
  : Tot (V.value base sigma (L.index ss n)) (decreases ss) =
  match ss, vs with
  | _ :: rest, v :: tail -> if n = 0 then v else tuple_at sigma rest tail (n - 1)
  | _, _ -> FStar.Pervasives.false_elim ()

val lemma_component (ss:list sort) (ws:list SK.witness) (f:func_decl) (n:nat)
  : Lemma (requires SK.valid_witnesses ss [] ws /\ SK.component f ws == Some n)
          (ensures n < L.length ss /\ f.range == L.index ss n /\ f.domain == [] /\ f.interp == None)


let override (#base:sort -> Type0) (s:S.checked_schema) (d:definition s)
             (vs:V.arguments base (S.signature s) (L.rev d.bound_sorts))
             (other:V.interpretation base (S.signature s))
  : V.interpretation base (S.signature s) = {
  application = (fun f args ->
    match SK.component f d.witnesses with
    | Some n ->
      lemma_component (L.rev d.bound_sorts) d.witnesses f n;
      V.lemma_sort_eq f.range (L.index (L.rev d.bound_sorts) n);
      tuple_at (S.signature s) (L.rev d.bound_sorts) vs n
    | None -> other.application f args);
  quantification = other.quantification;
}

let goal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
         (d:definition s) (vs:V.arguments base (S.signature s) (L.rev d.bound_sorts)) : prop =
  T.truth_at s bc eq other (L.rev d.bound_sorts)
    (V.extend (S.signature s) [] (L.rev d.bound_sorts) vs (T.empty_environment (S.signature s)))
    d.body == not d.negative

let selected (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
             (eq:T.scalar_model base) (choice:hilbert_choice base s)
             (other:V.interpretation base (S.signature s)) (d:definition s)
  : GTot (vs:V.arguments base (S.signature s) (L.rev d.bound_sorts){
      (exists (ws:V.arguments base (S.signature s) (L.rev d.bound_sorts)).
        goal s bc eq other d ws) ==> goal s bc eq other d vs}) =
  choice.epsilon (L.rev d.bound_sorts) (goal s bc eq other d)

(* Existential semantics over GHOST bodies (Q.ghost_body, the argument type
   of V.interpretation's quantification), named per case like
   Q.forall_case (R1's exists_case read through the Sorted carrier). *)
let exists_case (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (other:V.interpretation base (S.signature s))
                (bound:list sort) (body:Q.ghost_body base s bound) : prop =
  T.truth_value s bc (other.quantification Exists_k bound bool_sort body) <==>
  (exists (vs:V.arguments base (S.signature s) (L.rev bound)). T.truth_value s bc (body vs))

let exists_model (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (other:V.interpretation base (S.signature s)) : prop =
  forall (bound:list sort) (body:Q.ghost_body base s bound). exists_case s bc other bound body

val lemma_signature_application_fresh (#base:sort -> Type0) (s:S.checked_schema)
                                      (bc:S.boolean_carrier base)
                                      (other:V.interpretation base (S.signature s))
                                      (d:definition s)
                                      (vs:V.arguments base (S.signature s) (L.rev d.bound_sorts))
                                      (f:func_decl) (args:V.arguments base (S.signature s) f.domain)
  : Lemma (requires SK.component f d.witnesses == None)
          (ensures S.application s bc other f args ==
                   S.application s bc (override s d vs other) f args)

val lemma_application_fresh (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (d:definition s) (vs:V.arguments base (S.signature s) (L.rev d.bound_sorts))
                            (f:func_decl) (args:V.arguments base (S.signature s) f.domain)
  : Lemma (requires SK.component f d.witnesses == None)
          (ensures T.application s bc eq other f args ==
                   T.application s bc eq (override s d vs other) f args)

val lemma_fresh (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (d:definition s) (vs:V.arguments base (S.signature s) (L.rev d.bound_sorts))
                    (scope:list sort) (rho:V.environment base (S.signature s) scope) (e:expr)
  : Lemma (requires Scope.scoped scope e /\ SK.fresh d.witnesses e)
          (ensures T.evaluate_at s bc eq other scope rho e ==
                   T.evaluate_at s bc eq (override s d vs other) scope rho e)


val lemma_fresh_args (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (d:definition s) (vs:V.arguments base (S.signature s) (L.rev d.bound_sorts))
                    (scope:list sort) (rho:V.environment base (S.signature s) scope)
                    (args:list expr) (ss:list sort)
  : Lemma (requires Scope.scoped_args scope args /\ sorts_match args ss /\ SK.fresh_args d.witnesses args)
          (ensures V.evaluate_args (S.signature s) (T.interpretation s bc eq other) scope rho args ss ==
                   V.evaluate_args (S.signature s) (T.interpretation s bc eq (override s d vs other))
                     scope rho args ss)


val lemma_terms (s:S.checked_schema) (ws:list SK.witness)
  : Lemma (requires safe_witnesses s ws)
          (ensures Scope.scoped_args [] (L.map (fun (_, f) -> App f []) ws))


val lemma_argument (ws:list SK.witness) (n:nat) (term:expr)
  : Lemma (requires SB.argument n (L.map fst ws) (L.map (fun (_, f) -> App f []) ws) == Some term)
          (ensures exists (f:func_decl). term == App f [] /\ SK.lookup n ws == Some f)


val lemma_lookup_safe (s:S.checked_schema) (ws:list SK.witness) (n:nat) (f:func_decl)
  : Lemma (requires safe_witnesses s ws /\ SK.lookup n ws == Some f)
          (ensures constant_safe s f)


val lemma_extend_at (#base:sort -> Type0) (sigma:V.signature) (ss:list sort)
                        (vs:V.arguments base sigma ss) (n:nat{n < L.length ss})
  : Lemma (V.extend sigma [] ss vs (T.empty_environment sigma) n == tuple_at sigma ss vs n)


val lemma_instance_environment (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (d:definition s) (vs:V.arguments base (S.signature s) (L.rev d.bound_sorts))
  : Lemma (Q.instance_environments (S.signature s) (T.interpretation s bc eq (override s d vs other))
            [] (L.rev d.bound_sorts) (variables d) (terms d)
            (V.extend (S.signature s) [] (L.rev d.bound_sorts) vs (T.empty_environment (S.signature s)))
            (T.empty_environment (S.signature s)) (T.empty_environment (S.signature s)))

val lemma_instance_value (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (d:definition s) (vs:V.arguments base (S.signature s) (L.rev d.bound_sorts))
                         (target:expr)
  : Lemma (requires Scope.scoped [] target /\
                    SB.instantiate 0 (variables d) (terms d) d.body == Some target)
          (ensures T.evaluate_at s bc eq (override s d vs other) (L.rev d.bound_sorts)
                     (V.extend (S.signature s) [] (L.rev d.bound_sorts) vs
                       (T.empty_environment (S.signature s))) d.body ==
                   T.evaluate s bc eq (override s d vs other) target)

val lemma_negate (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s)) (e:expr)
  : Lemma (requires Scope.scoped [] e /\ get_sort e == bool_sort)
          (ensures Scope.scoped [] (SK.negate e) /\ get_sort (SK.negate e) == bool_sort /\
                   T.truth s bc eq other (SK.negate e) == not (T.truth s bc eq other e))

val lemma_source_goal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (d:definition s)
  : Lemma (requires Q.forall_model s bc other /\ exists_model s bc other)
          (ensures T.truth s bc eq other (SK.source d) <==>
            (exists (vs:V.arguments base (S.signature s) (L.rev d.bound_sorts)).
              goal s bc eq other d vs))

val lemma_definition_parts (s:S.checked_schema) (a b:expr) (d:definition s)
  : Lemma (requires definition_of s a b == Some d)
          (ensures SK.source d == a /\ SK.instantiation d == Some b /\
                   Scope.scoped [] a /\ Scope.scoped [] b /\
                   get_sort a == bool_sort /\ get_sort b == bool_sort /\
                   Some? (SK.substitute 0 (L.length d.bound_sorts) [] d.witnesses d.body) /\
                   SB.instantiate 0 (variables d) (terms d) d.body ==
                     SK.substitute 0 (L.length d.bound_sorts) [] d.witnesses d.body)

val lemma_epsilon_instance (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (choice:hilbert_choice base s)
                          (other:V.interpretation base (S.signature s))
                          (a b:expr) (d:definition s)
  : Lemma (requires definition_of s a b == Some d /\ Q.forall_model s bc other /\ exists_model s bc other)
          (ensures
            (let vs = selected s bc eq choice other d in
             T.truth s bc eq other a == T.truth s bc eq (override s d vs other) b))

val lemma_disjoint_lookup (newer older:list SK.witness) (n:nat) (f:func_decl)
  : Lemma (requires SK.disjoint newer older /\ SK.lookup n older == Some f)
          (ensures SK.component f newer == None)


val lemma_interpreted_fresh (ss:list sort) (ws:list SK.witness) (f:func_decl)
  : Lemma (requires SK.valid_witnesses ss [] ws /\ f.interp <> None)
          (ensures SK.component f ws == None)


val lemma_substitute_fresh (newer older:list SK.witness) (depth count:nat) (e target:expr)
  : Lemma (requires SK.fresh newer e /\ SK.disjoint newer older /\
                    SK.substitute depth count [] older e == Some target)
          (ensures SK.fresh newer target)


val lemma_substitute_args_fresh (newer older:list SK.witness) (depth count:nat) (args targets:list expr)
  : Lemma (requires SK.fresh_args newer args /\ SK.disjoint newer older /\
                    SK.substitute_args depth count [] older args == Some targets)
          (ensures SK.fresh_args newer targets)


val lemma_source_scoped (s:S.checked_schema) (d:definition s)
  : Lemma (Scope.scoped [] (SK.source d) /\ get_sort (SK.source d) == bool_sort)

val lemma_source_fresh (s:S.checked_schema) (newer:definition s) (older:SK.definition)
  : Lemma (requires SK.fresh newer.witnesses older.body)
          (ensures SK.fresh newer.witnesses (SK.source older))

val lemma_instantiation_target (d:SK.definition) (b:expr)
  : Lemma (requires d.dependencies == [] /\ SK.instantiation d == Some b)
          (ensures Some? (SK.substitute 0 (L.length d.bound_sorts) [] d.witnesses d.body) /\
                   b == (let target = Some?.v (SK.substitute 0 (L.length d.bound_sorts) [] d.witnesses d.body) in
                         if d.negative then SK.negate target else target))

val lemma_negate_fresh (ws:list SK.witness) (e:expr)
  : Lemma (requires SK.fresh ws e /\ SK.component R.not_decl ws == None)
          (ensures SK.fresh ws (SK.negate e))

val lemma_instance_fresh (s:S.checked_schema) (newer older:definition s) (b:expr)
  : Lemma (requires SK.safe_extension newer [older] /\ SK.instantiation older == Some b)
          (ensures SK.fresh newer.witnesses b)

let instance_holds (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (d:definition s) : prop =
  forall (b:expr). SK.instantiation d == Some b ==>
    T.truth s bc eq other (SK.source d) == T.truth s bc eq other b

let rec context_model (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (ds:list (definition s)) : Tot prop (decreases ds) =
  match ds with [] -> True | d :: rest -> instance_holds s bc eq other d /\ context_model s bc eq other rest

val lemma_context_member (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (ds:list (definition s)) (d:definition s)
  : Lemma (requires context_model s bc eq other ds /\ L.mem d ds)
          (ensures instance_holds s bc eq other d)


let rec build (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
              (eq:T.scalar_model base) (choice:hilbert_choice base s)
              (ds:list (definition s)) (other:V.interpretation base (S.signature s))
  : GTot (V.interpretation base (S.signature s)) (decreases ds) =
  match ds with
  | [] -> other
  | d :: rest ->
    let older = build s bc eq choice rest other in
    override s d (selected s bc eq choice older d) older

val lemma_build_quantification (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (eq:T.scalar_model base) (choice:hilbert_choice base s)
                                   (ds:list (definition s)) (other:V.interpretation base (S.signature s))
  : Lemma ((build s bc eq choice ds other).quantification == other.quantification)


let rec erase (s:S.checked_schema) (ds:list (definition s)) : Tot (list SK.definition) (decreases ds) =
  match ds with [] -> [] | d :: rest -> (d <: SK.definition) :: erase s rest

val lemma_context_preserved (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                (newer:definition s)
                                (vs:V.arguments base (S.signature s) (L.rev newer.bound_sorts))
                                (ds:list (definition s))
  : Lemma (requires SK.safe_extension newer (erase s ds) /\ context_model s bc eq other ds)
          (ensures context_model s bc eq (override s newer vs other) ds)


val lemma_quantification_models (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                (other newer:V.interpretation base (S.signature s))
  : Lemma (requires other.quantification == newer.quantification /\
                    Q.forall_model s bc other /\ exists_model s bc other)
          (ensures Q.forall_model s bc newer /\ exists_model s bc newer)

val lemma_build_context (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (choice:hilbert_choice base s)
                           (ds:list (definition s)) (other:V.interpretation base (S.signature s))
  : Lemma (requires SK.ordered_context (erase s ds) /\ Q.forall_model s bc other /\ exists_model s bc other)
          (ensures context_model s bc eq (build s bc eq choice ds other) ds)


val lemma_build_inputs (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (choice:hilbert_choice base s)
                          (ds:list (definition s)) (other:V.interpretation base (S.signature s))
                          (inputs:list expr)
  : Lemma (requires SK.fresh_inputs (erase s ds) inputs)
          (ensures T.truths s bc eq other inputs == T.truths s bc eq (build s bc eq choice ds other) inputs)
