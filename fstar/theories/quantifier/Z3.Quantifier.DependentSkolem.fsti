module Z3.Quantifier.DependentSkolem

(* Dependent Skolem FUNCTIONS for the Sorted epsilon route (nnf-neg/nnf-pos
   certificates, Z3.Quantifier.NnfReplay), in the Sorted semantics of
   Z3.Semantics.Core, with ONE joint choice per typed argument tuple.

   A dependent Skolem step `sk` inside an NNF certificate concludes
       (exists bs. body) ~ body[f_k(x_1, .., x_m) / bound_k]
   (or the negative form (not (forall bs. body)) ~ (not body[..])) at an
   OPEN scope: its free variables x_1..x_m are outer binders. The definition
   d = Z3.Quantifier.Skolem.definition_of(source, target) records the bound
   sorts, the dependencies deps = [(n_1, t_1); ..; (n_m, t_m)] (de Bruijn
   index in the outer scope and sort, in the order of the functions'
   arguments) and the witness functions f_k (domain = dependency sorts,
   range = the k-th bound sort of L.rev bs).

   1. The executable gate (`eligible`): SK.valid (complete typed argument
      tuples: every witness has domain = dependency sorts and range = its
      bound sort; the body mentions only the dependencies; witnesses fresh in
      the body; no repeated dependency index), at least one dependency (the
      zero-dependency case is the closed route of Z3.Quantifier.SkolemSoundness), witnesses
      that are uninterpreted functions outside every theory and datatype
      operator (`function_safe`), a dependency scope of at most
      `scope_limit` positions in which every dependency is typed
      (`deps_typed`), and the CLOSURE of the step scoped at [].

   2. The closure. The open equation is closed by quantifying over the
      dependency scope: position n of `closure_scope d` has the sort of the
      dependency with index n, or Bool for a position the step does not
      mention; `closure d` = (forall cb. (= source instance)) with
      L.rev cb @ [] = closure_scope d. It is a closed Boolean formula and is
      the only form in which the epsilon route exports a dependent step: the
      replay accepts an open `sk` step at a scope S only when its closure is
      an assertion, and reads it at S through `lemma_coincide` (both sides
      are typed at S and at the closure scope; the environments agree on
      every position where both scopes have the same sort).

   3. The model (`doverride`, `build`): for each argument tuple `args`, ONE
      whole bound tuple is chosen by the Root ghost choice
      (E.hilbert_choice, FStar.IndefiniteDescription only) for the joint
      predicate `dgoal`: the body holds (is false, for a negative step) at
      every environment of the closure scope that has the values `args` at
      the dependencies, read in the PRE-extension interpretation `other`
      (the witnesses do not occur in the body, so this is not circular).
      Every witness function returns ITS coordinate of that SAME tuple; every
      other symbol and the quantifiers are unchanged.

   4. Proved: the instance lemma (`lemma_instance`: at EVERY environment of
      the closure scope, the source and the instance have the same truth in
      the extension; by the open substitution lemma `lemma_substitute` for
      SK.substitute with dependency_arguments, the evaluation of a witness
      application as the coordinate of the selected tuple, and the coverage
      coincidence `lemma_covered`), the closure lemma, the context model of
      an ordered list of definitions built one after another from one
      `other` (`lemma_build_context`), preservation of the original inputs
      (`lemma_build_inputs`) and of the closed epsilon context
      (`lemma_build_closed`) by freshness, and the quantifier laws
      (`lemma_build_quantification`). No assumption, axiom or admit. *)

open Z3.Ast.Syntax
open FStar.List.Tot
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module I = Z3.Arith.Integer.Semantics
module Q = Z3.Quantifier.Semantics
module E = Z3.Quantifier.SkolemSoundness
module SK = Z3.Quantifier.Skolem
module Scope = Z3.Ast.Scope
module R = Z3.Proof.Clause
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module FE = FStar.FunctionalExtensionality

(* ---------------------------------------------------------------------- *)
(* 1. The executable gate                                                   *)
(* ---------------------------------------------------------------------- *)

(* Every dependency names a position of `scope` with exactly its sort. *)
let rec deps_typed (scope:list sort) (deps:list SK.dependency) : Tot bool (decreases deps) =
  match deps with
  | [] -> true
  | (n, t) :: rest -> n < L.length scope && L.index scope n = t && deps_typed scope rest

let rec dependency_sort (deps:list SK.dependency) (n:nat) : Tot (option sort) (decreases deps) =
  match deps with
  | [] -> None
  | (m, t) :: rest -> if m = n then Some t else dependency_sort rest n

(* One more than the largest dependency index. *)
let rec dependency_bound (deps:list SK.dependency) : Tot nat (decreases deps) =
  match deps with
  | [] -> 0
  | (n, _) :: rest -> let b = dependency_bound rest in if n + 1 > b then n + 1 else b

(* Positions n .. n + count - 1 of the dependency scope. *)
let rec padded (deps:list SK.dependency) (n count:nat) : Tot (list sort) (decreases count) =
  if count = 0 then []
  else (match dependency_sort deps n with Some t -> t | None -> bool_sort) :: padded deps (n + 1) (count - 1)

(* A documented conservative cap on the size of a dependency scope (its
   positions are allocated); no realistic binder nesting reaches it. *)
let scope_limit : nat = 4096

let closure_binders (d:SK.definition) : list sort =
  if dependency_bound d.SK.dependencies <= scope_limit
  then L.rev (padded d.SK.dependencies 0 (dependency_bound d.SK.dependencies))
  else []

(* The scope of the closure's body (L.rev of its binder list, as Scope.scoped
   reads a quantifier). *)
let closure_scope (d:SK.definition) : list sort = L.rev (closure_binders d) @ []

let closure_of (d:SK.definition) (b:expr) : expr =
  Quantifier Forall_k (closure_binders d) bool_sort (R.mk_eq_expr (SK.source d) b)

(* A witness: an uninterpreted function outside every theory operator, the
   datatype signature, recognizers and accessors (E.constant_safe without
   the arity restriction). *)
let function_safe (s:S.checked_schema) (f:func_decl) : bool =
  f.interp = None && f.int_params = [] &&
  not (L.mem f (S.signature s)) && T.classify f = T.Other &&
  I.classify f = I.Other && S.find_recognizer f s.S.cases = None &&
  S.find_accessor f s.S.cases = None

let rec safe_functions (s:S.checked_schema) (ws:list SK.witness) : Tot bool (decreases ws) =
  match ws with [] -> true | (_, f) :: rest -> function_safe s f && safe_functions s rest

let eligible (s:S.checked_schema) (d:SK.definition) : bool =
  SK.valid d && Cons? d.SK.dependencies && safe_functions s d.SK.witnesses &&
  dependency_bound d.SK.dependencies <= scope_limit &&
  deps_typed (closure_scope d) d.SK.dependencies &&
  Scope.scoped (L.rev d.SK.bound_sorts @ closure_scope d) d.SK.body &&
  (match SK.substitute 0 (L.length d.SK.bound_sorts) d.SK.dependencies d.SK.witnesses d.SK.body,
         SK.instantiation d with
   | Some target, Some b -> Scope.scoped (closure_scope d) target && Scope.scoped [] (closure_of d b)
   | _, _ -> false)

type definition (s:S.checked_schema) = d:SK.definition{eligible s d}

(* The substituted body and the instance (the target, negated for a
   negative step) of an eligible definition. *)
let target_of (#s:S.checked_schema) (d:definition s) : expr =
  Some?.v (SK.substitute 0 (L.length d.SK.bound_sorts) d.SK.dependencies d.SK.witnesses d.SK.body)

let instance_of (#s:S.checked_schema) (d:definition s) : expr = Some?.v (SK.instantiation d)

let closure (#s:S.checked_schema) (d:definition s) : expr = closure_of d (instance_of d)

(* The definition of an `sk` step (source ~ target), when eligible. *)
let definition_of (s:S.checked_schema) (a b:expr) : option (definition s) =
  match SK.definition_of a b with
  | Some d -> if eligible s d then Some d else None
  | None -> None

let rec erase (s:S.checked_schema) (ds:list (definition s)) : Tot (list SK.definition) (decreases ds) =
  match ds with [] -> [] | d :: rest -> (d <: SK.definition) :: erase s rest

let rec closures (s:S.checked_schema) (ds:list (definition s)) : Tot (list expr) (decreases ds) =
  match ds with [] -> [] | d :: rest -> closure d :: closures s rest

(* ---------------------------------------------------------------------- *)
(* 2. Environments                                                          *)
(* ---------------------------------------------------------------------- *)

val lemma_index_split (xs ys:list sort) (n:nat{n < L.length (xs @ ys)})
  : Lemma (ensures (LP.append_length xs ys;
                    (n < L.length xs ==> L.index (xs @ ys) n == L.index xs n) /\
                    (n >= L.length xs ==> n - L.length xs < L.length ys /\
                                          L.index (xs @ ys) n == L.index ys (n - L.length xs))))


val lemma_extend_index (#base:sort -> Type0) (sigma:V.signature) (scope bound:list sort)
                           (vs:V.arguments base sigma bound) (rho:V.environment base sigma scope)
                           (n:nat{n < L.length (bound @ scope)})
  : Lemma (ensures (LP.append_length bound scope;
                    (n < L.length bound ==>
                       (V.extend sigma scope bound vs rho n <: V.tree base) ==
                       (E.tuple_at sigma bound vs n <: V.tree base)) /\
                    (n >= L.length bound ==> n - L.length bound < L.length scope /\
                       (V.extend sigma scope bound vs rho n <: V.tree base) ==
                       (rho (n - L.length bound) <: V.tree base))))


let compatible (#base:sort -> Type0) (sigma:V.signature) (a b:list sort)
               (rho:V.environment base sigma a) (eta:V.environment base sigma b) : prop =
  forall (n:nat{n < L.length a /\ n < L.length b}).
    L.index a n == L.index b n ==> (rho n <: V.tree base) == (eta n <: V.tree base)

val lemma_compatible_extend (#base:sort -> Type0) (sigma:V.signature) (a b bound:list sort)
                            (vs:V.arguments base sigma bound)
                            (rho:V.environment base sigma a) (eta:V.environment base sigma b)
  : Lemma (requires compatible sigma a b rho eta)
          (ensures compatible sigma (bound @ a) (bound @ b)
                     (V.extend sigma a bound vs rho) (V.extend sigma b bound vs eta))

val lemma_coincide (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                       (a b:list sort) (rho:V.environment base sigma a) (eta:V.environment base sigma b)
                       (e:expr)
  : Lemma (requires Scope.scoped a e /\ Scope.scoped b e /\ compatible sigma a b rho eta)
          (ensures (V.evaluate sigma i a rho e <: V.tree base) == (V.evaluate sigma i b eta e <: V.tree base))


val lemma_coincide_args (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                        (a b:list sort) (rho:V.environment base sigma a) (eta:V.environment base sigma b)
                        (args:list expr) (ss:list sort)
  : Lemma (requires Scope.scoped_args a args /\ Scope.scoped_args b args /\ sorts_match args ss /\
                    compatible sigma a b rho eta)
          (ensures V.evaluate_args sigma i a rho args ss == V.evaluate_args sigma i b eta args ss)


let covered_agree (#base:sort -> Type0) (sigma:V.signature) (scope:list sort)
                  (rho eta:V.environment base sigma scope) (depth:nat) (deps:list SK.dependency) : prop =
  forall (n:nat{n < L.length scope}).
    (n < depth \/ L.mem (n - depth) (SK.dependency_indices deps)) ==> rho n == eta n

val lemma_covered_extend (#base:sort -> Type0) (sigma:V.signature) (scope bound:list sort)
                         (vs:V.arguments base sigma bound) (rho eta:V.environment base sigma scope)
                         (depth:nat) (deps:list SK.dependency)
  : Lemma (requires covered_agree sigma scope rho eta depth deps)
          (ensures covered_agree sigma (bound @ scope) (V.extend sigma scope bound vs rho)
                     (V.extend sigma scope bound vs eta) (depth + L.length bound) deps)

val lemma_covered (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                      (scope:list sort) (rho eta:V.environment base sigma scope)
                      (depth:nat) (deps:list SK.dependency) (e:expr)
  : Lemma (requires Scope.scoped scope e /\ SK.covered depth deps e /\ covered_agree sigma scope rho eta depth deps)
          (ensures V.evaluate sigma i scope rho e == V.evaluate sigma i scope eta e)


val lemma_covered_args (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                       (scope:list sort) (rho eta:V.environment base sigma scope)
                       (depth:nat) (deps:list SK.dependency) (args:list expr) (ss:list sort)
  : Lemma (requires Scope.scoped_args scope args /\ sorts_match args ss /\ SK.covered_args depth deps args /\
                    covered_agree sigma scope rho eta depth deps)
          (ensures V.evaluate_args sigma i scope rho args ss == V.evaluate_args sigma i scope eta args ss)


let rec agrees (#base:sort -> Type0) (sigma:V.signature) (scope:list sort) (rho:V.environment base sigma scope)
               (depth:nat) (deps:list SK.dependency) (args:list (V.tree base)) : Tot prop (decreases deps) =
  match deps, args with
  | [], [] -> True
  | (n, _) :: rest, a :: tail ->
    depth + n < L.length scope /\ (rho (depth + n) <: V.tree base) == a /\ agrees sigma scope rho depth rest tail
  | _, _ -> False

(* The argument tuple of a typed environment. *)
let rec gather (#base:sort -> Type0) (sigma:V.signature) (scope:list sort) (rho:V.environment base sigma scope)
               (deps:list SK.dependency{deps_typed scope deps})
  : Tot (args:V.arguments base sigma (SK.dependency_sorts deps){agrees sigma scope rho 0 deps args})
        (decreases deps) =
  match deps with
  | [] -> []
  | (n, t) :: rest ->
    let v : V.value base sigma t = rho n in
    v :: gather sigma scope rho rest

val lemma_agrees_shift (#base:sort -> Type0) (sigma:V.signature) (scope bound:list sort)
                           (vs:V.arguments base sigma bound) (rho:V.environment base sigma scope)
                           (depth:nat) (deps:list SK.dependency) (args:list (V.tree base))
  : Lemma (requires agrees sigma scope rho depth deps args)
          (ensures agrees sigma (bound @ scope) (V.extend sigma scope bound vs rho) (depth + L.length bound) deps args)


val lemma_agrees_same (#base:sort -> Type0) (sigma:V.signature) (scope:list sort)
                          (rho eta:V.environment base sigma scope)
                          (deps:list SK.dependency) (args:list (V.tree base)) (m:nat)
  : Lemma (requires agrees sigma scope rho 0 deps args /\ agrees sigma scope eta 0 deps args /\
                    L.mem m (SK.dependency_indices deps))
          (ensures m < L.length scope /\ rho m == eta m)


val lemma_dependency_arguments (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                                   (b:list sort) (eta:V.environment base sigma b) (depth:nat)
                                   (deps:list SK.dependency) (args:list (V.tree base)) (ss:list sort)
  : Lemma (requires agrees sigma b eta depth deps args /\
                    Scope.scoped_args b (SK.dependency_arguments depth deps) /\
                    sorts_match (SK.dependency_arguments depth deps) ss)
          (ensures (V.evaluate_args sigma i b eta (SK.dependency_arguments depth deps) ss <: list (V.tree base)) == args)


let witness_value (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                  (deps:list SK.dependency) (f:func_decl)
                  (args:V.arguments base sigma (SK.dependency_sorts deps)) : GTot (V.tree base) =
  if f.domain = SK.dependency_sorts deps then (i.V.application f args <: V.tree base) else V.Constructor f []

let coordinate (#base:sort -> Type0) (sigma:V.signature) (bound:list sort) (vs:V.arguments base sigma bound)
               (m:nat) : V.tree base =
  if m < L.length bound then (E.tuple_at sigma bound vs m <: V.tree base) else V.Constructor R.not_decl []

(* Every witness returns its coordinate of the ONE tuple `vs` on `args`. *)
let witness_selects (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                     (deps:list SK.dependency) (ws:list SK.witness) (bound:list sort)
                     (args:V.arguments base sigma (SK.dependency_sorts deps))
                     (vs:V.arguments base sigma bound) (m:nat) (f:func_decl) : prop =
  SK.lookup m ws == Some f ==>
    m < L.length bound /\ not (L.mem f sigma) /\ f.domain == SK.dependency_sorts deps /\
    witness_value sigma i deps f args == coordinate sigma bound vs m

let witnesses_select (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                     (deps:list SK.dependency) (ws:list SK.witness) (bound:list sort)
                     (args:V.arguments base sigma (SK.dependency_sorts deps))
                     (vs:V.arguments base sigma bound) : prop =
  forall (m:nat) (f:func_decl). witness_selects sigma i deps ws bound args vs m f

(* The environment of the substituted term (scope a) and of the result
   (scope b): equal below depth, the tuple vs at the substituted block, and
   shifted by the block above it. *)
let subst_envs (#base:sort -> Type0) (sigma:V.signature) (bound:list sort) (vs:V.arguments base sigma bound)
               (depth:nat) (a b:list sort) (rho:V.environment base sigma a) (eta:V.environment base sigma b)
  : prop =
  L.length a == L.length b + L.length bound /\ depth <= L.length b /\
  (forall (n:nat{n < L.length a}).
    (n < depth ==> (rho n <: V.tree base) == (eta n <: V.tree base)) /\
    (depth <= n /\ n < depth + L.length bound ==> (rho n <: V.tree base) == coordinate sigma bound vs (n - depth)) /\
    (depth + L.length bound <= n ==> (rho n <: V.tree base) == (eta (n - L.length bound) <: V.tree base)))

val lemma_subst_envs_extend (#base:sort -> Type0) (sigma:V.signature) (bound:list sort)
                            (vs:V.arguments base sigma bound) (depth:nat) (a b inner:list sort)
                            (ws:V.arguments base sigma inner)
                            (rho:V.environment base sigma a) (eta:V.environment base sigma b)
  : Lemma (requires subst_envs sigma bound vs depth a b rho eta)
          (ensures subst_envs sigma bound vs (depth + L.length inner) (inner @ a) (inner @ b)
                     (V.extend sigma a inner ws rho) (V.extend sigma b inner ws eta))

val lemma_substitute (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                         (deps:list SK.dependency) (ws:list SK.witness) (bound:list sort)
                         (args:V.arguments base sigma (SK.dependency_sorts deps))
                         (vs:V.arguments base sigma bound) (depth:nat) (a b:list sort)
                         (rho:V.environment base sigma a) (eta:V.environment base sigma b) (e r:expr)
  : Lemma (requires Scope.scoped a e /\ Scope.scoped b r /\
                    SK.substitute depth (L.length bound) deps ws e == Some r /\
                    subst_envs sigma bound vs depth a b rho eta /\
                    agrees sigma b eta depth deps args /\
                    witnesses_select sigma i deps ws bound args vs)
          (ensures (V.evaluate sigma i a rho e <: V.tree base) == (V.evaluate sigma i b eta r <: V.tree base))


val lemma_substitute_args (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                          (deps:list SK.dependency) (ws:list SK.witness) (bound:list sort)
                          (args:V.arguments base sigma (SK.dependency_sorts deps))
                          (vs:V.arguments base sigma bound) (depth:nat) (a b:list sort)
                          (rho:V.environment base sigma a) (eta:V.environment base sigma b)
                          (xs ys:list expr) (ss:list sort)
  : Lemma (requires Scope.scoped_args a xs /\ Scope.scoped_args b ys /\ sorts_match xs ss /\ sorts_match ys ss /\
                    SK.substitute_args depth (L.length bound) deps ws xs == Some ys /\
                    subst_envs sigma bound vs depth a b rho eta /\
                    agrees sigma b eta depth deps args /\
                    witnesses_select sigma i deps ws bound args vs)
          (ensures V.evaluate_args sigma i a rho xs ss == V.evaluate_args sigma i b eta ys ss)


let dgoal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s)) (d:definition s)
          (args:V.arguments base (S.signature s) (SK.dependency_sorts d.SK.dependencies))
          (vs:V.arguments base (S.signature s) (L.rev d.SK.bound_sorts)) : prop =
  forall (rho:V.environment base (S.signature s) (closure_scope d)).
    agrees (S.signature s) (closure_scope d) rho 0 d.SK.dependencies args ==>
    T.truth_at s bc eq other (L.rev d.SK.bound_sorts @ closure_scope d)
      (V.extend (S.signature s) (closure_scope d) (L.rev d.SK.bound_sorts) vs rho) d.SK.body == not d.SK.negative

(* ONE choice of the whole bound tuple per argument tuple. *)
let dselected (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
              (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
              (other:V.interpretation base (S.signature s)) (d:definition s)
              (args:V.arguments base (S.signature s) (SK.dependency_sorts d.SK.dependencies))
  : GTot (vs:V.arguments base (S.signature s) (L.rev d.SK.bound_sorts){
      (exists (ws:V.arguments base (S.signature s) (L.rev d.SK.bound_sorts)).
         dgoal s bc eq other d args ws) ==>
      dgoal s bc eq other d args vs}) =
  choice.E.epsilon (L.rev d.SK.bound_sorts) (dgoal s bc eq other d args)

val lemma_witness (ss:list sort) (deps:list SK.dependency) (ws:list SK.witness) (f:func_decl) (n:nat)
  : Lemma (requires SK.valid_witnesses ss deps ws /\ SK.component f ws == Some n)
          (ensures n < L.length ss /\ f.range == L.index ss n /\
                   f.domain == SK.dependency_sorts deps /\ f.interp == None)


let doverride (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
              (eq:T.scalar_model base) (choice:E.hilbert_choice base s) (d:definition s)
              (other:V.interpretation base (S.signature s))
  : V.interpretation base (S.signature s) = {
  V.application = (fun f args ->
    match SK.component f d.SK.witnesses with
    | Some n ->
      lemma_witness (L.rev d.SK.bound_sorts) d.SK.dependencies d.SK.witnesses f n;
      let vs = dselected s bc eq choice other d args in
      V.lemma_sort_eq f.range (L.index (L.rev d.SK.bound_sorts) n);
      E.tuple_at (S.signature s) (L.rev d.SK.bound_sorts) vs n
    | None -> other.V.application f args);
  V.quantification = other.V.quantification;
}

val lemma_safe_component (s:S.checked_schema) (ws:list SK.witness) (f:func_decl)
  : Lemma (requires safe_functions s ws /\ Some? (SK.component f ws))
          (ensures function_safe s f)


val lemma_safe_application (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (f:func_decl) (xs:V.arguments base (S.signature s) f.domain)
  : Lemma (requires function_safe s f)
          (ensures T.application s bc eq other f xs == other.V.application f xs)

val lemma_select (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                 (other:V.interpretation base (S.signature s)) (d:definition s)
                 (args:V.arguments base (S.signature s) (SK.dependency_sorts d.SK.dependencies))
  : Lemma (witnesses_select (S.signature s) (T.interpretation s bc eq (doverride s bc eq choice d other))
             d.SK.dependencies d.SK.witnesses (L.rev d.SK.bound_sorts) args
             (dselected s bc eq choice other d args))

val lemma_signature_application_fresh (#base:sort -> Type0) (s:S.checked_schema)
                                      (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                                      (choice:E.hilbert_choice base s) (d:definition s)
                                      (other:V.interpretation base (S.signature s))
                                      (f:func_decl) (args:V.arguments base (S.signature s) f.domain)
  : Lemma (requires SK.component f d.SK.witnesses == None)
          (ensures S.application s bc other f args ==
                   S.application s bc (doverride s bc eq choice d other) f args)

val lemma_application_fresh (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (eq:T.scalar_model base) (choice:E.hilbert_choice base s) (d:definition s)
                            (other:V.interpretation base (S.signature s))
                            (f:func_decl) (args:V.arguments base (S.signature s) f.domain)
  : Lemma (requires SK.component f d.SK.witnesses == None)
          (ensures T.application s bc eq other f args ==
                   T.application s bc eq (doverride s bc eq choice d other) f args)

val lemma_fresh (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (choice:E.hilbert_choice base s) (d:definition s)
                    (other:V.interpretation base (S.signature s))
                    (scope:list sort) (rho:V.environment base (S.signature s) scope) (e:expr)
  : Lemma (requires Scope.scoped scope e /\ SK.fresh d.SK.witnesses e)
          (ensures T.evaluate_at s bc eq other scope rho e ==
                   T.evaluate_at s bc eq (doverride s bc eq choice d other) scope rho e)


val lemma_fresh_args (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (choice:E.hilbert_choice base s) (d:definition s)
                     (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (args:list expr) (ss:list sort)
  : Lemma (requires Scope.scoped_args scope args /\ sorts_match args ss /\ SK.fresh_args d.SK.witnesses args)
          (ensures V.evaluate_args (S.signature s) (T.interpretation s bc eq other) scope rho args ss ==
                   V.evaluate_args (S.signature s) (T.interpretation s bc eq (doverride s bc eq choice d other))
                     scope rho args ss)


val lemma_negate_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (scope:list sort) (rho:V.environment base (S.signature s) scope) (e:expr)
  : Lemma (requires Scope.scoped scope e /\ get_sort e == bool_sort)
          (ensures Scope.scoped scope (SK.negate e) /\ get_sort (SK.negate e) == bool_sort /\
                   T.truth_at s bc eq other scope rho (SK.negate e) == not (T.truth_at s bc eq other scope rho e))

val lemma_exists_truth (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (bound:list sort) (body:expr)
  : Lemma (requires E.exists_model s bc other /\
                    Scope.scoped (L.rev bound @ scope) body /\ get_sort body == bool_sort)
          (ensures
            T.truth_at s bc eq other scope rho (Quantifier Exists_k bound bool_sort body) <==>
            (exists (vs:V.arguments base (S.signature s) (L.rev bound)).
               T.truth_at s bc eq other (L.rev bound @ scope)
                 (V.extend (S.signature s) scope (L.rev bound) vs rho) body))

val lemma_subst_envs_base (#base:sort -> Type0) (sigma:V.signature) (scope bound:list sort)
                          (vs:V.arguments base sigma bound) (rho:V.environment base sigma scope)
  : Lemma (subst_envs sigma bound vs 0 (bound @ scope) scope (V.extend sigma scope bound vs rho) rho)

val lemma_target (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                 (other:V.interpretation base (S.signature s)) (d:definition s)
                 (rho:V.environment base (S.signature s) (closure_scope d))
  : Lemma (let args = gather (S.signature s) (closure_scope d) rho d.SK.dependencies in
           let vs = dselected s bc eq choice other d args in
           let j = doverride s bc eq choice d other in
           T.truth_at s bc eq j (L.rev d.SK.bound_sorts @ closure_scope d)
             (V.extend (S.signature s) (closure_scope d) (L.rev d.SK.bound_sorts) vs rho) d.SK.body ==
           T.truth_at s bc eq j (closure_scope d) rho (target_of d))

val lemma_agreeing (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s)) (d:definition s)
                   (args:list (V.tree base))
                   (ws:V.arguments base (S.signature s) (L.rev d.SK.bound_sorts))
                   (rho eta:V.environment base (S.signature s) (closure_scope d))
  : Lemma (requires agrees (S.signature s) (closure_scope d) rho 0 d.SK.dependencies args /\
                    agrees (S.signature s) (closure_scope d) eta 0 d.SK.dependencies args)
          (ensures T.truth_at s bc eq other (L.rev d.SK.bound_sorts @ closure_scope d)
                     (V.extend (S.signature s) (closure_scope d) (L.rev d.SK.bound_sorts) ws rho) d.SK.body ==
                   T.truth_at s bc eq other (L.rev d.SK.bound_sorts @ closure_scope d)
                     (V.extend (S.signature s) (closure_scope d) (L.rev d.SK.bound_sorts) ws eta) d.SK.body)

val lemma_goal (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s)) (d:definition s)
               (rho:V.environment base (S.signature s) (closure_scope d))
               (ws:V.arguments base (S.signature s) (L.rev d.SK.bound_sorts))
  : Lemma (requires T.truth_at s bc eq other (L.rev d.SK.bound_sorts @ closure_scope d)
                      (V.extend (S.signature s) (closure_scope d) (L.rev d.SK.bound_sorts) ws rho) d.SK.body ==
                    not d.SK.negative)
          (ensures dgoal s bc eq other d (gather (S.signature s) (closure_scope d) rho d.SK.dependencies) ws)

val lemma_forward (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                  (other:V.interpretation base (S.signature s)) (d:definition s)
                  (rho:V.environment base (S.signature s) (closure_scope d))
                  (ws:V.arguments base (S.signature s) (L.rev d.SK.bound_sorts))
  : Lemma (requires T.truth_at s bc eq (doverride s bc eq choice d other)
                      (L.rev d.SK.bound_sorts @ closure_scope d)
                      (V.extend (S.signature s) (closure_scope d) (L.rev d.SK.bound_sorts) ws rho) d.SK.body ==
                    not d.SK.negative)
          (ensures (let args = gather (S.signature s) (closure_scope d) rho d.SK.dependencies in
                    T.truth_at s bc eq (doverride s bc eq choice d other)
                      (L.rev d.SK.bound_sorts @ closure_scope d)
                      (V.extend (S.signature s) (closure_scope d) (L.rev d.SK.bound_sorts)
                        (dselected s bc eq choice other d args) rho) d.SK.body ==
                    not d.SK.negative))

val lemma_instance (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                   (other:V.interpretation base (S.signature s)) (d:definition s)
                   (rho:V.environment base (S.signature s) (closure_scope d))
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other)
          (ensures T.truth_at s bc eq (doverride s bc eq choice d other) (closure_scope d) rho (SK.source d) ==
                   T.truth_at s bc eq (doverride s bc eq choice d other) (closure_scope d) rho (instance_of d))

val lemma_closure (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                  (other:V.interpretation base (S.signature s)) (d:definition s)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other)
          (ensures T.truth s bc eq (doverride s bc eq choice d other) (closure d))

let rec build (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
              (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
              (ds:list (definition s)) (other:V.interpretation base (S.signature s))
  : GTot (V.interpretation base (S.signature s)) (decreases ds) =
  match ds with
  | [] -> other
  | d :: rest -> doverride s bc eq choice d (build s bc eq choice rest other)

val lemma_build_quantification (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                                   (ds:list (definition s)) (other:V.interpretation base (S.signature s))
  : Lemma ((build s bc eq choice ds other).V.quantification == other.V.quantification)


let rec context_model (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (ds:list (definition s)) : Tot prop (decreases ds) =
  match ds with
  | [] -> True
  | d :: rest -> T.truth s bc eq other (closure d) == true /\ context_model s bc eq other rest

val lemma_context_truths (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (ds:list (definition s))
  : Lemma (requires context_model s bc eq other ds)
          (ensures T.truths s bc eq other (closures s ds))


val lemma_uninterpreted (ss:list sort) (deps:list SK.dependency) (ws:list SK.witness) (f:func_decl)
  : Lemma (requires SK.valid_witnesses ss deps ws /\ f.interp <> None)
          (ensures SK.component f ws == None)


val lemma_arguments_fresh (ws:list SK.witness) (depth:nat) (deps:list SK.dependency)
  : Lemma (SK.fresh_args ws (SK.dependency_arguments depth deps))

val lemma_substitute_fresh (newer older:list SK.witness) (deps:list SK.dependency)
                               (depth count:nat) (e target:expr)
  : Lemma (requires SK.fresh newer e /\ SK.disjoint newer older /\
                    SK.substitute depth count deps older e == Some target)
          (ensures SK.fresh newer target)


val lemma_substitute_args_fresh (newer older:list SK.witness) (deps:list SK.dependency)
                                (depth count:nat) (args targets:list expr)
  : Lemma (requires SK.fresh_args newer args /\ SK.disjoint newer older /\
                    SK.substitute_args depth count deps older args == Some targets)
          (ensures SK.fresh_args newer targets)


val lemma_parts_fresh (newer older:SK.definition) (b:expr)
  : Lemma (requires SK.valid newer /\ SK.disjoint newer.SK.witnesses older.SK.witnesses /\
                    SK.fresh newer.SK.witnesses older.SK.body /\ SK.instantiation older == Some b)
          (ensures SK.fresh newer.SK.witnesses (SK.source older) /\ SK.fresh newer.SK.witnesses b)

val lemma_closure_fresh (#s:S.checked_schema) (newer:SK.definition) (older:definition s)
  : Lemma (requires SK.valid newer /\ SK.disjoint newer.SK.witnesses older.SK.witnesses /\
                    SK.fresh newer.SK.witnesses older.SK.body)
          (ensures SK.fresh newer.SK.witnesses (closure older))

val lemma_context_preserved (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                                (newer:definition s) (other:V.interpretation base (S.signature s))
                                (ds:list (definition s))
  : Lemma (requires SK.safe_extension newer (erase s ds) /\ context_model s bc eq other ds)
          (ensures context_model s bc eq (doverride s bc eq choice newer other) ds)


val lemma_build_context (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                            (ds:list (definition s)) (other:V.interpretation base (S.signature s))
  : Lemma (requires SK.ordered_context (erase s ds) /\ Q.forall_model s bc other /\ E.exists_model s bc other)
          (ensures context_model s bc eq (build s bc eq choice ds other) ds)


val lemma_build_inputs (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                           (ds:list (definition s)) (other:V.interpretation base (S.signature s))
                           (inputs:list expr)
  : Lemma (requires SK.fresh_inputs (erase s ds) inputs)
          (ensures T.truths s bc eq other inputs == T.truths s bc eq (build s bc eq choice ds other) inputs)


let rec safe_over (xs ys:list SK.definition) : Tot bool (decreases xs) =
  match xs with [] -> true | d :: rest -> SK.safe_extension d ys && safe_over rest ys

val lemma_safe_append (d:SK.definition) (xs ys:list SK.definition)
  : Lemma (requires SK.safe_extension d (xs @ ys))
          (ensures SK.safe_extension d xs /\ SK.safe_extension d ys)


val lemma_ordered_append (xs ys:list SK.definition)
  : Lemma (requires SK.ordered_context (xs @ ys))
          (ensures SK.ordered_context xs /\ SK.ordered_context ys /\ safe_over xs ys)


val lemma_closed_preserved (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                               (newer:definition s) (other:V.interpretation base (S.signature s))
                               (cds:list (E.definition s))
  : Lemma (requires SK.safe_extension newer (E.erase s cds) /\ E.context_model s bc eq other cds)
          (ensures E.context_model s bc eq (doverride s bc eq choice newer other) cds)


val lemma_build_closed (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (choice:E.hilbert_choice base s)
                           (ds:list (definition s)) (other:V.interpretation base (S.signature s))
                           (cds:list (E.definition s))
  : Lemma (requires safe_over (erase s ds) (E.erase s cds) /\ E.context_model s bc eq other cds)
          (ensures E.context_model s bc eq (build s bc eq choice ds other) cds)
