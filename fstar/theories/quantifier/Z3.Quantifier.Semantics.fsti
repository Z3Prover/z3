module Z3.Quantifier.Semantics

open Z3.Ast.Syntax
open FStar.List.Tot
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module Scope = Z3.Ast.Scope
module Binding = Z3.Ast.Binding
module SortedBinding = Z3.Semantics.Binding
module R = Z3.Proof.Clause
module SB = Z3.Ast.Substitution
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

let rec quantifier_free (e:expr) : Tot bool (decreases e) =
  match e with
  | Var _ _ -> true
  | App _ args -> quantifier_free_args args
  | Quantifier _ _ _ _ -> false

and quantifier_free_args (args:list expr) : Tot bool (decreases args) =
  match args with [] -> true | e :: rest -> quantifier_free e && quantifier_free_args rest

(* Standard universal truth semantics, over sort-indexed assignments.
   Unlike elimination alone, this also supports universal introduction.
   This constrains the operator independently of any proof certificate.
   Typed-root G2: the bodies are GHOST functions, exactly the argument type
   of V.interpretation's quantification (V.evaluate_body is ghost). This is
   R1's `forall_case` shape (Z3.Semantics.Model), which every root model satisfies
   (Z3.Document.Soundness derives it; it is never assumed there). The body
   type is NAMED, so that every statement (here and in a model derivation)
   quantifies over one type. *)
type ghost_body (base:sort -> Type0) (s:S.checked_schema) (bound:list sort) =
  V.arguments base (S.signature s) (L.rev bound) -> GTot (V.value base (S.signature s) bool_sort)

(* One binder list and one body: Z3.Semantics.Model.forall_case, read through the
   Sorted Boolean carrier. Named, so that the model statement below is
   matched (and derived) one case at a time. *)
let forall_case (#base:sort -> Type0) (s:S.checked_schema)
                (bc:S.boolean_carrier base)
                (other:V.interpretation base (S.signature s))
                (bound:list sort) (body:ghost_body base s bound) : prop =
  T.truth_value s bc (other.quantification Forall_k bound bool_sort body) <==>
  (forall (vs:V.arguments base (S.signature s) (L.rev bound)).
     T.truth_value s bc (body vs))

let forall_model (#base:sort -> Type0) (s:S.checked_schema)
                 (bc:S.boolean_carrier base)
                 (other:V.interpretation base (S.signature s)) : prop =
  forall (bound:list sort) (body:ghost_body base s bound). forall_case s bc other bound body

val lemma_forall_truth (#base:sort -> Type0) (s:S.checked_schema)
                       (bc:S.boolean_carrier base) (eq:T.scalar_model base)
                       (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (bound:list sort) (body:expr)
  : Lemma (requires forall_model s bc other /\
                    Scope.scoped (L.rev bound @ scope) body /\ get_sort body == bool_sort)
          (ensures
            T.truth_at s bc eq other scope rho (Quantifier Forall_k bound bool_sort body) <==>
            (forall (vs:V.arguments base (S.signature s) (L.rev bound)).
               T.truth_at s bc eq other (L.rev bound @ scope)
                 (V.extend (S.signature s) scope (L.rev bound) vs rho) body))

let rec append_arguments (#base:sort -> Type0) (sigma:V.signature) (xs ys:list sort)
                         (vs:V.arguments base sigma xs) (ws:V.arguments base sigma ys)
  : Tot (V.arguments base sigma (xs @ ys)) (decreases xs) =
  match xs, vs with
  | [], [] -> ws
  | _ :: rest, v :: tail -> v :: append_arguments sigma rest ys tail ws
  | _, _ -> FStar.Pervasives.false_elim ()

let rec split_arguments (#base:sort -> Type0) (sigma:V.signature) (xs ys:list sort)
                        (vs:V.arguments base sigma (xs @ ys))
  : Tot (p:(V.arguments base sigma xs & V.arguments base sigma ys){
           append_arguments sigma xs ys (fst p) (snd p) == vs})
        (decreases xs) =
  match xs, vs with
  | [], _ -> [], vs
  | _ :: rest, v :: tail ->
    let left, right = split_arguments sigma rest ys tail in
    v :: left, right
  | _, _ -> FStar.Pervasives.false_elim ()

val lemma_extend_append (#base:sort -> Type0) (sigma:V.signature)
                            (scope xs ys:list sort)
                            (vs:V.arguments base sigma xs) (ws:V.arguments base sigma ys)
                            (rho:V.environment base sigma scope)
                            (n:nat{n < L.length ((xs @ ys) @ scope)})
  : Lemma (ensures
            (let _ = LP.append_assoc xs ys scope in
             V.extend sigma scope (xs @ ys) (append_arguments sigma xs ys vs ws) rho n ==
             V.extend sigma (ys @ scope) xs vs (V.extend sigma scope ys ws rho) n))


val lemma_extend_environments (#base:sort -> Type0) (sigma:V.signature)
                                 (scope bound:list sort) (vs:V.arguments base sigma bound)
                                 (rho eta:V.environment base sigma scope)
                                 (n:nat{n < L.length (bound @ scope)})
  : Lemma (requires forall (j:nat{j < L.length scope}). rho j == eta j)
          (ensures V.extend sigma scope bound vs rho n ==
                   V.extend sigma scope bound vs eta n)


val lemma_free_environments (#base:sort -> Type0) (sigma:V.signature)
                               (i:V.interpretation base sigma) (scope:list sort)
                               (rho eta:V.environment base sigma scope) (e:expr)
  : Lemma (requires Scope.scoped scope e /\
                    (forall (n:nat{n < L.length scope}). rho n == eta n))
          (ensures V.evaluate sigma i scope rho e == V.evaluate sigma i scope eta e)


val lemma_free_args_environments (#base:sort -> Type0) (sigma:V.signature)
                                (i:V.interpretation base sigma) (scope:list sort)
                                (rho eta:V.environment base sigma scope)
                                (args:list expr) (ss:list sort)
  : Lemma (requires Scope.scoped_args scope args /\ sorts_match args ss /\
                    (forall (n:nat{n < L.length scope}). rho n == eta n))
          (ensures V.evaluate_args sigma i scope rho args ss ==
                   V.evaluate_args sigma i scope eta args ss)


let flatten (a b:expr) : bool =
  match a, b with
  | Quantifier Forall_k outer t (Quantifier Forall_k inner u body),
    Quantifier Forall_k combined v body' ->
    t = bool_sort && u = bool_sort && v = bool_sort &&
    get_sort body = bool_sort && combined = outer @ inner &&
    body = body'
  | _, _ -> false

let check_flatten (formula:expr) : bool =
  Scope.scoped [] formula &&
  (match formula with
   | App f [a; b] -> f = R.eq_decl bool_sort && (flatten a b || flatten b a)
   | _ -> false)

val lemma_flatten (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (a b:expr)
  : Lemma (requires forall_model s bc other /\ Scope.scoped [] a /\ Scope.scoped [] b /\ flatten a b)
          (ensures T.evaluate s bc eq other a == T.evaluate s bc eq other b)

val lemma_check_flatten (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (formula:expr)
  : Lemma (requires forall_model s bc other /\ check_flatten formula)
          (ensures T.truth s bc eq other formula)

let elimination_case (#base:sort -> Type0) (s:S.checked_schema)
                     (bc:S.boolean_carrier base)
                     (other:V.interpretation base (S.signature s))
                     (bound:list sort) (body:ghost_body base s bound)
                     (vs:V.arguments base (S.signature s) (L.rev bound)) : prop =
  T.truth_value s bc (other.quantification Forall_k bound bool_sort body) ==>
  T.truth_value s bc (body vs)

let forall_elimination_model (#base:sort -> Type0) (s:S.checked_schema)
                             (bc:S.boolean_carrier base)
                             (other:V.interpretation base (S.signature s)) : prop =
  forall (bound:list sort) (body:ghost_body base s bound)
         (vs:V.arguments base (S.signature s) (L.rev bound)).
    elimination_case s bc other bound body vs

let rec binding_indices (start:nat) (args:list expr) : Tot (list nat) (decreases args) =
  match args with
  | [] -> []
  | _ :: rest -> start :: binding_indices (start + 1) rest

let check (args:list expr) (formula:expr) : bool =
  match formula with
  | App f [App n [Quantifier Forall_k bs t body]; inst] ->
    Scope.scoped [] formula &&
    f = R.or_decl [App n [Quantifier Forall_k bs t body]; inst] &&
    n = R.not_decl && t = bool_sort &&
    Scope.scoped_args [] args && sorts_match (L.rev args) (L.rev bs) &&
    ((quantifier_free body && SB.substitute (L.rev args) body = Some inst) ||
     SB.instantiate 0 (binding_indices 0 (L.rev args)) (L.rev args) body = Some inst)
  | _ -> false

val lemma_forall_elimination (#base:sort -> Type0) (s:S.checked_schema)
                             (bc:S.boolean_carrier base)
                             (other:V.interpretation base (S.signature s))
                             (bound:list sort)
                             (body:ghost_body base s bound)
                             (vs:V.arguments base (S.signature s) (L.rev bound))
  : Lemma (requires forall_elimination_model s bc other)
          (ensures T.truth_value s bc (other.quantification Forall_k bound bool_sort body) ==>
                   T.truth_value s bc (body vs))

val lemma_lookup (#base:sort -> Type0) (sigma:V.signature)
                     (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                     (args:list expr) (ss:list sort)
                     (n:nat{n < L.length ss /\ n < L.length (ss @ [])})
                     (t:sort) (term:expr)
  : Lemma (requires Scope.scoped_args [] args /\ sorts_match args ss /\ Scope.scoped [] term /\
                    SB.arguments args n t == Some term)
          (ensures V.extend sigma [] ss (V.evaluate_args sigma i [] rho args ss) rho n ==
                   V.evaluate sigma i [] rho term)


val lemma_substitute (#base:sort -> Type0) (sigma:V.signature)
                         (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                         (args:list expr) (ss:list sort) (body result:expr)
  : Lemma (requires Scope.scoped_args [] args /\ sorts_match args ss /\
                    Scope.scoped (ss @ []) body /\ Scope.scoped [] result /\
                    SB.substitute args body == Some result)
          (ensures V.evaluate sigma i (ss @ [])
                     (V.extend sigma [] ss (V.evaluate_args sigma i [] rho args ss) rho) body ==
                   V.evaluate sigma i [] rho result)

val lemma_substitute_args (#base:sort -> Type0) (sigma:V.signature)
                              (i:V.interpretation base sigma) (rho:V.environment base sigma [])
                              (args:list expr) (ss:list sort) (xs ys:list expr) (domain:list sort)
  : Lemma (requires Scope.scoped_args [] args /\ sorts_match args ss /\
                    Scope.scoped_args (ss @ []) xs /\ Scope.scoped_args [] ys /\
                    sorts_match xs domain /\ sorts_match ys domain /\ quantifier_free_args xs /\
                    SB.apply_args (SB.arguments args) xs == Some ys)
          (ensures V.evaluate_args sigma i (ss @ [])
                     (V.extend sigma [] ss (V.evaluate_args sigma i [] rho args ss) rho) xs domain ==
                   V.evaluate_args sigma i [] rho ys domain)


val lemma_closed_argument (variables:list nat) (args:list expr) (n:nat) (term:expr)
  : Lemma (requires Scope.scoped_args [] args /\ SB.argument n variables args == Some term)
          (ensures Scope.scoped [] term /\ L.mem term args)


let closed_values (#base:sort -> Type0) (sigma:V.signature)
                  (i:V.interpretation base sigma)
                  (empty:V.environment base sigma []) (args:list expr) : prop =
  forall (term:expr{Scope.scoped [] term}). L.mem term args ==>
    (forall (scope:list sort). Scope.scoped scope term) /\
    (forall (amount cutoff:nat). Binding.lift amount cutoff term == term) /\
    (forall (scope:list sort) (rho:V.environment base sigma scope).
      Scope.scoped scope term ==>
      V.evaluate sigma i scope rho term == V.evaluate sigma i [] empty term)

let instance_environments (#base:sort -> Type0) (sigma:V.signature)
                          (i:V.interpretation base sigma)
                          (scope ss:list sort) (variables:list nat) (args:list expr)
                          (rho:V.environment base sigma (scope @ ss))
                          (eta:V.environment base sigma scope)
                          (empty:V.environment base sigma []) : prop =
  forall (n:nat{n < L.length (scope @ ss)}).
    (n < L.length scope ==> rho n == eta n) /\
    (n >= L.length scope ==>
      (forall (term:expr{Scope.scoped [] term}).
        SB.argument (n - L.length scope) variables args == Some term ==>
        rho n == V.evaluate sigma i [] empty term))

val lemma_instance_extend (#base:sort -> Type0) (sigma:V.signature)
                              (i:V.interpretation base sigma)
                              (scope ss bound:list sort) (vs:V.arguments base sigma bound)
                              (variables:list nat) (args:list expr)
                              (rho:V.environment base sigma (scope @ ss))
                              (eta:V.environment base sigma scope)
                              (empty:V.environment base sigma [])
  : Lemma (requires instance_environments sigma i scope ss variables args rho eta empty)
          (ensures
            (let _ = LP.append_assoc bound scope ss in
             instance_environments sigma i (bound @ scope) ss variables args
               (V.extend sigma (scope @ ss) bound vs rho)
               (V.extend sigma scope bound vs eta) empty))


val lemma_instantiate (#base:sort -> Type0) (sigma:V.signature)
                          (i:V.interpretation base sigma)
                          (scope ss:list sort) (variables:list nat) (args:list expr)
                          (rho:V.environment base sigma (scope @ ss))
                          (eta:V.environment base sigma scope)
                          (empty:V.environment base sigma []) (body result:expr)
  : Lemma (requires Scope.scoped_args [] args /\ closed_values sigma i empty args /\
                    instance_environments sigma i scope ss variables args rho eta empty /\
                    Scope.scoped (scope @ ss) body /\ Scope.scoped scope result /\
                    SB.instantiate (L.length scope) variables args body == Some result)
          (ensures V.evaluate sigma i (scope @ ss) rho body ==
                   V.evaluate sigma i scope eta result)


val lemma_instantiate_args (#base:sort -> Type0) (sigma:V.signature)
                           (i:V.interpretation base sigma)
                           (scope ss:list sort) (variables:list nat) (args:list expr)
                           (rho:V.environment base sigma (scope @ ss))
                           (eta:V.environment base sigma scope)
                           (empty:V.environment base sigma [])
                           (xs ys:list expr) (domain:list sort)
  : Lemma (requires Scope.scoped_args [] args /\ closed_values sigma i empty args /\
                    instance_environments sigma i scope ss variables args rho eta empty /\
                    Scope.scoped_args (scope @ ss) xs /\ Scope.scoped_args scope ys /\
                    sorts_match xs domain /\ sorts_match ys domain /\
                    SB.instantiate_args (L.length scope) variables args xs == Some ys)
          (ensures V.evaluate_args sigma i (scope @ ss) rho xs domain ==
                   V.evaluate_args sigma i scope eta ys domain)


val lemma_instance_lookup (#base:sort -> Type0) (sigma:V.signature)
                              (i:V.interpretation base sigma)
                              (rho:V.environment base sigma []) (args:list expr) (ss:list sort)
                              (start:nat) (n:nat{n < L.length ss /\ n < L.length (ss @ [])})
                              (term:expr)
  : Lemma (requires Scope.scoped_args [] args /\ sorts_match args ss /\ Scope.scoped [] term /\
                    SB.argument (start + n) (binding_indices start args) args == Some term)
          (ensures V.extend sigma [] ss (V.evaluate_args sigma i [] rho args ss) rho n ==
                   V.evaluate sigma i [] rho term)


val lemma_index_append (scope tail:list sort) (n:nat{n < L.length scope})
  : Lemma (L.index (scope @ tail) n == L.index scope n)

val lemma_closed_syntax (scope tail:list sort) (amount cutoff:nat) (e:expr)
  : Lemma (requires Scope.scoped scope e)
          (ensures Scope.scoped (scope @ tail) e /\
                   Binding.lift amount (L.length scope + cutoff) e == e /\
                   SB.instantiate (L.length scope + cutoff) [] [] e == Some e)


val lemma_closed_args_syntax (scope tail:list sort) (amount cutoff:nat) (args:list expr)
  : Lemma (requires Scope.scoped_args scope args)
          (ensures Scope.scoped_args (scope @ tail) args /\
                   Binding.lift_args amount (L.length scope + cutoff) args == args /\
                   SB.instantiate_args (L.length scope + cutoff) [] [] args == Some args)


val lemma_closed_values (#base:sort -> Type0) (sigma:V.signature)
                        (i:V.interpretation base sigma)
                        (empty:V.environment base sigma []) (args:list expr)
  : Lemma (closed_values sigma i empty args)

val lemma_check_parts (args:list expr) (f n:func_decl) (bs:list sort) (t:sort) (body inst:expr)
  : Lemma (requires check args (App f [App n [Quantifier Forall_k bs t body]; inst]))
          (ensures Scope.scoped [] (App f [App n [Quantifier Forall_k bs t body]; inst]) /\
                   Scope.scoped [] (App n [Quantifier Forall_k bs t body]) /\
                   Scope.scoped (L.rev bs @ []) body /\ Scope.scoped [] inst /\ t == bool_sort /\
                   T.classify f == T.Nary Z3.Bool.TruthTable.Or /\ T.classify n == T.Negation /\
                   Scope.scoped_args [] args /\ sorts_match (L.rev args) (L.rev bs) /\
                   ((quantifier_free body && SB.substitute (L.rev args) body = Some inst) ||
                    SB.instantiate 0 (binding_indices 0 (L.rev args)) (L.rev args) body = Some inst))

val lemma_or_pair (v:expr -> GTot bool) (a b:expr)
  : Lemma (Z3.Bool.TruthTable.geval_args v Z3.Bool.TruthTable.Or (L.map Z3.Bool.TruthTable.Atom [a; b]) ==
           (v a || v b))

val lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (args:list expr) (formula:expr)
  : Lemma (requires forall_elimination_model s bc other /\ check args formula)
          (ensures T.truth s bc eq other formula)
