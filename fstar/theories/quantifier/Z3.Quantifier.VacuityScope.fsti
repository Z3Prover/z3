module Z3.Quantifier.VacuityScope

open Z3.Ast.Syntax
open FStar.List.Tot
module D = Z3.Ast.Scope
module V = Z3.Quantifier.Vacuity
module B = Z3.Ast.Binding
module Sub = Z3.Ast.Substitution
module DV = Z3.Datatype.Value
module SB = Z3.Semantics.Binding
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

let lower_index (cutoff n:nat) : nat =
  if n <= cutoff then n else n - 1

let lower_substitution (cutoff:nat) : Sub.substitution =
  fun n s -> if n = cutoff then None else Some (Var (lower_index cutoff n) s)

let matches_lower (cutoff:nat) (theta:Sub.substitution) : prop =
  forall (n:nat) (s:sort). theta n s == lower_substitution cutoff n s

val lemma_under_lower (cutoff count:nat) (theta:Sub.substitution)
  : Lemma (requires matches_lower cutoff theta)
          (ensures matches_lower (cutoff + count) (Sub.under count theta))

val lemma_lower_apply (cutoff:nat) (theta:Sub.substitution) (e:expr)
  : Lemma (requires matches_lower cutoff theta)
          (ensures Sub.apply theta e == V.lower cutoff e)


val lemma_lower_apply_args (cutoff:nat) (theta:Sub.substitution) (args:list expr)
  : Lemma (requires matches_lower cutoff theta)
          (ensures Sub.apply_args theta args == V.lower_args cutoff args)


let lower_scopes (cutoff:nat) (left right:list sort) : prop =
  forall (n:nat{n < L.length left /\ n <> cutoff}).
    D.scoped right (Var (lower_index cutoff n) (L.index left n))

val lemma_lower_erased_scopes (n:nat) (scope:list sort)
  : Lemma (requires n < L.length scope)
          (ensures lower_scopes n scope (V.erase n scope))

val lemma_lower_scope_extend (cutoff:nat) (left right bound:list sort)
                                 (n:nat{n < L.length (bound @ left) /\
                                        n <> cutoff + L.length bound})
  : Lemma (requires lower_scopes cutoff left right)
          (ensures D.scoped (bound @ right)
                     (Var (lower_index (cutoff + L.length bound) n)
                          (L.index (bound @ left) n)))


val lemma_lower_scope (cutoff:nat) (left right:list sort) (e result:expr)
  : Lemma (requires D.scoped left e /\ lower_scopes cutoff left right /\
                    V.lower cutoff e == Some result)
          (ensures D.scoped right result /\ get_sort result == get_sort e)


val lemma_lower_args_scope (cutoff:nat) (left right:list sort)
                           (args results:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args left args /\ sorts_match args ss /\
                    lower_scopes cutoff left right /\ V.lower_args cutoff args == Some results)
          (ensures D.scoped_args right results /\ sorts_match results ss)


val lemma_lower_erased_scope (n:nat) (scope:list sort) (e result:expr)
  : Lemma (requires n < L.length scope /\ D.scoped scope e /\ V.lower n e == Some result)
          (ensures D.scoped (V.erase n scope) result /\ get_sort result == get_sort e)

val lemma_lower_evaluate (#base:sort -> Type0) (sigma:DV.signature)
                         (i:DV.interpretation base sigma) (cutoff:nat) (left right:list sort)
                         (rho:DV.environment base sigma left) (eta:DV.environment base sigma right)
                         (e result:expr)
  : Lemma (requires D.scoped left e /\ lower_scopes cutoff left right /\
                    SB.substitution_environments sigma i (lower_substitution cutoff) left right rho eta /\
                    V.lower cutoff e == Some result)
          (ensures D.scoped right result /\ get_sort e == get_sort result /\
                   DV.evaluate sigma i left rho e == DV.evaluate sigma i right eta result)

val lemma_erase_append (#a:Type) (n:nat) (prefix suffix:list a)
  : Lemma (requires n < L.length prefix)
          (ensures V.erase n (prefix @ suffix) == V.erase n prefix @ suffix)


val lemma_remove_scope (n:nat) (scope:list sort) (e result:expr)
  : Lemma (requires D.scoped scope e /\ V.remove n e == Some result)
          (ensures D.scoped scope result /\ get_sort result == get_sort e)

val lemma_first_removal_scope (remaining n:nat) (scope:list sort) (e result:expr)
  : Lemma (requires D.scoped scope e /\ V.first_removal remaining n e == Some result)
          (ensures D.scoped scope result /\ get_sort result == get_sort e)


val lemma_step_scope (scope:list sort) (e result:expr)
  : Lemma (requires D.scoped scope e /\ V.step e == Some result)
          (ensures D.scoped scope result /\ get_sort result == get_sort e)

let rec erase_arguments (#base:sort -> Type0) (sigma:DV.signature) (n:nat)
                        (ss:list sort) (vs:DV.arguments base sigma ss)
  : Tot (DV.arguments base sigma (V.erase n ss)) (decreases ss) =
  match ss, vs with
  | [], [] -> []
  | _ :: rest, v :: tail ->
    if n = 0 then tail else v :: erase_arguments sigma (n - 1) rest tail
  | _, _ -> FStar.Pervasives.false_elim ()

let rec insert_argument (#base:sort -> Type0) (sigma:DV.signature) (ss:list sort)
                        (n:nat{n < L.length ss}) (v:DV.value base sigma (L.index ss n))
                        (vs:DV.arguments base sigma (V.erase n ss))
  : Tot (DV.arguments base sigma ss) (decreases ss) =
  match ss with
  | [] -> FStar.Pervasives.false_elim ()
  | _ :: rest ->
    if n = 0 then v :: vs
    else match vs with
    | x :: tail -> x :: insert_argument sigma rest (n - 1) v tail
    | [] -> FStar.Pervasives.false_elim ()

val lemma_erase_insert_arguments (#base:sort -> Type0) (sigma:DV.signature)
                                     (ss:list sort) (n:nat{n < L.length ss})
                                     (v:DV.value base sigma (L.index ss n))
                                     (vs:DV.arguments base sigma (V.erase n ss))
  : Lemma (ensures erase_arguments sigma n ss (insert_argument sigma ss n v vs) == vs)


val lemma_extended_erasure_at (#base:sort -> Type0) (sigma:DV.signature)
                                  (scope bound:list sort) (vs:DV.arguments base sigma bound)
                                  (rho:DV.environment base sigma scope)
                                  (n:nat{n < L.length bound})
                                  (j:nat{j < L.length (bound @ scope) /\ j <> n})
  : Lemma (ensures (LP.append_length bound scope;
      V.lemma_erase_length n bound; LP.append_length (V.erase n bound) scope;
      (DV.extend sigma scope bound vs rho j <: DV.tree base) ==
      (DV.extend sigma scope (V.erase n bound) (erase_arguments sigma n bound vs) rho
         (lower_index n j) <: DV.tree base)))


val lemma_lower_bound_evaluate (#base:sort -> Type0) (sigma:DV.signature)
                               (i:DV.interpretation base sigma) (scope bound:list sort)
                               (vs:DV.arguments base sigma bound)
                               (rho:DV.environment base sigma scope)
                               (n:nat{n < L.length bound}) (body result:expr)
  : Lemma (requires D.scoped (bound @ scope) body /\ V.lower n body == Some result)
          (ensures D.scoped (V.erase n bound @ scope) result /\
                   get_sort result == get_sort body /\
                   DV.evaluate sigma i (bound @ scope) (DV.extend sigma scope bound vs rho) body ==
                   DV.evaluate sigma i (V.erase n bound @ scope)
                     (DV.extend sigma scope (V.erase n bound) (erase_arguments sigma n bound vs) rho) result)
