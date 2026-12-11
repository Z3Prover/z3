module Z3.Semantics.Binding

open Z3.Ast.Syntax
open FStar.List.Tot
module V = Z3.Datatype.Value
module D = Z3.Ast.Scope
module B = Z3.Ast.Binding
module Sub = Z3.Ast.Substitution
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

let lift_index (amount cutoff n:nat) : nat =
  if n < cutoff then n else n + amount

let lift_scopes (amount cutoff:nat) (left right:list sort) : prop =
  forall (n:nat{n < L.length left}).
    D.scoped right (Var (lift_index amount cutoff n) (L.index left n))

val lemma_lift_scope_extend (amount cutoff:nat) (left right bound:list sort)
                               (n:nat{n < L.length (bound @ left)})
  : Lemma (requires lift_scopes amount cutoff left right)
          (ensures D.scoped (bound @ right)
                     (Var (lift_index amount (cutoff + L.length bound) n)
                          (L.index (bound @ left) n)))


val lemma_lift_scope (amount cutoff:nat) (left right:list sort) (e:expr)
  : Lemma (requires D.scoped left e /\ lift_scopes amount cutoff left right)
          (ensures D.scoped right (B.lift amount cutoff e) /\
                   get_sort (B.lift amount cutoff e) == get_sort e)


val lemma_lift_args_scope (amount cutoff:nat) (left right:list sort) (args:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args left args /\ sorts_match args ss /\
                    lift_scopes amount cutoff left right)
          (ensures D.scoped_args right (B.lift_args amount cutoff args) /\
                   sorts_match (B.lift_args amount cutoff args) ss)


val lemma_extend_scope (bound scope:list sort) (n:nat{n < L.length scope})
  : Lemma (ensures D.scoped (bound @ scope)
                     (Var (n + L.length bound) (L.index scope n)))


val lemma_lift_under_scope (bound scope:list sort) (e:expr)
  : Lemma (requires D.scoped scope e)
          (ensures D.scoped (bound @ scope) (B.lift (L.length bound) 0 e) /\
                   get_sort (B.lift (L.length bound) 0 e) == get_sort e)

let substitution_scopes (theta:Sub.substitution) (left right:list sort) : prop =
  forall (n:nat{n < L.length left}).
    match theta n (L.index left n) with
    | Some e -> D.scoped right e /\ get_sort e == L.index left n
    | None -> True

val lemma_scope_index (prefix suffix:list sort) (n:nat{n < L.length (prefix @ suffix)})
  : Lemma (ensures
      (if n < L.length prefix
       then L.index (prefix @ suffix) n == L.index prefix n
       else L.index (prefix @ suffix) n == L.index suffix (n - L.length prefix)))


val lemma_under_substitution_scopes (theta:Sub.substitution) (bound left right:list sort)
  : Lemma (requires substitution_scopes theta left right)
          (ensures substitution_scopes (Sub.under (L.length bound) theta)
                     (bound @ left) (bound @ right))

val lemma_apply_scope (theta:Sub.substitution) (left right:list sort) (e result:expr)
  : Lemma (requires D.scoped left e /\ substitution_scopes theta left right /\
                    Sub.apply theta e == Some result)
          (ensures D.scoped right result /\ get_sort result == get_sort e)


val lemma_apply_args_scope (theta:Sub.substitution) (left right:list sort)
                           (args results:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args left args /\ sorts_match args ss /\
                    substitution_scopes theta left right /\
                    Sub.apply_args theta args == Some results)
          (ensures D.scoped_args right results /\ sorts_match results ss)


let lift_environments (#base:sort -> Type0) (sigma:V.signature)
                      (amount cutoff:nat) (left right:list sort)
                      (rho:V.environment base sigma left) (eta:V.environment base sigma right) : prop =
  forall (n:nat{n < L.length left}).
    let j = lift_index amount cutoff n in
    if j < L.length right
    then L.index left n == L.index right j /\ rho n == eta j
    else False

val lemma_extend_tail_index (#base:sort -> Type0) (sigma:V.signature)
                               (bound scope:list sort) (vs:V.arguments base sigma bound)
                               (rho:V.environment base sigma scope) (n:nat{n < L.length scope})
  : Lemma (ensures
            (let j = n + L.length bound in
             if j < L.length (bound @ scope)
             then D.scoped (bound @ scope) (Var j (L.index scope n)) /\
                  V.extend sigma scope bound vs rho j == rho n
             else False))


val lemma_lift_under_environments (#base:sort -> Type0) (sigma:V.signature)
                                  (bound scope:list sort) (vs:V.arguments base sigma bound)
                                  (rho:V.environment base sigma scope)
  : Lemma (lift_environments sigma (L.length bound) 0 scope (bound @ scope)
             rho (V.extend sigma scope bound vs rho))

val lemma_lift_extend_index (#base:sort -> Type0) (sigma:V.signature)
                               (amount cutoff:nat) (left right bound:list sort)
                               (rho:V.environment base sigma left) (eta:V.environment base sigma right)
                               (vs:V.arguments base sigma bound)
                               (n:nat{n < L.length (bound @ left)})
  : Lemma (requires lift_environments sigma amount cutoff left right rho eta)
          (ensures
            (let j = lift_index amount (cutoff + L.length bound) n in
             if j < L.length (bound @ right)
             then L.index (bound @ left) n == L.index (bound @ right) j /\
                  V.extend sigma left bound vs rho n == V.extend sigma right bound vs eta j
             else False))


val lemma_lift (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                   (amount cutoff:nat) (left right:list sort)
                   (rho:V.environment base sigma left) (eta:V.environment base sigma right)
                   (e:expr)
  : Lemma (requires D.scoped left e /\ D.scoped right (B.lift amount cutoff e) /\
                    lift_environments sigma amount cutoff left right rho eta)
          (ensures V.evaluate sigma i left rho e ==
                   V.evaluate sigma i right eta (B.lift amount cutoff e))


val lemma_lift_args (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                    (amount cutoff:nat) (left right:list sort)
                    (rho:V.environment base sigma left) (eta:V.environment base sigma right)
                    (args:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args left args /\ D.scoped_args right (B.lift_args amount cutoff args) /\
                    sorts_match args ss /\ sorts_match (B.lift_args amount cutoff args) ss /\
                    lift_environments sigma amount cutoff left right rho eta)
          (ensures V.evaluate_args sigma i left rho args ss ==
                   V.evaluate_args sigma i right eta (B.lift_args amount cutoff args) ss)


val lemma_lift_under (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                     (bound scope:list sort) (vs:V.arguments base sigma bound)
                     (rho:V.environment base sigma scope) (e:expr)
  : Lemma (requires D.scoped scope e)
          (ensures D.scoped (bound @ scope) (B.lift (L.length bound) 0 e) /\
                   get_sort (B.lift (L.length bound) 0 e) == get_sort e /\
                   V.evaluate sigma i scope rho e ==
                   V.evaluate sigma i (bound @ scope) (V.extend sigma scope bound vs rho)
                     (B.lift (L.length bound) 0 e))

let substitution_environments (#base:sort -> Type0) (sigma:V.signature)
                              (i:V.interpretation base sigma) (theta:Sub.substitution)
                              (left right:list sort)
                              (rho:V.environment base sigma left)
                              (eta:V.environment base sigma right) : prop =
  forall (n:nat{n < L.length left}).
    match theta n (L.index left n) with
    | Some e ->
      D.scoped right e /\ get_sort e == L.index left n /\
      rho n == V.evaluate sigma i right eta e
    | None -> True

val lemma_extend_prefix_equal (#base:sort -> Type0) (sigma:V.signature)
                                  (bound left right:list sort)
                                  (vs:V.arguments base sigma bound)
                                  (rho:V.environment base sigma left)
                                  (eta:V.environment base sigma right)
                                  (n:nat{n < L.length bound})
  : Lemma (V.extend sigma left bound vs rho n == V.extend sigma right bound vs eta n)


val lemma_under_substitution_environments (#base:sort -> Type0) (sigma:V.signature)
                                         (i:V.interpretation base sigma)
                                         (theta:Sub.substitution) (bound left right:list sort)
                                         (vs:V.arguments base sigma bound)
                                         (rho:V.environment base sigma left)
                                         (eta:V.environment base sigma right)
  : Lemma (requires substitution_environments sigma i theta left right rho eta)
          (ensures substitution_environments sigma i (Sub.under (L.length bound) theta)
                     (bound @ left) (bound @ right)
                     (V.extend sigma left bound vs rho) (V.extend sigma right bound vs eta))

val lemma_apply (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                    (theta:Sub.substitution) (left right:list sort)
                    (rho:V.environment base sigma left) (eta:V.environment base sigma right)
                    (e result:expr)
  : Lemma (requires D.scoped left e /\ D.scoped right result /\
                    substitution_environments sigma i theta left right rho eta /\
                    Sub.apply theta e == Some result)
          (ensures get_sort e == get_sort result /\
                   V.evaluate sigma i left rho e == V.evaluate sigma i right eta result)


val lemma_apply_args (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                     (theta:Sub.substitution) (left right:list sort)
                     (rho:V.environment base sigma left) (eta:V.environment base sigma right)
                     (args results:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args left args /\ D.scoped_args right results /\
                    sorts_match args ss /\ sorts_match results ss /\
                    substitution_environments sigma i theta left right rho eta /\
                    Sub.apply_args theta args == Some results)
          (ensures V.evaluate_args sigma i left rho args ss ==
                   V.evaluate_args sigma i right eta results ss)


val lemma_argument_lookup (#base:sort -> Type0) (sigma:V.signature)
                              (i:V.interpretation base sigma) (scope:list sort)
                              (rho:V.environment base sigma scope) (args:list expr) (ss:list sort)
                              (n:nat{n < L.length ss})
  : Lemma (requires D.scoped_args scope args /\ sorts_match args ss)
          (ensures n < L.length args /\ D.scoped scope (L.index args n) /\
                   get_sort (L.index args n) == L.index ss n /\
                   V.extend sigma scope ss (V.evaluate_args sigma i scope rho args ss) rho n ==
                   V.evaluate sigma i scope rho (L.index args n))


val lemma_sorts_length (args:list expr) (ss:list sort)
  : Lemma (requires sorts_match args ss) (ensures L.length args == L.length ss)


val lemma_arguments_environments (#base:sort -> Type0) (sigma:V.signature)
                                 (i:V.interpretation base sigma) (scope:list sort)
                                 (rho:V.environment base sigma scope) (args:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args scope args /\ sorts_match args ss)
          (ensures substitution_environments sigma i (Sub.arguments args) (ss @ scope) scope
                     (V.extend sigma scope ss (V.evaluate_args sigma i scope rho args ss) rho) rho)

val lemma_substitution_scopes_of_environments (#base:sort -> Type0) (sigma:V.signature)
                                              (i:V.interpretation base sigma)
                                              (theta:Sub.substitution) (left right:list sort)
                                              (rho:V.environment base sigma left)
                                              (eta:V.environment base sigma right)
  : Lemma (requires substitution_environments sigma i theta left right rho eta)
          (ensures substitution_scopes theta left right)

val lemma_substitute (#base:sort -> Type0) (sigma:V.signature)
                     (i:V.interpretation base sigma) (scope:list sort)
                     (rho:V.environment base sigma scope) (args:list expr) (ss:list sort)
                     (body result:expr)
  : Lemma (requires D.scoped_args scope args /\ sorts_match args ss /\
                    D.scoped (ss @ scope) body /\ Sub.substitute args body == Some result)
          (ensures D.scoped scope result /\ get_sort body == get_sort result /\
                   V.evaluate sigma i (ss @ scope)
                     (V.extend sigma scope ss (V.evaluate_args sigma i scope rho args ss) rho) body ==
                   V.evaluate sigma i scope rho result)
