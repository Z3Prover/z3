module Z3.Semantics.Instantiation

open Z3.Ast.Syntax
open FStar.List.Tot
module D = Z3.Ast.Scope
module B = Z3.Semantics.Binding
module Sub = Z3.Ast.Substitution
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

let instance_scopes (left right:list sort) (variables:list nat) (args:list expr) : prop =
  forall (n:nat{n < L.length left}).
    match Sub.argument n variables args with
    | Some e -> D.scoped right e /\ get_sort e == L.index left n
    | None -> True

val lemma_instantiate_scope (bound left right:list sort) (variables:list nat)
                                (args:list expr) (e result:expr)
  : Lemma (requires D.scoped (bound @ left) e /\
                    instance_scopes left right variables args /\
                    Sub.instantiate (L.length bound) variables args e == Some result)
          (ensures D.scoped (bound @ right) result /\ get_sort result == get_sort e)


val lemma_instantiate_args_scope (bound left right:list sort) (variables:list nat)
                                (args xs ys:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args (bound @ left) xs /\ sorts_match xs ss /\
                    instance_scopes left right variables args /\
                    Sub.instantiate_args (L.length bound) variables args xs == Some ys)
          (ensures D.scoped_args (bound @ right) ys /\ sorts_match ys ss)
