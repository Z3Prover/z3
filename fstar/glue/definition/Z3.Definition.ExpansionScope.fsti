module Z3.Definition.ExpansionScope

open Z3.Ast.Syntax
open FStar.List.Tot
module D = Z3.Ast.Scope
module Def = Z3.Definition.Syntax
module Inst = Z3.Semantics.Instantiation
module Sub = Z3.Ast.Substitution
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let definition_scopes (defs:list Def.definition) : prop =
  forall (d:Def.definition) (scope:list sort) (args:list expr).
    L.mem d defs /\ D.scoped_args scope args /\ sorts_match args d.Def.symbol.domain ==>
      (exists (left:list sort).
        D.scoped left d.Def.body /\ get_sort d.Def.body == d.Def.symbol.range /\
        Inst.instance_scopes left scope d.Def.variables args)

val lemma_variable_argument (left right:list sort) (templates actual:list expr)
                                (variables:list nat) (domain:list sort)
                                (n:nat{n < L.length left}) (e:expr)
  : Lemma (requires Def.variables_of templates == Some variables /\
                    D.scoped_args left templates /\ sorts_match templates domain /\
                    D.scoped_args right actual /\ sorts_match actual domain /\
                    Sub.argument n variables actual == Some e)
          (ensures D.scoped right e /\ get_sort e == L.index left n)


val lemma_variable_instance_scopes (left right:list sort) (templates actual:list expr)
                                   (variables:list nat) (domain:list sort)
  : Lemma (requires Def.variables_of templates == Some variables /\
                    D.scoped_args left templates /\ sorts_match templates domain /\
                    D.scoped_args right actual /\ sorts_match actual domain)
          (ensures Inst.instance_scopes left right variables actual)

val lemma_constructed_instance (left right:list sort) (templates actual:list expr)
                               (f:func_decl) (body:expr) (d:Def.definition)
  : Lemma (requires Def.make_definition left (App f templates) body == Some d /\
                    D.scoped_args right actual /\ sorts_match actual d.Def.symbol.domain)
          (ensures D.scoped left d.Def.body /\ get_sort d.Def.body == d.Def.symbol.range /\
                   Inst.instance_scopes left right d.Def.variables actual)

let constructed (d:Def.definition) : prop =
  exists (origin:(list sort & list expr)).
    Def.make_definition (fst origin) (App d.Def.symbol (snd origin)) d.Def.body == Some d

val lemma_make_constructed (scope:list sort) (name body:expr) (d:Def.definition)
  : Lemma (requires Def.make_definition scope name body == Some d)
          (ensures constructed d)

let constructed_definitions (defs:list Def.definition) : prop =
  forall (d:Def.definition). L.mem d defs ==> constructed d

val lemma_constructed_scopes (defs:list Def.definition)
  : Lemma (requires constructed_definitions defs)
          (ensures definition_scopes defs)

val lemma_lookup (defs:list Def.definition) (f:func_decl) (d:Def.definition)
  : Lemma (requires Def.lookup defs f == Some d)
          (ensures L.mem d defs /\ d.Def.symbol == f)


val lemma_expand_scope (fuel:nat) (defs:list Def.definition) (scope:list sort)
                           (e result:expr)
  : Lemma (requires definition_scopes defs /\ D.scoped scope e /\
                    Def.expand fuel defs e == Some result)
          (ensures D.scoped scope result /\ get_sort result == get_sort e)


val lemma_expand_args_scope (fuel:nat) (defs:list Def.definition) (scope:list sort)
                            (args results:list expr) (ss:list sort)
  : Lemma (requires definition_scopes defs /\ D.scoped_args scope args /\
                    sorts_match args ss /\ Def.expand_args fuel defs args == Some results)
          (ensures D.scoped_args scope results /\ sorts_match results ss)
