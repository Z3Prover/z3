module Z3.Definition.RecognitionScope

open Z3.Ast.Syntax
module Def = Z3.Definition.Recognition
module A = Z3.Array.Syntax
module AS = Z3.Array.Syntax
module Bool = Z3.Bool.Rewrite
module L = FStar.List.Tot

include Z3.Definition.ExpansionScope

val lemma_ite_constructed (scope:list sort) (c x t y u:expr) (d:Def.definition)
  : Lemma (requires Def.ite_definition scope c x t y u == Some d)
          (ensures constructed d)

val lemma_clause_constructed (scope:list sort) (a b:expr) (d:Def.definition)
  : Lemma (requires Def.clause_definition scope a b == Some d)
          (ensures constructed d)

val lemma_boolean_constructed (scope:list sort) (e:expr) (d:Def.definition)
  : Lemma (requires Def.boolean_definition scope e == Some d)
          (ensures constructed d)

val lemma_definition_constructed (e:expr) (d:Def.definition)
  : Lemma (requires Def.definition_of e == Some d)
          (ensures constructed d)

val lemma_paired_constructed (e:expr) (axioms:list expr) (d:Def.definition)
  : Lemma (requires Def.paired_definition e axioms == Some d)
          (ensures constructed d)


val lemma_axiom_constructed (e:expr) (branches:list expr) (d:Def.definition)
  : Lemma (requires Def.axiom_definition e branches == Some d)
          (ensures constructed d)

val lemma_add_constructed (defs:list Def.definition) (d:Def.definition) (result:list Def.definition)
  : Lemma (requires constructed_definitions defs /\ constructed d /\
                    Def.add_definition defs d == Some result)
          (ensures constructed_definitions result)
