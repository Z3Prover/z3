module Z3.Definition.Syntax

open Z3.Ast.Syntax
open FStar.List.Tot
module L = FStar.List.Tot
module Scope = Z3.Ast.Scope
module Binding = Z3.Ast.Binding
module Substitution = Z3.Ast.Substitution

let rec lemma_fresh_expansion (fuel:nat) (defs:list definition) (e:expr)
  : Lemma (requires fresh defs e)
          (ensures expand fuel defs e == Some e)
          (decreases e) =
  if defs = [] then ()
  else match e with
  | Var _ _ -> ()
  | App _ args -> lemma_fresh_args_expansion fuel defs args
  | Quantifier _ _ _ b -> lemma_fresh_expansion fuel defs b

and lemma_fresh_args_expansion (fuel:nat) (defs:list definition) (args:list expr)
  : Lemma (requires fresh_args defs args)
          (ensures expand_args fuel defs args == Some args)
          (decreases args) =
  match args with
  | [] -> ()
  | a :: rest ->
    lemma_fresh_expansion fuel defs a;
    lemma_fresh_args_expansion fuel defs rest

let rec lemma_expand_list_using (transform:expander) (fuel:nat) (defs:list definition) (args:list expr)
  : Lemma (ensures Z3.Proof.Index.opt_map (transform fuel defs) args == expand_args fuel defs args)
          (decreases args) =
  match args with
  | [] -> ()
  | _ :: rest -> lemma_expand_list_using transform fuel defs rest

(* Assertion lists grow with the input, so this uses the tail-recursive opt_map. *)
