module Z3.Proof.Distinct

(* Native declarations use Z3.Ast.Tags' namespace, not the older
   basic-family decl_kind_of numbering in Z3.Bool.Semantics. *)
open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Clause
open Z3.Bool.Rewrite
open FStar.List.Tot
module L = FStar.List.Tot

let rec lemma_sorts_match_length (args:list expr) (dom:list sort)
  : Lemma (requires sorts_match args dom)
          (ensures L.length args == L.length dom)
          (decreases args) =
  match args, dom with
  | _ :: args', _ :: dom' -> lemma_sorts_match_length args' dom'
  | [], [] -> ()
  | _, _ -> FStar.Pervasives.false_elim ()

let lemma_expanded_sort (args:list expr) : Lemma (get_sort (expanded args) == bool_sort) =
  match args with [] | [_] | [_; _] -> () | _ -> ()
