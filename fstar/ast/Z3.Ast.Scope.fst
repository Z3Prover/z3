module Z3.Ast.Scope

open Z3.Ast.Syntax
open FStar.List.Tot
module L = FStar.List.Tot

let rec lemma_scoped_reverse_acc (scope:list sort) (args acc:list expr)
  : Lemma (requires scoped_args scope args /\ scoped_args scope acc)
          (ensures scoped_args scope (L.rev_acc args acc))
          (decreases args) =
  match args with
  | [] -> ()
  | a :: rest -> lemma_scoped_reverse_acc scope rest (a :: acc)
