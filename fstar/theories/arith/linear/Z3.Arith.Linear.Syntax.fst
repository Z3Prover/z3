module Z3.Arith.Linear.Syntax

#set-options "--smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Clause
open FStar.List.Tot
module P = Z3.Arith.Linear.Semantics

let lemma_linearize_application (fuel:pos) (f:func_decl) (args:list expr) (op:operation)
  : Lemma (requires numeric_sort f.range /\ numeral (App f args) == None /\
                    operation_of f args == Some op)
          (ensures linearize fuel (App f args) ==
                   (match linearize_args (fuel - 1) args with
                    | None -> None
                    | Some ps -> combine op ps (App f args))) =
  match linearize_args (fuel - 1) args with
  | None -> ()
  | Some _ -> ()
