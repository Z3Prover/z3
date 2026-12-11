module Z3.Ast.GroundScope

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module L = FStar.List.Tot

let rec lemma_scoped (table:list expr) (e:expr)
  : Lemma (requires application_table table /\ listed table e)
          (ensures D.scoped [] e)
          (decreases e) =
  match e with
  | App _ args -> lemma_scoped_args table args
  | _ -> ()

and lemma_scoped_args (table:list expr) (args:list expr)
  : Lemma (requires application_table table /\ listed_args table args)
          (ensures D.scoped_args [] args)
          (decreases args) =
  match args with
  | [] -> ()
  | e :: rest ->
    lemma_scoped table e;
    lemma_scoped_args table rest
