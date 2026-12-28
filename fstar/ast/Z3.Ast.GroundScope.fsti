module Z3.Ast.GroundScope

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module L = FStar.List.Tot

let rec listed (table:list expr) (e:expr) : Tot bool (decreases e) =
  L.mem e table &&
  (match e with
   | App _ args -> listed_args table args
   | _ -> true)

and listed_args (table:list expr) (args:list expr) : Tot bool (decreases args) =
  match args with
  | [] -> true
  | e :: rest -> listed table e && listed_args table rest

let application_table (table:list expr) : prop =
  forall (e:expr). L.mem e table ==>
    (App? e /\ sorts_match (App?.args e) (App?.decl e).domain)

val lemma_scoped (table:list expr) (e:expr)
  : Lemma (requires application_table table /\ listed table e)
          (ensures D.scoped [] e)


val lemma_scoped_args (table:list expr) (args:list expr)
  : Lemma (requires application_table table /\ listed_args table args)
          (ensures D.scoped_args [] args)
