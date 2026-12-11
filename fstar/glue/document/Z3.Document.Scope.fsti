module Z3.Document.Scope

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module G = Z3.Ast.GroundScope
module S = Z3.Document.Syntax
module L = FStar.List.Tot

val lemma_ground_member (table:list expr) (e:expr)
  : Lemma (requires S.ground_exprs table /\ L.mem e table)
          (ensures App? e /\ sorts_match (App?.args e) (App?.decl e).domain)


val lemma_ground_application_table (table:list expr)
  : Lemma (requires S.ground_exprs table)
          (ensures G.application_table table)

val lemma_ground_term (table:list expr) (e:expr)
  : Lemma (requires S.ground_exprs table /\ G.listed table e)
          (ensures D.scoped [] e)
