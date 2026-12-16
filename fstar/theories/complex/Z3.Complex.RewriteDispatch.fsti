module Z3.Complex.RewriteDispatch

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module S = Z3.Complex.Semantics
module X = Z3.Complex.Syntax

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10"

let check (a b:expr) : bool =
  Some? (arguments_budget 128 [a; b]) &&
  D.scoped [] a && D.scoped [] b && get_sort a = get_sort b &&
  (X.contract a = Some b || X.contract b = Some a)

val lemma_contract (m:S.interpretation) (a b:expr)
  : Lemma (requires X.contract a == Some b) (ensures S.equivalent m a b)

val lemma_check (m:S.interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures S.equivalent m a b)
