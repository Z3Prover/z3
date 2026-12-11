module Z3.Quantifier.Nnf

open Z3.Ast.Syntax

let dual (kind:quantifier_kind) : quantifier_kind =
  match kind with Forall_k -> Exists_k | Exists_k -> Forall_k | Lambda_k -> Lambda_k
