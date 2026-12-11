module Z3.Proof.Congruence

open Z3.Ast.Syntax
module S = Z3.Datatype.Signature
module U = Z3.Proof.Syntax
module SP = Z3.Proof.Checker

val check_node (s:S.checked_schema) (assertions:list expr) (node:U.proof_node)
  : result:option (U.checked_fact & nat){
      result == SP.check_node_cached s assertions node}
