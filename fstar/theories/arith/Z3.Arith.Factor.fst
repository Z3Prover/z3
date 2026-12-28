module Z3.Arith.Factor

#set-options "--smtencoding.elim_box true --smtencoding.nl_arith_repr native --fuel 1 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Proof.Clause
module L = FStar.List.Tot
module A = Z3.Arith.Linear.Syntax
module P = Z3.Arith.Linear.Semantics
module N = Z3.Arith.Nonlinear.Lemma
module B = Z3.Bool.Rewrite
module C = Z3.Ast.Operators
