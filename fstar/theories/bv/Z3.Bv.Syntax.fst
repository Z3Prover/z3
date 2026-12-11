module Z3.Bv.Syntax

#set-options "--smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open FStar.List.Tot
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module U = FStar.UInt
module R = Z3.Proof.Clause
module BS = Z3.Bool.Syntax
module T = Z3.Ast.Tags
module X = Z3.Bool.Rewrite
module C = Z3.Ast.Operators

(* Transport tags and executable bit-vector recognizers. *)
