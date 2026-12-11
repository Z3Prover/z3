module Z3.Proof.ConditionalRewrite

open Z3.Ast.Syntax
open Z3.Proof.Clause
module B = Z3.Bool.Rewrite
module A = Z3.Array.Syntax
module R = Z3.Arith.Syntax
module I = Z3.Arith.Integer.Rewrite
module L = FStar.List.Tot

(* The arguments other than the neutral literal of a conjunction or
   disjunction. *)
