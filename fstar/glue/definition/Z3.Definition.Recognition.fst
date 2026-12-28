module Z3.Definition.Recognition

open Z3.Ast.Syntax
open Z3.Proof.Clause
open Z3.Bool.Rewrite
open Z3.Array.Syntax
module A = Z3.Array.Syntax
module Distinct = Z3.Proof.Distinct
module L = FStar.List.Tot
open FStar.List.Tot

include Z3.Definition.Syntax
