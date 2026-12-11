module Z3.Document.Replay

open Z3.Ast.Syntax
open Z3.Proof.Syntax
open Z3.Document.Syntax
open Z3.Document.Preparation
open Z3.Proof.Index
module D = Z3.Definition.Recognition
module SK = Z3.Quantifier.Skolem
module IT = Z3.Util.IdTable
module L = FStar.List.Tot
