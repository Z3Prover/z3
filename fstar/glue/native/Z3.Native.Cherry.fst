module Z3.Native.Cherry

open FStar.All
open Z3.Ast.Syntax
open Z3.Proof.Syntax
module P = Z3.Document.Syntax

let lemma_diagnose_is_check (force_sorted:bool) (m:marshaled)
  : Lemma (Z3.Proof.Checker.diagnostic_result (diagnose force_sorted m) == check force_sorted m) = ()
