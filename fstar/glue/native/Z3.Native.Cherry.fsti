module Z3.Native.Cherry

open FStar.All
open Z3.Ast.Syntax
open Z3.Proof.Syntax
module P = Z3.Document.Syntax

let constructor_op = Z3.Datatype.Syntax.op_constructor
let recognizer_op = Z3.Datatype.Syntax.op_recognizer
let accessor_op = Z3.Datatype.Syntax.op_accessor
let rational_op = Z3.Ast.Tags.op_num_rational

type marshaled = {
  document: P.document;
  schema: Z3.Datatype.Signature.schema;
}

let marshal ([@@@FStar.Attributes.cherry_borrowed] assertions:list Z3.Native.Api.ast)
            (proof:Z3.Native.Api.ast) : ML marshaled =
  let doc, schema = Z3.Native.Proof.marshal_with_datatypes assertions proof in
  { document = doc; schema = schema }

let check (_force_sorted:bool) ([@@@FStar.Attributes.cherry_borrowed] m:marshaled)
  : option nat =
  Z3.Proof.Checker.check_document_epsilon m.schema m.document

let diagnose (_force_sorted:bool) ([@@@FStar.Attributes.cherry_borrowed] m:marshaled)
  : P.document_diagnostic =
  Z3.Proof.Checker.diagnose_document_epsilon m.schema m.document

(* A diagnosed document needs no second check. *)
val lemma_diagnose_is_check (force_sorted:bool) (m:marshaled)
  : Lemma (Z3.Proof.Checker.diagnostic_result (diagnose force_sorted m) == check force_sorted m)
