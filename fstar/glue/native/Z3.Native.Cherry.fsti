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

(* A pending sorted verdict is certified when finite-field replay root-certifies
   the document (Z3.Checker.FieldFallback). *)
let check (_force_sorted:bool) ([@@@FStar.Attributes.cherry_borrowed] m:marshaled)
  : option nat =
  match Z3.Proof.Checker.check_document_epsilon m.schema m.document with
  | Some n ->
    if n > 0 && Z3.Checker.FieldFallback.certified m.schema m.document then Some 0 else Some n
  | None -> None

let diagnose (_force_sorted:bool) ([@@@FStar.Attributes.cherry_borrowed] m:marshaled)
  : P.document_diagnostic =
  match Z3.Proof.Checker.diagnose_document_epsilon m.schema m.document with
  | P.DocumentChecked n obligations ->
    if n > 0 && Z3.Checker.FieldFallback.certified m.schema m.document
    then P.DocumentChecked 0 []
    else P.DocumentChecked n obligations
  | diagnostic -> diagnostic

(* A diagnosed document needs no second check. *)
val lemma_diagnose_is_check (force_sorted:bool) (m:marshaled)
  : Lemma (Z3.Proof.Checker.diagnostic_result (diagnose force_sorted m) == check force_sorted m)
