module Z3Cherry

open FStar.All
open Z3AstTheory
open Z3UnifiedProofSyntax
module P = Z3DocumentSyntax

let constructor_op = Z3DatatypeSyntax.op_constructor
let recognizer_op = Z3DatatypeSyntax.op_recognizer
let accessor_op = Z3DatatypeSyntax.op_accessor
let rational_op = Z3OperatorTags.op_num_rational

type marshaled = {
  document: P.document;
  schema: Z3DatatypeSignature.schema;
}

let marshal ([@@@FStar.Attributes.cherry_borrowed] assertions:list Z3Native.ast)
            (proof:Z3Native.ast) : ML marshaled =
  let doc, schema = Z3NativeProof.marshal_with_datatypes assertions proof in
  { document = doc; schema = schema }

let check (_force_sorted:bool) ([@@@FStar.Attributes.cherry_borrowed] m:marshaled)
  : option nat =
  Z3SortedProof.check_document_epsilon m.schema m.document

let diagnose (_force_sorted:bool) ([@@@FStar.Attributes.cherry_borrowed] m:marshaled)
  : P.document_diagnostic =
  Z3SortedProof.diagnose_document_epsilon m.schema m.document

(* A diagnosed document needs no second check. *)
let lemma_diagnose_is_check (force_sorted:bool) (m:marshaled)
  : Lemma (Z3SortedProof.diagnostic_result (diagnose force_sorted m) == check force_sorted m) =
  Z3SortedProof.lemma_diagnose_document_epsilon m.schema m.document;
  match Z3SortedProof.diagnose_document_epsilon m.schema m.document with
  | P.DocumentChecked _ _ | P.DocumentRejected _ _ _ -> ()
