module Z3.Native.Checker

open FStar.All
module N = Z3.Native.Api
module Root = Z3.Document.Soundness
module Marshal = Z3.Native.Proof
module Checker = Z3.Checker.Main
(* Keep verified native realizations in the extraction root's dependency closure. *)
module BooleanContext = Z3.Bool.Context
module ScopeLookup = Z3.Checker.ScopeLookup
module FieldFallback = Z3.Checker.FieldFallback

let check (assertions:list N.ast) (proof:N.ast) : ML Root.root_verdict =
  let doc, schema = Marshal.marshal_with_datatypes assertions proof in
  Checker.check schema doc
