module Z3BvRootTests

open Z3AstTheory
module B = Z3BvSyntax
module BR = Z3BvRoot
module C = Z3BvConversions
module S = Z3DatatypeSignature
module TR = Z3TypedRoot
module V = Z3DatatypeValue
module AI = Z3IndependentArrayInterpretation
module AF = Z3IndependentArrayFamily
module SR = Z3SortedRoot
module A = Z3SortedArray
module P = Z3BvSemantics

let schema : TR.supported_schema =
  let s : S.schema = { S.sorts = []; S.cases = [] } in
  assert_norm (TR.supported s); s

let add (a b:expr) : expr =
  App { decl_name = "bvadd"; domain = [B.bv_sort 8; B.bv_sort 8]; range = B.bv_sort 8;
        interp = Some B.op_add; int_params = [8] } [a; b]

let x : expr = App { decl_name = "x"; domain = []; range = B.bv_sort 8;
                     interp = None; int_params = [] } []

let wrapping (u:TR.uninterpreted) (uf:TR.symbols u schema)
  : Lemma (V.evaluate [] (TR.standard u schema uf) [] (BR.empty_environment u schema)
             (add (add (B.literal 8 255) x) (B.literal 8 1)) ==
           V.evaluate [] (TR.standard u schema uf) [] (BR.empty_environment u schema) x) =
  TR.lemma_standard_root u schema uf;
  assert_norm (B.equivalent (add (add (B.literal 8 255) x) (B.literal 8 1)) x);
  BR.lemma_equivalent u schema (TR.standard u schema uf)
    (add (add (B.literal 8 255) x) (B.literal 8 1)) x

let array_read : expr =
  let arr = ArraySort [TR.int_s] (B.bv_sort 8) in
  let a = App { decl_name = "a"; domain = []; range = arr; interp = None; int_params = [] } [] in
  let zero = App (TR.int_numeral 0) [] in
  App (TR.select_decl [TR.int_s] (B.bv_sort 8)) [a; zero]

let array_leaf (u:TR.uninterpreted) (uf:TR.symbols u schema)
  : Lemma (TR.root_model u schema (TR.standard u schema uf) /\
           BR.number u schema (TR.standard u schema uf) (add array_read (B.literal 8 0)) ==
           BR.number u schema (TR.standard u schema uf) array_read) =
  TR.lemma_standard_root u schema uf;
  assert_norm (B.equivalent (add array_read (B.literal 8 0)) array_read);
  BR.lemma_add_model u schema (TR.standard u schema uf);
  Z3BvSemantics.lemma_equivalent (BR.number u schema (TR.standard u schema uf))
    (add array_read (B.literal 8 0)) array_read

let integers (u:TR.uninterpreted) : C.integers (TR.carrier u) = {
  C.encode = (fun (n:int) -> (n <: TR.carrier u C.int_sort));
  C.decode = (fun (n:TR.carrier u C.int_sort) -> (n <: int)); C.isomorphism = ();
}

let conversions (u:TR.uninterpreted)
  : Lemma (C.int_to_word (TR.bitvectors u) (integers u) 8 (-1) == 255 /\
           C.word_to_signed_int (TR.bitvectors u) (integers u) 8 255 == (-1)) =
  assert_norm (pow2 8 == 256);
  assert_norm (pow2 7 == 128)

let shared_array_model (u:TR.uninterpreted) (uf:TR.symbols u schema)
  : Lemma (P.add_model (BR.number u schema (TR.standard u schema (AI.symbols u schema uf))) /\
           P.arith_model (BR.number u schema (TR.standard u schema (AI.symbols u schema uf))) /\
           A.model schema (TR.booleans u) (SR.root_scalars u)
             (TR.standard u schema (AI.symbols u schema uf)) (AF.family u [])) =
  AI.lemma_model u schema uf;
  AI.lemma_root_inhabited u schema uf;
  BR.lemma_add_model u schema (TR.standard u schema (AI.symbols u schema uf));
  BR.lemma_arith_model u schema (TR.standard u schema (AI.symbols u schema uf))

let rejects_incorrect_numeral (u:TR.uninterpreted) (i:TR.interp u schema)
  : Lemma (requires BR.number u schema i (B.literal 8 0) <> 0)
          (ensures not (TR.root_model u schema i)) =
  if TR.root_model u schema i then BR.lemma_numeral u schema i (B.literal 8 0) 8 0

let malformed_metadata (u:TR.uninterpreted)
  : Lemma (TR.bv_interpreted u schema
             { decl_name = "bv"; domain = []; range = B.bv_sort 8;
               interp = Some B.op_numeral; int_params = [0; 0] } [] == None /\
           TR.bv_interpreted u schema
             { decl_name = "bv"; domain = []; range = B.bv_sort 8;
               interp = Some B.op_numeral; int_params = [8; 256] } [] == None /\
           TR.bv_interpreted u schema
             { decl_name = "bv"; domain = []; range = B.bv_sort 8;
               interp = None; int_params = [8; 0] } [] == None) = ()
