module Z3.Bv.FreshScope

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module Def = Z3.Definition.Recognition
module BF = Z3.Bv.FreshSyntax
module BW = Z3.Bv.Syntax
module BV = Z3.Bv.Syntax
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

include Z3.Definition.RecognitionScope

val lemma_projection_constructed (width:pos) (original f:func_decl) (bit:nat)
  : Lemma (requires original.domain == [] /\ original.range == BV.bv_sort width /\
                    f.interp == None /\ f.int_params == [] /\ f.domain == [] /\
                    f.range == bool_sort)
          (ensures constructed {
            Def.symbol = f; Def.variables = [];
            Def.body = BW.projection width (App original []) bit })

val lemma_bits_constructed (width:pos) (original:func_decl) (start:nat)
                               (symbols:list func_decl)
  : Lemma (requires original.domain == [] /\ original.range == BV.bv_sort width /\
                    BF.valid_symbols symbols)
          (ensures constructed_definitions
            (BF.bit_definitions width (App original []) start symbols))


val lemma_projections_constructed (rs:list BF.reconstruction)
  : Lemma (requires BF.valid_context rs)
          (ensures constructed_definitions (BF.projection_definitions rs))
