module Z3.Native.TagsTests

open Z3.Ast.Syntax
module N = Z3.Native.Api
module Native = Z3.Native.Proof
module Bv = Z3.Bv.Syntax
module Ff = Z3.FiniteField.Tags
module Dt = Z3.Datatype.Syntax

let native_tag_parity ()
  : Lemma (
      Native.operator_tag N.Bvand [] bool_sort == Some Bv.op_and /\
      Native.operator_tag N.BvNumeral [] bool_sort == Some Bv.op_numeral /\
      Native.operator_tag N.Bvzeroextend [] bool_sort == Some Bv.op_zero_extend /\
      Native.operator_tag N.Bvsignextend [] bool_sort == Some Bv.op_sign_extend /\
      Native.operator_tag N.Bvrepeat [] bool_sort == Some Bv.op_repeat /\
      Native.operator_tag N.Bvrotateleft [] bool_sort == Some Bv.op_rotate_left /\
      Native.operator_tag N.Bvrotateright [] bool_sort == Some Bv.op_rotate_right /\
      Native.operator_tag N.Bvextrotateleft [] bool_sort == Some Bv.op_ext_rotate_left /\
      Native.operator_tag N.Bvextrotateright [] bool_sort == Some Bv.op_ext_rotate_right /\
      Native.operator_tag N.Bvashr [] bool_sort == Some Bv.op_ashr /\
      Native.operator_tag N.Bvbit2bool [] bool_sort == Some Bv.op_bit2bool /\
      Native.operator_tag N.Bvxnor [] bool_sort == Some Bv.op_xnor /\
      Native.operator_tag N.Bvnand [] bool_sort == Some Bv.op_nand /\
      Native.operator_tag N.Bvnor [] bool_sort == Some Bv.op_nor /\
      Native.operator_tag N.Int2bv [(SortApp IntSymbol [])] (Bv.bv_sort 8) == Some Bv.op_int2bv /\
      Native.operator_tag N.Ubv2int [Bv.bv_sort 8] (SortApp IntSymbol []) == Some Bv.op_ubv2int /\
      Native.operator_tag N.Sbv2int [Bv.bv_sort 8] (SortApp IntSymbol []) == Some Bv.op_sbv2int /\
      Native.operator_tag N.FfNum [] bool_sort == Some Ff.op_ff_num /\
      Native.operator_tag N.FfAdd [] bool_sort == Some Ff.op_ff_add /\
      Native.operator_tag N.FfMul [] bool_sort == Some Ff.op_ff_mul /\
      Native.operator_tag N.FfNeg [] bool_sort == Some Ff.op_ff_neg /\
      Native.operator_tag N.FfBitsum [] bool_sort == Some Ff.op_ff_bitsum /\
      Native.operator_tag N.Divisible [] bool_sort == Some Z3.Ast.Tags.op_divisible /\
      Native.operator_tag N.Abs [] bool_sort == Some Z3.Ast.Tags.op_abs /\
      Native.operator_tag N.DatatypeConstructor [] bool_sort == Some Dt.op_constructor /\
      Native.operator_tag N.DatatypeRecognizer [] bool_sort == Some Dt.op_recognizer /\
      Native.operator_tag N.DatatypeAccessor [] bool_sort == Some Dt.op_accessor) = ()
