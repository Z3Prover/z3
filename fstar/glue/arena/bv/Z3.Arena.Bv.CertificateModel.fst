module Z3.Arena.Bv.CertificateModel

// Fail-closed semantic certificates. No dependency on the runtime producer.
// The caller supplies a faithful semantic snapshot of the native AST views.
// In particular operands contains ALL children, not just arg0/arg1/arg2.
// The snapshot and native plan interpretation are trusted boundaries; no
// semantic equation about an external division-by-zero function is assumed.
// Typed source/plan projections enlarge the SMT context beyond the scalar
// semantic library; keep its resource limit local to this certificate module.
#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 200"

open Z3.Arena.Protocol
module N = FStar.UInt32
module J = FStar.Int32
module U = FStar.UInt
module L = FStar.List.Tot.Base
module M = FStar.Math.Lemmas
module E = Z3.Arena.Bv.Semantics
module V = FStar.BitVector
module S = FStar.Seq.Base

let rec native_complement_width (pieces:list (s:S.seq bool{S.length s>0}))
  : Lemma (E.positive_pieces_width (E.nary_concat_complement pieces)==E.positive_pieces_width pieces)
    (decreases pieces) = match pieces with | [] -> () | _::tail -> native_complement_width tail
let sign_bit_value (w:pos) (x:U.uint_t w)
  : Lemma ((E.signed_value w x<0)==bv_bit w x (w-1)) = U.lemma_msb_pow2 #w x
let internal_division_opcode_shift (w:pos) (op:N.t{36<=N.v op /\ N.v op<=40}) (x y:U.uint_t w)
  : Lemma (internal_division w op x y==internal_division w (N.add op 5ul) x y) = ()
