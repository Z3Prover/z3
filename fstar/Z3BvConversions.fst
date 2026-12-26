module Z3BvConversions

open Z3AstTheory
module BV = Z3BvInterpretation
module B = Z3BvSyntax
module U = FStar.UInt

let int_sort : sort = SortApp IntSymbol []

noeq type integers (value:sort -> Type0) = {
  encode: int -> value int_sort;
  decode: value int_sort -> int;
  isomorphism: u:unit{
    (forall (n:int). decode (encode n) == n) /\
    (forall (v:value int_sort). encode (decode v) == v)};
}

let int_to_word (#value:sort -> Type0) (bv:BV.carrier value) (i:integers value)
                (w:pos) (v:value int_sort) : value (B.bv_sort w) =
  bv.encode_word w (U.to_uint_t w (i.decode v))

let word_to_int (#value:sort -> Type0) (bv:BV.carrier value) (i:integers value)
                (w:pos) (v:value (B.bv_sort w)) : value int_sort =
  i.encode (bv.decode_word w v)

let word_to_signed_int (#value:sort -> Type0) (bv:BV.carrier value) (i:integers value)
                       (w:pos) (v:value (B.bv_sort w)) : value int_sort =
  let n = bv.decode_word w v in
  i.encode (if n < pow2 (w - 1) then n else n - pow2 w)

let lemma_integer_roundtrip (#value:sort -> Type0) (bv:BV.carrier value) (i:integers value)
                            (w:pos) (v:value int_sort)
  : Lemma (i.decode (word_to_int bv i w (int_to_word bv i w v)) == i.decode v % pow2 w) = ()

let lemma_word_roundtrip (#value:sort -> Type0) (bv:BV.carrier value) (i:integers value)
                         (w:pos) (v:value (B.bv_sort w))
  : Lemma (int_to_word bv i w (word_to_int bv i w v) == v) =
  FStar.Math.Lemmas.small_mod (bv.decode_word w v) (pow2 w)

let lemma_signed_roundtrip (#value:sort -> Type0) (bv:BV.carrier value) (i:integers value)
                           (w:pos) (v:value (B.bv_sort w))
  : Lemma (int_to_word bv i w (word_to_signed_int bv i w v) == v) =
  FStar.Math.Lemmas.small_mod (bv.decode_word w v) (pow2 w)
