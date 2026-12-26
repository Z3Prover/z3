module Z3BvInterpretation

open Z3AstTheory
module B = Z3BvSyntax
module L = FStar.List.Tot
module U = FStar.UInt

noeq type carrier (value:sort -> Type0) = {
  encode_bool: bool -> value bool_sort;
  decode_bool: value bool_sort -> bool;
  encode_word: w:pos -> U.uint_t w -> value (B.bv_sort w);
  decode_word: w:pos -> value (B.bv_sort w) -> U.uint_t w;
  isomorphisms: u:unit{
    (forall (b:bool). decode_bool (encode_bool b) == b) /\
    (forall (v:value bool_sort). encode_bool (decode_bool v) == v) /\
    (forall (w:pos) (n:U.uint_t w). decode_word w (encode_word w n) == n) /\
    (forall (w:pos) (v:value (B.bv_sort w)). encode_word w (decode_word w v) == v)};
}

type arguments (value:sort -> Type0) (ss:list sort) =
  n:nat{n < L.length ss} -> value (L.index ss n)

let tail (#value:sort -> Type0) (#s:sort) (#ss:list sort)
         (xs:arguments value (s :: ss)) : arguments value ss =
  fun n -> xs (n + 1)

let rec same_sort (s:sort) (ss:list sort) : Tot bool (decreases ss) =
  match ss with [] -> true | t :: rest -> s = t && same_sort s rest

let rec words (#value:sort -> Type0) (c:carrier value) (w:pos)
              (ss:list sort) (xs:arguments value ss)
  : Tot (list (U.uint_t w)) (decreases ss) =
  match ss with
  | [] -> []
  | s :: rest ->
    (if s = B.bv_sort w then c.decode_word w (xs 0) else 0) ::
    words c w rest (tail #value #s #rest xs)

let rec bits (#value:sort -> Type0) (c:carrier value)
             (ss:list sort) (xs:arguments value ss)
  : Tot (list bool) (decreases ss) =
  match ss with
  | [] -> []
  | s :: rest ->
    (if s = bool_sort then c.decode_bool (xs 0) else false) ::
    bits c rest (tail #value #s #rest xs)

let rec lemma_words_equal (#value:sort -> Type0) (c:carrier value) (w:pos)
                         (ss:list sort) (xs ys:arguments value ss)
  : Lemma (requires (forall (n:nat{n < L.length ss}). xs n == ys n))
          (ensures words c w ss xs == words c w ss ys) (decreases ss) =
  match ss with
  | [] -> ()
  | s :: rest ->
    lemma_words_equal c w rest (tail #value #s #rest xs) (tail #value #s #rest ys)

let rec bits_bounded (bs:list bool)
  : Lemma (B.bits_number bs < pow2 (L.length bs)) (decreases bs) =
  match bs with
  | [] -> ()
  | _ :: rest ->
    bits_bounded rest;
    FStar.Math.Lemmas.pow2_plus 1 (L.length rest)

let rec bits_length (#value:sort -> Type0) (c:carrier value)
                    (ss:list sort) (xs:arguments value ss)
  : Lemma (L.length (bits c ss xs) == L.length ss) (decreases ss) =
  match ss with
  | [] -> ()
  | s :: rest ->
    bits_length c rest (tail #value #s #rest xs);
    assert (bits c ss xs ==
      (if s = bool_sort then c.decode_bool (xs 0) else false) :: bits c rest (tail #value #s #rest xs))

(* Only transport metadata determines ownership; display names do not. *)
let application (#value:sort -> Type0) (c:carrier value)
                (f:func_decl) (xs:arguments value f.domain)
  : Tot (option (value f.range)) =
  match f.int_params, f.interp with
  | [w; n], Some op ->
    if op = B.op_numeral && w > 0 && w <= 4096 &&
       f.domain = [] && f.range = B.bv_sort w && 0 <= n && n < pow2 w
    then Some (c.encode_word w n)
    else if op = B.op_concat && w > 0 && n > 0 && w + n <= 4096 &&
            f.domain = [B.bv_sort w; B.bv_sort n] && f.range = B.bv_sort (w + n)
    then (
      FStar.Math.Lemmas.pow2_plus w n;
      Some (c.encode_word (w + n) (c.decode_word w (xs 0) * pow2 n + c.decode_word n (xs 1))))
    else if op = B.op_zero_extend && w > 0 && n >= 0 && w + n <= 4096 &&
            f.domain = [B.bv_sort w] && f.range = B.bv_sort (w + n)
    then (
      FStar.Math.Lemmas.pow2_plus w n;
      Some (c.encode_word (w + n) (c.decode_word w (xs 0))))
    else None
  | [w], Some op ->
    if w <= 0 || w > 4096 then None
    else if op = B.op_mkbv && f.range = B.bv_sort w &&
            same_sort bool_sort f.domain && L.length f.domain = w then (
      let bs = bits c f.domain xs in
      bits_length c f.domain xs;
      bits_bounded bs;
      Some (c.encode_word w (B.bits_number bs)))
    else if (op = B.op_ult || op = B.op_ule || op = B.op_uge) &&
            f.domain = [B.bv_sort w; B.bv_sort w] && f.range = bool_sort then
      Some (c.encode_bool (B.unsigned_value op (c.decode_word w (xs 0)) (c.decode_word w (xs 1))))
    else if f.range = B.bv_sort w && same_sort (B.bv_sort w) f.domain then (
      let ws = words c w f.domain xs in
      if ((op = B.op_not || op = B.op_neg) && L.length f.domain = 1) ||
         ((op = B.op_and || op = B.op_or || op = B.op_xor || op = B.op_add ||
           op = B.op_mul || op = B.op_sub || op = B.op_udiv || op = B.op_urem ||
           op = B.op_shl || op = B.op_lshr) && L.length f.domain = 2)
      then Some (c.encode_word w (B.calculate w op ws))
      else if (op = B.op_add || op = B.op_mul) && L.length f.domain >= 3
      then Some (c.encode_word w (B.calculate_nary w op ws))
      else None)
    else None
  | [w; h; l], Some op ->
    if op = B.op_extract && w > 0 && w <= 4096 && 0 <= l && l <= h && h < w &&
       f.domain = [B.bv_sort w] && f.range = B.bv_sort (h - l + 1)
    then Some (c.encode_word (h - l + 1) ((c.decode_word w (xs 0) / pow2 l) % pow2 (h - l + 1)))
    else if op = B.op_concat && w > 0 && h > 0 && l > 0 && w + h + l <= 4096 &&
            f.domain = [B.bv_sort w; B.bv_sort h; B.bv_sort l] && f.range = B.bv_sort (w + h + l)
    then (
      FStar.Math.Lemmas.pow2_plus w h;
      FStar.Math.Lemmas.pow2_plus (w + h) l;
      FStar.Math.Lemmas.pow2_plus h l;
      Some (c.encode_word (w + h + l)
        (c.decode_word w (xs 0) * pow2 (h + l) + c.decode_word h (xs 1) * pow2 l + c.decode_word l (xs 2))))
    else None
  | _, _ -> None
