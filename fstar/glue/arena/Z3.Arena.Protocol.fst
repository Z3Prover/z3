module Z3.Arena.Protocol

#set-options "--smtencoding.nl_arith_repr native --fuel 2 --ifuel 1 --z3rlimit 50"

module U = FStar.UInt32
module I = FStar.Int32
module W = FStar.Int64
module C = FStar.Int.Cast
open FStar.Real
open FStar.Math.Lib

let lemma_products_fit (a q:I.t)
  : Lemma (-9223372036854775808 <= I.v a * I.v q /\
           I.v a * I.v q <= 9223372036854775807 /\
           -9223372036854775808 <= I.v a * (I.v q + 1) /\
           I.v a * (I.v q + 1) <= 9223372036854775807) = ()

let lemma_round_identity (a b q x:int)
  : Lemma (requires a > 0 /\ a * q < b /\ b <= a * (q + 1))
          (ensures ((a * x < b) <==> (x <= q))) = ()

let lemma_not_not_sound (p:request) (x:bool)
  : Lemma (requires check p = 1ul)
          (ensures unary p.source 1ul /\ unary p.left 1ul /\
                   p.source.sort_tag = 0ul /\ p.left.sort_tag = 0ul /\ p.target.sort_tag = 0ul /\
                   p.source.arg0 = p.left.id /\ p.target.id = p.left.arg0 /\ not (not x) = x) = ()

let lemma_add_zero_sound (p:request) (x:int) (r:real)
  : Lemma (requires check p = 2ul)
          (ensures binary p.source 2ul /\
                   (p.source.sort_tag = 1ul \/ p.source.sort_tag = 2ul) /\
                   p.left.sort_tag = p.source.sort_tag /\ p.right.sort_tag = p.source.sort_tag /\
                   p.target.sort_tag = p.source.sort_tag /\
                   p.source.arg0 = p.left.id /\ p.source.arg1 = p.right.id /\
                   ((zero p.left /\ p.target.id = p.right.id) \/
                    (zero p.right /\ p.target.id = p.left.id)) /\
                   x + 0 = x /\ 0 + x = x /\ r +. FStar.Real.zero == r /\ FStar.Real.zero +. r == r) = ()

let lemma_round_sound (p:request) (x:int)
  : Lemma (requires check p = 3ul)
          (ensures binary p.source 4ul /\ binary p.left 3ul /\ binary p.target 7ul /\
                   p.source.sort_tag = 0ul /\ p.target.sort_tag = 0ul /\
                   p.left.sort_tag = 1ul /\ p.atom.sort_tag = 1ul /\
                   literal p.factor /\ literal p.right /\ literal p.bound /\
                   p.source.arg0 = p.left.id /\ p.source.arg1 = p.right.id /\
                   p.left.arg0 = p.factor.id /\ p.left.arg1 = p.atom.id /\
                   p.target.arg0 = p.atom.id /\ p.target.arg1 = p.bound.id /\
                   ((I.v p.factor.number * x < I.v p.right.number) <==> (x <= I.v p.bound.number))) =
  lemma_round_identity (I.v p.factor.number) (I.v p.right.number) (I.v p.bound.number) x

let lemma_extract_full_sound (p:request) (bits:nat)
  : Lemma (requires check p = 4ul /\ bits < pow2 (U.v p.left.width))
          (ensures p.source.op = 8ul /\ p.source.arity = 1ul /\ p.source.parameters = 2ul /\
                   p.source.sort_tag = 3ul /\ p.left.sort_tag = 3ul /\ p.target.sort_tag = 3ul /\
                   U.v p.left.width > 0 /\ p.source.width = p.left.width /\
                   p.target.width = p.left.width /\ p.source.arg0 = p.left.id /\
                   p.target.id = p.left.id /\ U.v p.source.low = 0 /\
                   U.v p.source.high + 1 = U.v p.left.width /\
                   (bits / pow2 (U.v p.source.low)) %
                     pow2 (U.v p.source.high - U.v p.source.low + 1) = bits) = ()

let lemma_checked_rule (p:request)
  : Lemma (requires check p <> 0ul)
          (ensures (check p = 1ul \/ check p = 2ul \/ check p = 3ul \/ check p = 4ul) /\
                   check p = classify p /\ p.target.sort_tag = p.source.sort_tag) = ()

let lemma_realize_classify (p:request) (r:plan)
  : Lemma (classify (realize p r) = classify p) = ()
