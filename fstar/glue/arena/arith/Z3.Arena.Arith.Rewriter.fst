module Z3.Arena.Arith.Rewriter

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module I = FStar.Int32
module U = FStar.UInt32
module M = FStar.Math.Lemmas
module W = FStar.Int64
module Cast = FStar.Int.Cast
module IP = Z3.Arith.Integer.Power
open FStar.Real

let lemma_distribution_int (p:request) (r:plan) (v:U.t -> GTot int)
  : Lemma (requires distribution_checked p r /\ v p.right.id = v p.right0.id + v p.right1.id)
          (ensures v p.left.id * v p.right.id = v r.operand * v r.second + v r.operand * v r.third) = ()
let lemma_distribution_real (p:request) (r:plan) (v:U.t -> GTot real)
  : Lemma (requires distribution_checked p r /\ v p.right.id == v p.right0.id +. v p.right1.id)
          (ensures v p.left.id *. v p.right.id == v r.operand *. v r.second +. v r.operand *. v r.third) = ()

#push-options "--fuel 2 --ifuel 0 --z3rlimit 10"
let lemma_power_checked (p:request) (r:plan) (v:U.t -> GTot int)
  : Lemma (requires checked p r /\ p.source.op = 115ul /\ faithful_int p v)
          (ensures source_int p v = v r.result) =
  if one p.left then IP.one_base (v p.right.id)
  else IP.one_exponent (v p.left.id)

#pop-options

(* The valuation represents unbounded mathematical integers/reals, not Int32.
   Only literal recognition uses the bounded node payload. *)
let lemma_checked_int_sound (p:request) (r:plan) (v:U.t -> GTot int)
  : Lemma (requires checked p r /\ p.source.sort_tag = 1ul /\ faithful_int p v)
          (ensures source_int p v = v r.result) =
  if p.source.op = 115ul then lemma_power_checked p r v else ()
let lemma_checked_real_sound (p:request) (r:plan) (v:U.t -> GTot real)
  : Lemma (requires checked p r /\ p.source.sort_tag = 2ul /\ faithful_real p v)
          (ensures source_real p v == v r.result) = ()

#push-options "--fuel 2 --ifuel 0 --z3rlimit 10"
let lemma_power_literal (p:request) (r:plan) (v:U.t -> GTot int)
  : Lemma (requires literal_checked p r /\ p.source.op = 115ul /\ literal_faithful_int p v)
          (ensures literal_source_int p v = I.v r.number) =
  assert (numeric p.right);
  IP.zero_exponent (v p.left.id)
#pop-options

let lemma_literal_int_sound (p:request) (r:plan) (v:U.t -> GTot int)
  : Lemma (requires literal_checked p r /\ p.source.sort_tag = 1ul /\ literal_faithful_int p v)
          (ensures literal_source_int p v = I.v r.number) =
  if p.source.op = 115ul then lemma_power_literal p r v else ()
let lemma_literal_real_sound (p:request) (r:plan) (v:U.t -> GTot real)
  : Lemma (requires literal_checked p r /\ p.source.sort_tag = 2ul /\ literal_faithful_real p v)
          (ensures literal_source_real p v == of_int (I.v r.number)) = ()

let lemma_upper_bound (a:pos) (b:int)
  : Lemma (a * upper_bound a b < b /\ b <= a * (upper_bound a b + 1)) =
  if b < 0 then M.lemma_div_mod (-b) a else M.lemma_div_mod b a

let lemma_machine_bounds (a b:I.t)
  : Lemma (requires I.v a > 0 /\ (I.v a <> 1 \/ I.v b <> -2147483648))
          (ensures -2147483648 <= truncated (I.v a) (I.v b) /\
                   truncated (I.v a) (I.v b) <= 2147483647 /\
                   -2147483648 <= upper_bound (I.v a) (I.v b) /\
                   upper_bound (I.v a) (I.v b) <= 2147483647) =
  lemma_upper_bound (I.v a) (I.v b)

let lemma_reduce_distribution_int (p:request) (v:U.t -> GTot int)
  : Lemma (requires (reduce p).rule = 303ul /\ v p.right.id = v p.right0.id + v p.right1.id)
          (ensures v p.left.id * v p.right.id =
                   v (reduce p).operand * v (reduce p).second + v (reduce p).operand * v (reduce p).third) =
  lemma_distribution_int p (reduce p) v
let lemma_reduce_distribution_real (p:request) (v:U.t -> GTot real)
  : Lemma (requires (reduce p).rule = 303ul /\ v p.right.id == v p.right0.id +. v p.right1.id)
          (ensures v p.left.id *. v p.right.id ==
                   v (reduce p).operand *. v (reduce p).second +. v (reduce p).operand *. v (reduce p).third) =
  lemma_distribution_real p (reduce p) v

let lemma_reduce_literal_int_sound (p:request) (v:U.t -> GTot int)
  : Lemma (requires (reduce p).rule = 302ul /\ p.source.sort_tag = 1ul /\ literal_faithful_int p v)
          (ensures literal_source_int p v = I.v (reduce p).number) =
  lemma_literal_int_sound p (reduce p) v
let lemma_reduce_literal_real_sound (p:request) (v:U.t -> GTot real)
  : Lemma (requires (reduce p).rule = 302ul /\ p.source.sort_tag = 2ul /\ literal_faithful_real p v)
          (ensures literal_source_real p v == of_int (I.v (reduce p).number)) =
  lemma_literal_real_sound p (reduce p) v

let lemma_reduce_extension_int_sound (p:request) (v:U.t -> GTot int)
  : Lemma (requires (reduce p).rule = 301ul /\ p.source.sort_tag = 1ul /\ faithful_int p v)
          (ensures source_int p v = v (reduce p).result) =
  lemma_checked_int_sound p (reduce p) v

let lemma_reduce_extension_real_sound (p:request) (v:U.t -> GTot real)
  : Lemma (requires (reduce p).rule = 301ul /\ p.source.sort_tag = 2ul /\ faithful_real p v)
          (ensures source_real p v == v (reduce p).result) =
  lemma_checked_real_sound p (reduce p) v
