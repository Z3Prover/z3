module Z3ArenaArithRewriter

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3ArenaPilot
module I = FStar.Int32
module U = FStar.UInt32
module M = FStar.Math.Lemmas
module W = FStar.Int64
module Cast = FStar.Int.Cast
open FStar.Real

let arithmetic (n:node) = valid_id n && (n.sort_tag = 1ul || n.sort_tag = 2ul)
let one (n:node) = n.op = 6ul && n.arity = 0ul && n.parameters = 2ul &&
                  n.number_valid && n.number = I.one
let selects (r:plan) (n:node) = r.kind = 1ul && r.result = n.id

let checked (p:request) (r:plan) =
  r.rule = 301ul && arithmetic p.source && arithmetic p.left &&
  p.source.sort_tag = p.left.sort_tag && p.source.parameters = 0ul && p.source.arg0 = p.left.id &&
  (if unary p.source 81ul then
     (zero p.left && selects r p.left) ||
     (unary p.left 81ul && arithmetic p.factor && p.factor.sort_tag = p.source.sort_tag &&
      p.left.arg0 = p.factor.id && selects r p.factor)
   else if p.source.arity = 2ul && arithmetic p.right && p.right.sort_tag = p.source.sort_tag &&
           p.source.arg1 = p.right.id then
     if p.source.op = 3ul then
       ((one p.left || zero p.right) && selects r p.right) ||
       ((one p.right || zero p.left) && selects r p.left)
     else p.source.op = 80ul && zero p.right && selects r p.left
   else false)

let candidate (p:request) : plan =
  existing 301ul
    (if p.source.op = 81ul then (if zero p.left then p.left.id else p.factor.id)
     else if p.source.op = 3ul && (one p.left || zero p.right) then p.right.id else p.left.id)

let numeric (n:node) = (n.op = 5ul || n.op = 6ul) && n.arity = 0ul &&
  n.parameters = 2ul && n.number_valid && (n.op <> 5ul || n.number = I.zero)
let binary_arithmetic (p:request) = arithmetic p.source && arithmetic p.left && arithmetic p.right &&
  p.source.parameters = 0ul && p.source.arity = 2ul &&
  p.source.arg0 = p.left.id && p.source.arg1 = p.right.id &&
  p.source.sort_tag = p.left.sort_tag && p.source.sort_tag = p.right.sort_tag
let cancelling (p:request) =
  (unary p.left 81ul && p.left.arg0 = p.right.id) ||
  (unary p.right 81ul && p.right.arg0 = p.left.id)
let literal_plan (n:I.t) : plan =
  let r = failed () in { r with rule = 302ul; kind = 302ul; number = n }
let machine_result (p:request) : W.t =
  let x = Cast.int32_to_int64 p.left.number in
  let y = Cast.int32_to_int64 p.right.number in
  if p.source.op = 81ul then W.sub W.zero x
  else if p.source.op = 2ul then W.add x y
  else if p.source.op = 80ul then W.sub x y
  else W.mul x y
let literal_checked (p:request) (r:plan) =
  r.rule = 302ul && r.kind = 302ul &&
  (if unary p.source 81ul && arithmetic p.source && arithmetic p.left &&
      p.source.arg0 = p.left.id && p.source.sort_tag = p.left.sort_tag then
     numeric p.left && W.eq (Cast.int32_to_int64 r.number) (machine_result p)
   else if binary_arithmetic p then
     (r.number = I.zero &&
       ((p.source.op = 80ul && p.left.id = p.right.id) ||
        (p.source.op = 2ul && cancelling p))) ||
     (numeric p.left && numeric p.right &&
       (p.source.op = 2ul || p.source.op = 80ul || p.source.op = 3ul) &&
       W.eq (Cast.int32_to_int64 r.number) (machine_result p))
   else false)

let literal_candidate (p:request) : plan =
  if binary_arithmetic p && ((p.source.op = 80ul && p.left.id = p.right.id) ||
                            (p.source.op = 2ul && cancelling p)) then literal_plan I.zero
  else if not (numeric p.left) || (p.source.op <> 81ul && not (numeric p.right)) then failed ()
  else
    let n = machine_result p in
    if W.gte n (W.int_to_t (-2147483648)) && W.lte n (W.int_to_t 2147483647) then
      literal_plan (if p.source.op = 81ul then I.sub I.zero p.left.number
                    else if p.source.op = 2ul then I.add p.left.number p.right.number
                    else if p.source.op = 80ul then I.sub p.left.number p.right.number
                    else I.mul p.left.number p.right.number)
    else failed ()

let distribution_checked (p:request) (r:plan) =
  binary_arithmetic p && p.source.op = 3ul && numeric p.left &&
  binary p.right 2ul && arithmetic p.right0 && arithmetic p.right1 &&
  p.right.arg0 = p.right0.id && p.right.arg1 = p.right1.id &&
  p.right.sort_tag = p.right0.sort_tag && p.right.sort_tag = p.right1.sort_tag &&
  r.rule = 303ul && r.kind = 303ul && r.operand = p.left.id &&
  r.second = p.right0.id && r.third = p.right1.id
let distribution_candidate (p:request) : plan =
  let r = failed () in { r with rule = 303ul; kind = 303ul; operand = p.left.id;
                               second = p.right0.id; third = p.right1.id }
let lemma_distribution_int (p:request) (r:plan) (v:U.t -> GTot int)
  : Lemma (requires distribution_checked p r /\ v p.right.id = v p.right0.id + v p.right1.id)
          (ensures v p.left.id * v p.right.id = v r.operand * v r.second + v r.operand * v r.third) = ()
let lemma_distribution_real (p:request) (r:plan) (v:U.t -> GTot real)
  : Lemma (requires distribution_checked p r /\ v p.right.id == v p.right0.id +. v p.right1.id)
          (ensures v p.left.id *. v p.right.id == v r.operand *. v r.second +. v r.operand *. v r.third) = ()

(* The valuation represents unbounded mathematical integers/reals, not Int32.
   Only literal recognition uses the bounded node payload. *)
let faithful_int (p:request) (v:U.t -> GTot int) : GTot prop =
  (zero p.left ==> v p.left.id = 0) /\ (zero p.right ==> v p.right.id = 0) /\
  (one p.left ==> v p.left.id = 1) /\ (one p.right ==> v p.right.id = 1) /\
  (unary p.left 81ul ==> v p.left.id = -(v p.factor.id))
let faithful_real (p:request) (v:U.t -> GTot real) : GTot prop =
  (zero p.left ==> v p.left.id == FStar.Real.zero) /\
  (zero p.right ==> v p.right.id == FStar.Real.zero) /\
  (one p.left ==> v p.left.id == FStar.Real.one) /\
  (one p.right ==> v p.right.id == FStar.Real.one) /\
  (unary p.left 81ul ==> v p.left.id == FStar.Real.zero -. v p.factor.id)
let source_int (p:request) (v:U.t -> GTot int) : GTot int =
  if p.source.op = 81ul then -(v p.left.id)
  else if p.source.op = 3ul then v p.left.id * v p.right.id
  else v p.left.id - v p.right.id
let source_real (p:request) (v:U.t -> GTot real) : GTot real =
  if p.source.op = 81ul then FStar.Real.zero -. v p.left.id
  else if p.source.op = 3ul then v p.left.id *. v p.right.id
  else v p.left.id -. v p.right.id
let lemma_checked_int_sound (p:request) (r:plan) (v:U.t -> GTot int)
  : Lemma (requires checked p r /\ p.source.sort_tag = 1ul /\ faithful_int p v)
          (ensures source_int p v = v r.result) = ()
let lemma_checked_real_sound (p:request) (r:plan) (v:U.t -> GTot real)
  : Lemma (requires checked p r /\ p.source.sort_tag = 2ul /\ faithful_real p v)
          (ensures source_real p v == v r.result) = ()

let literal_faithful_int (p:request) (v:U.t -> GTot int) : GTot prop =
  (numeric p.left ==> v p.left.id = I.v p.left.number) /\
  (numeric p.right ==> v p.right.id = I.v p.right.number) /\
  (unary p.left 81ul ==> v p.left.id = -(v p.left.arg0)) /\
  (unary p.right 81ul ==> v p.right.id = -(v p.right.arg0))
let literal_faithful_real (p:request) (v:U.t -> GTot real) : GTot prop =
  (numeric p.left ==> v p.left.id == of_int (I.v p.left.number)) /\
  (numeric p.right ==> v p.right.id == of_int (I.v p.right.number)) /\
  (unary p.left 81ul ==> v p.left.id == 0.0R -. v p.left.arg0) /\
  (unary p.right 81ul ==> v p.right.id == 0.0R -. v p.right.arg0)
let literal_source_int (p:request) (v:U.t -> GTot int) : GTot int =
  if p.source.op = 2ul then v p.left.id + v p.right.id else source_int p v
let literal_source_real (p:request) (v:U.t -> GTot real) : GTot real =
  if p.source.op = 2ul then v p.left.id +. v p.right.id else source_real p v
let lemma_literal_int_sound (p:request) (r:plan) (v:U.t -> GTot int)
  : Lemma (requires literal_checked p r /\ p.source.sort_tag = 1ul /\ literal_faithful_int p v)
          (ensures literal_source_int p v = I.v r.number) = ()
let lemma_literal_real_sound (p:request) (r:plan) (v:U.t -> GTot real)
  : Lemma (requires literal_checked p r /\ p.source.sort_tag = 2ul /\ literal_faithful_real p v)
          (ensures literal_source_real p v == of_int (I.v r.number)) = ()

let truncated (a:pos) (b:int) : GTot int =
  if b < 0 then -((-b) / a) else b / a

let upper_bound (a:pos) (b:int) : GTot int =
  let q = truncated a b in
  if b > 0 && b - q * a <> 0 then q else q - 1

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

let rounded_bound (a:I.t{I.v a > 0}) (b:I.t{I.v a <> 1 \/ I.v b <> -2147483648})
  : q:I.t{I.v a * I.v q < I.v b /\ I.v b <= I.v a * (I.v q + 1)} =
  lemma_machine_bounds a b;
  lemma_upper_bound (I.v a) (I.v b);
  let q = I.div b a in
  let rem = I.rem b a in
  if I.gt b I.zero && I.ne rem I.zero then q
  else I.sub q I.one

let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/
           (r.rule = 2ul /\ r.kind = 1ul /\ check (realize p r) = 2ul) \/
           (r.rule = 3ul /\ r.kind = 2ul /\ check (realize p r) = 3ul) \/ checked p r \/
           literal_checked p r \/ distribution_checked p r} =
  let rule = classify p in
  if rule = 2ul then
    let r = existing 2ul (if zero p.left then p.right.id else p.left.id) in
    lemma_realize_classify p r;
    r
  else if rule = 3ul then
    let q = rounded_bound p.factor.number p.right.number in
    let empty = failed () in
    let r = { empty with rule = 3ul; kind = 2ul; operand = p.atom.id; number = q } in
    lemma_realize_classify p r;
    r
  else let r = candidate p in if checked p r then r else
    let r = literal_candidate p in if literal_checked p r then r else
    let r = distribution_candidate p in if distribution_checked p r then r else failed ()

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
