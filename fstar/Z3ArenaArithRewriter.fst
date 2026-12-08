module Z3ArenaArithRewriter

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3ArenaPilot
module I = FStar.Int32
module U = FStar.UInt32
module M = FStar.Math.Lemmas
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
           (r.rule = 3ul /\ r.kind = 2ul /\ check (realize p r) = 3ul) \/ checked p r} =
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
  else let r = candidate p in if checked p r then r else failed ()

let lemma_reduce_extension_int_sound (p:request) (v:U.t -> GTot int)
  : Lemma (requires (reduce p).rule = 301ul /\ p.source.sort_tag = 1ul /\ faithful_int p v)
          (ensures source_int p v = v (reduce p).result) =
  lemma_checked_int_sound p (reduce p) v

let lemma_reduce_extension_real_sound (p:request) (v:U.t -> GTot real)
  : Lemma (requires (reduce p).rule = 301ul /\ p.source.sort_tag = 2ul /\ faithful_real p v)
          (ensures source_real p v == v (reduce p).result) =
  lemma_checked_real_sound p (reduce p) v
