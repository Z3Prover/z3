module Z3ArenaArithRewriter

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3ArenaPilot
module I = FStar.Int32
module M = FStar.Math.Lemmas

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
           (r.rule = 3ul /\ r.kind = 2ul /\ check (realize p r) = 3ul)} =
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
  else failed ()
