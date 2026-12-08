module Z3ArenaBasicRewriter

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3ArenaPilot
module I = FStar.Int32
module U = FStar.UInt32

let boolean (n:node) = valid_id n && n.sort_tag = 0ul
let truth (n:node) = n.op = 82ul && n.arity = 0ul && n.parameters = 0ul
let falsity (n:node) = n.op = 83ul && n.arity = 0ul && n.parameters = 0ul
let selects (r:plan) (n:node) = r.kind = 1ul && r.result = n.id
let returns_bool (r:plan) (v:bool) = r.kind = 4ul && r.number = (if v then I.one else I.zero)

(* Independent binding checker for the new, Boolean-only schemas. *)
let checked (p:request) (r:plan) =
  r.rule = 300ul && boolean p.source && boolean p.left &&
  p.source.parameters = 0ul && p.source.arg0 = p.left.id &&
  (if unary p.source 1ul then
     (truth p.left && returns_bool r false) || (falsity p.left && returns_bool r true)
   else if p.source.op = 52ul && p.source.arity = 3ul then
     boolean p.right && boolean p.third && p.source.arg1 = p.right.id && p.source.arg2 = p.third.id &&
     ((truth p.left && selects r p.right) || (falsity p.left && selects r p.third) ||
      (p.right.id = p.third.id && selects r p.right))
   else if p.source.arity = 2ul && boolean p.right && p.source.arg1 = p.right.id then
     if p.source.op = 84ul then
       ((truth p.left || p.left.id = p.right.id) && selects r p.right) ||
       (truth p.right && selects r p.left) ||
       (falsity p.left && selects r p.left) || (falsity p.right && selects r p.right)
     else if p.source.op = 85ul then
       ((falsity p.left || p.left.id = p.right.id) && selects r p.right) ||
       (falsity p.right && selects r p.left) ||
       (truth p.left && selects r p.left) || (truth p.right && selects r p.right)
     else if p.source.op = 86ul then
       (p.left.id = p.right.id && returns_bool r false) ||
       (falsity p.left && selects r p.right) || (falsity p.right && selects r p.left)
     else if p.source.op = 87ul then
       ((falsity p.left || truth p.right || p.left.id = p.right.id) && returns_bool r true) ||
       (truth p.left && selects r p.right)
     else false
   else false)

let constant (v:bool) : plan =
  { (failed ()) with rule = 300ul; kind = 4ul; number = (if v then I.one else I.zero) }

let candidate (p:request) : plan =
  if p.source.op = 1ul then constant (falsity p.left)
  else if p.source.op = 52ul then existing 300ul (if falsity p.left then p.third.id else p.right.id)
  else if p.source.op = 84ul then
    existing 300ul (if truth p.left || falsity p.right || p.left.id = p.right.id then p.right.id else p.left.id)
  else if p.source.op = 85ul then
    existing 300ul (if falsity p.left || truth p.right || p.left.id = p.right.id then p.right.id else p.left.id)
  else if p.source.op = 86ul then
    if p.left.id = p.right.id then constant false
    else existing 300ul (if falsity p.left then p.right.id else p.left.id)
  else if p.source.op = 87ul then
    if truth p.left && p.left.id <> p.right.id && not (truth p.right) then existing 300ul p.right.id
    else constant true
  else failed ()

let faithful (p:request) (v:U.t -> GTot bool) : GTot prop =
  (truth p.left ==> v p.left.id) /\ (falsity p.left ==> not (v p.left.id)) /\
  (truth p.right ==> v p.right.id) /\ (falsity p.right ==> not (v p.right.id))

let source_value (p:request) (v:U.t -> GTot bool) : GTot bool =
  let x = v p.left.id in let y = v p.right.id in
  if p.source.op = 1ul then not x
  else if p.source.op = 52ul then (if x then y else v p.third.id)
  else if p.source.op = 84ul then x && y
  else if p.source.op = 85ul then x || y
  else if p.source.op = 86ul then x <> y
  else not x || y

let plan_value (r:plan) (v:U.t -> GTot bool) : GTot bool =
  if r.kind = 1ul then v r.result else r.number <> I.zero

let lemma_checked_sound (p:request) (r:plan) (v:U.t -> GTot bool)
  : Lemma (requires checked p r /\ faithful p v)
          (ensures source_value p v = plan_value r v) = ()

let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/
           (r.rule = 1ul /\ r.kind = 1ul /\ check (realize p r) = 1ul) \/ checked p r} =
  if classify p = 1ul then
    let r = existing 1ul p.left.arg0 in
    lemma_realize_classify p r;
    r
  else let r = candidate p in if checked p r then r else failed ()

let lemma_reduce_extension_sound (p:request) (v:U.t -> GTot bool)
  : Lemma (requires (reduce p).rule = 300ul /\ faithful p v)
          (ensures source_value p v = plan_value (reduce p) v) =
  lemma_checked_sound p (reduce p) v
