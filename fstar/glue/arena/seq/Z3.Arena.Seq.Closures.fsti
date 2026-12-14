module Z3.Arena.Seq.Closures

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module I = FStar.Int32
module U = FStar.UInt32
module R = Z3.Regex.Semantics

let same_sort (x y:node) =
  valid_id x && x.sort_tag = y.sort_tag && x.width = y.width
let empty (n:node) = n.op = 92ul && n.arity = 0ul && n.parameters = 0ul
let full (n:node) = n.op = 93ul && n.arity = 0ul && n.parameters = 0ul
let epsilon (n child:node) =
  unary n 105ul && valid_id child && n.arg0 = child.id && child.sort_tag = 5ul &&
  n.high = child.width && child.op = 88ul && child.arity = 0ul
let star_left (p:request) =
  unary p.left 109ul && same_sort p.factor p.source && p.left.arg0 = p.factor.id
let selects (r:plan) (n:node) = r.kind = 1ul && r.result = n.id
let epsilon_plan (r:plan) = r.kind = 311ul
let empty_plan (r:plan) = r.kind = 304ul && r.number = I.zero

let checked (p:request) (r:plan) =
  r.rule = 400ul && valid_id p.source && p.source.sort_tag = 6ul &&
  p.source.parameters = 0ul && same_sort p.left p.source && p.source.arg0 = p.left.id &&
  (if p.source.op = 98ul then
     p.source.arity = 2ul && same_sort p.right p.source && p.source.arg1 = p.right.id &&
     (((empty p.left || empty p.right) && empty_plan r) ||
      (epsilon p.left p.factor && selects r p.right) ||
      (epsilon p.right p.right0 && selects r p.left))
   else if p.source.arity = 1ul then
     if p.source.op = 109ul then
       (empty p.left && epsilon_plan r) ||
       ((full p.left || epsilon p.left p.factor || star_left p) && selects r p.left)
     else if p.source.op = 110ul then
       (empty p.left || full p.left || epsilon p.left p.factor || star_left p) && selects r p.left
     else if p.source.op = 111ul then
       (empty p.left && epsilon_plan r) ||
       ((full p.left || epsilon p.left p.factor || star_left p) && selects r p.left)
     else false
   else false)

let candidate (p:request) : plan =
  if p.source.op = 98ul then
    if empty p.left || empty p.right
    then { (failed ()) with rule = 400ul; kind = 304ul }
    else existing 400ul (if epsilon p.left p.factor then p.right.id else p.left.id)
  else if (p.source.op = 109ul || p.source.op = 111ul) && empty p.left
  then { (failed ()) with rule = 400ul; kind = 311ul }
  else existing 400ul p.left.id
let reduce (p:request) : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = candidate p in if checked p r then r else failed ()

let faithful (#a:eqtype) (p:request) (v:U.t -> GTot (R.lang a)) : GTot prop =
  (empty p.left ==> v p.left.id == R.re_empty) /\
  (full p.left ==> v p.left.id == R.re_full) /\
  (epsilon p.left p.factor ==> v p.left.id == R.re_to_re []) /\
  (star_left p ==> v p.left.id == R.re_star (v p.factor.id)) /\
  (empty p.right ==> v p.right.id == R.re_empty) /\
  (epsilon p.right p.right0 ==> v p.right.id == R.re_to_re [])
let source (#a:eqtype) (p:request) (v:U.t -> GTot (R.lang a)) : GTot (R.lang a) =
  if p.source.op = 98ul then R.re_concat (v p.left.id) (v p.right.id)
  else if p.source.op = 109ul then R.re_star (v p.left.id)
  else if p.source.op = 110ul then R.re_plus (v p.left.id)
  else R.re_opt (v p.left.id)
let target (#a:eqtype) (r:plan) (v:U.t -> GTot (R.lang a)) : GTot (R.lang a) =
  if r.kind = 1ul then v r.result
  else if r.kind = 304ul then R.re_empty else R.re_to_re []

val lemma_sound (#a:eqtype) (p:request) (r:plan) (v:U.t -> GTot (R.lang a))
  : Lemma (requires checked p r /\ faithful p v)
          (ensures R.equiv (source p v) (target r v))
