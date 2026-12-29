module Z3.Arena.Seq.StarClosures

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module I = FStar.Int32
module R = Z3.Regex.Semantics

let same_sort (n s:node) =
  valid_id n && n.sort_tag = s.sort_tag && n.width = s.width
let allchar (n:node) = n.op = 128ul && n.arity = 0ul && n.parameters = 0ul
let plus_left (p:request) =
  unary p.left 110ul && same_sort p.factor p.source && p.left.arg0 = p.factor.id
let checked (p:request) (r:plan) =
  r.rule = 400ul && valid_id p.source && p.source.sort_tag = 6ul &&
  same_sort p.left p.source && p.source.arg0 = p.left.id &&
  ((unary p.source 109ul && allchar p.left && r.kind = 304ul && r.number = I.one) ||
   (unary p.source 110ul && plus_left p && r.kind = 1ul && r.result = p.left.id))
let candidate (p:request) : plan =
  if p.source.op = 109ul then
    { (failed ()) with rule = 400ul; kind = 304ul; number = I.one }
  else existing 400ul p.left.id
let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = candidate p in if checked p r then r else failed ()
let faithful (#a:eqtype) (p:request) (v:U.t -> GTot (R.lang a)) : GTot prop =
  (allchar p.left ==> v p.left.id == R.re_allchar) /\
  (plus_left p ==> v p.left.id == R.re_plus (v p.factor.id))
let source (#a:eqtype) (p:request) (v:U.t -> GTot (R.lang a)) : GTot (R.lang a) =
  if p.source.op = 109ul then R.re_star (v p.left.id) else R.re_plus (v p.left.id)
let target (#a:eqtype) (r:plan) (v:U.t -> GTot (R.lang a)) : GTot (R.lang a) =
  if r.kind = 1ul then v r.result else R.re_full

val lemma_sound (#a:eqtype) (p:request) (r:plan) (v:U.t -> GTot (R.lang a))
  : Lemma (requires checked p r /\ faithful p v)
          (ensures R.equiv (source p v) (target r v))

let membership_checked (p:request) (r:plan) =
  r.rule = 400ul && r.kind = 4ul && r.number = I.one &&
  valid_id p.source && binary p.source 104ul &&
  p.source.sort_tag = 0ul && p.source.width = 0ul &&
  valid_id p.left && p.left.sort_tag = 5ul && p.left.op = 88ul &&
  p.left.arity = 0ul && U.lte p.left.parameters 1ul &&
  valid_id p.right && p.right.sort_tag = 6ul && p.right.high = p.left.width &&
  (unary p.right 109ul || unary p.right 111ul) &&
  same_sort p.right0 p.right && p.right.arg0 = p.right0.id &&
  p.source.arg0 = p.left.id && p.source.arg1 = p.right.id
let membership_reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ membership_checked p r} =
  let r = { (failed ()) with rule = 400ul; kind = 4ul; number = I.one } in
  if membership_checked p r then r else failed ()
val lemma_membership_sound (#a:eqtype) (p:request) (r:plan)
    (word:U.t -> GTot (list a)) (language:U.t -> GTot (R.lang a))
  : Lemma (requires membership_checked p r /\ word p.left.id == [] /\
      language p.right.id == (if p.right.op = 109ul then R.re_star (language p.right0.id)
                             else R.re_opt (language p.right0.id)))
          (ensures R.mem (word p.left.id) (language p.right.id) /\ r.number == I.one)

let subject_singleton (p:request) (n:node) =
  same_sort n p.right && unary n 105ul &&
  n.high = p.left.width && n.arg0 = p.left.id
let union_membership_checked (p:request) (r:plan) =
  r.rule = 400ul && r.kind = 4ul && r.number = I.one &&
  valid_id p.source && binary p.source 104ul &&
  p.source.sort_tag = 0ul && p.source.width = 0ul &&
  valid_id p.left && p.left.sort_tag = 5ul &&
  valid_id p.right && p.right.sort_tag = 6ul && p.right.high = p.left.width &&
  binary p.right 94ul &&
  same_sort p.right0 p.right && same_sort p.right1 p.right &&
  p.right0.high = p.left.width && p.right1.high = p.left.width &&
  p.right.arg0 = p.right0.id && p.right.arg1 = p.right1.id &&
  p.source.arg0 = p.left.id && p.source.arg1 = p.right.id &&
  (subject_singleton p p.right0 || subject_singleton p p.right1)
let union_membership_reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ union_membership_checked p r} =
  let r = { (failed ()) with rule = 400ul; kind = 4ul; number = I.one } in
  if union_membership_checked p r then r else failed ()
val lemma_union_membership_sound (#a:eqtype) (p:request) (r:plan)
    (word:U.t -> GTot (list a)) (language:U.t -> GTot (R.lang a))
  : Lemma (requires union_membership_checked p r /\
      language p.right.id == R.re_union (language p.right0.id) (language p.right1.id) /\
      (subject_singleton p p.right0 ==>
        language p.right0.id == R.re_to_re (word p.left.id)) /\
      (subject_singleton p p.right1 ==>
        language p.right1.id == R.re_to_re (word p.left.id)))
          (ensures R.mem (word p.left.id) (language p.right.id) /\ r.number == I.one)

let empty_language_node (n:node) =
  n.op = 92ul && n.arity = 0ul && U.lte n.parameters 1ul
let witness_link (n child:node) =
  valid_id n && n.sort_tag = 6ul && n.arg0 = child.id &&
  ((unary n 109ul && same_sort child n && child.high = n.high) ||
   (unary n 105ul && valid_id child && child.sort_tag = 5ul && child.width = n.high))
let nonempty_checked (p:request) (r:plan) =
  r.rule = 400ul && r.kind = 4ul && r.number = I.zero &&
  valid_id p.source && binary p.source 51ul &&
  p.source.sort_tag = 0ul && p.source.width = 0ul &&
  valid_id p.left && p.left.sort_tag = 6ul && same_sort p.right p.left &&
  p.right.high = p.left.high &&
  p.source.arg0 = p.left.id && p.source.arg1 = p.right.id &&
  ((empty_language_node p.right && witness_link p.left p.factor) ||
   (empty_language_node p.left && witness_link p.right p.right0))
let nonempty_reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ nonempty_checked p r} =
  let r = { (failed ()) with rule = 400ul; kind = 4ul; number = I.zero } in
  if nonempty_checked p r then r else failed ()
let witness_law (#a:eqtype) (n child:node)
    (word:U.t -> GTot (list a)) (language:U.t -> GTot (R.lang a)) : GTot prop =
  language n.id == (if n.op = 109ul then R.re_star (language child.id)
                   else R.re_to_re (word child.id))
let nonempty_model (#a:eqtype) (p:request)
    (word:U.t -> GTot (list a)) (language:U.t -> GTot (R.lang a)) : GTot prop =
  (empty_language_node p.left ==> language p.left.id == R.re_empty) /\
  (empty_language_node p.right ==> language p.right.id == R.re_empty) /\
  (witness_link p.left p.factor ==> witness_law p.left p.factor word language) /\
  (witness_link p.right p.right0 ==> witness_law p.right p.right0 word language)
val lemma_nonempty_sound (#a:eqtype) (p:request) (r:plan)
    (word:U.t -> GTot (list a)) (language:U.t -> GTot (R.lang a))
  : Lemma (requires nonempty_checked p r /\ nonempty_model p word language)
          (ensures ~(R.equiv (language p.left.id) (language p.right.id)) /\ r.number == I.zero)
