module Z3.Arena.Seq.Bounds

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module I = FStar.Int32
module U = FStar.UInt32
module Q = Z3.Seq.Semantics

let same_sort (x y:node) =
  valid_id x && x.sort_tag = y.sort_tag && x.width = y.width
let empty_seq (n:node) = n.op = 88ul && n.arity = 0ul
let unit (n:node) = unary n 89ul
let numeral (n:node) = literal n
let negated (n child:node) =
  unary n 81ul && valid_id child && numeral child && n.arg0 = child.id
let is_zero (n child:node) =
  (numeral n && n.number = I.zero) || (negated n child && child.number = I.zero)
let negative (n child:node) =
  (numeral n && I.lt n.number I.zero) || (negated n child && I.gt child.number I.zero)
let positive (n child:node) =
  (numeral n && I.gt n.number I.zero) || (negated n child && I.lt child.number I.zero)
let nonpositive (n child:node) =
  (numeral n && I.lte n.number I.zero) || (negated n child && I.lte I.zero child.number)
let empty_plan (r:plan) = r.kind = 309ul
let selects (r:plan) (n:node) = r.kind = 1ul && r.result = n.id
let source_length (p:request) (n:node) =
  valid_id n && unary n 91ul && n.sort_tag = 1ul && n.width = 0ul &&
  n.arg0 = p.left.id
let past_end (p:request) =
  p.right.width = 0ul &&
  (source_length p p.right ||
   (binary p.right 3ul && valid_id p.right0 && valid_id p.right1 &&
    p.right.arg0 = p.right0.id && p.right.arg1 = p.right1.id &&
    p.right0.width = 0ul && p.right1.width = 0ul &&
    ((numeral p.right0 && I.gt p.right0.number I.zero && source_length p p.right1) ||
     (source_length p p.right0 && numeral p.right1 && I.gt p.right1.number I.zero))))
let covers_extract (p:request) =
  p.left.op = 100ul && p.left.arity = 3ul && p.left.parameters = 0ul &&
  same_sort p.factor p.left && valid_id p.atom && p.atom.sort_tag = 1ul &&
  p.left.arg0 = p.factor.id && p.left.arg1 = p.atom.id &&
  ((p.third.id = p.left.arg2) ||
   (unary p.third 91ul && p.third.arg0 = p.factor.id))

let checked (p:request) (r:plan) =
  r.rule = 400ul && valid_id p.source && valid_id p.left && valid_id p.right &&
  p.source.parameters = 0ul && p.source.arg0 = p.left.id &&
  p.source.arg1 = p.right.id && p.left.sort_tag = 5ul && p.right.sort_tag = 1ul &&
  (if p.source.op = 100ul then
     p.source.arity = 3ul && same_sort p.left p.source && valid_id p.third &&
     p.source.arg2 = p.third.id && p.third.sort_tag = 1ul &&
     (((empty_seq p.left || negative p.right p.right0 ||
        nonpositive p.third p.bound ||
        (unit p.left && positive p.right p.right0) || past_end p) && empty_plan r) ||
      (is_zero p.right p.right0 &&
       ((unary p.third 91ul && p.third.arg0 = p.left.id) ||
        (unit p.left && positive p.third p.bound) ||
        covers_extract p) && selects r p.left))
   else if p.source.op = 101ul then
     p.source.arity = 2ul && same_sort p.left p.source &&
     (((empty_seq p.left || negative p.right p.right0 ||
        (unit p.left && positive p.right p.right0) || past_end p) && empty_plan r) ||
      (unit p.left && is_zero p.right p.right0 && selects r p.left))
   else if p.source.op = 102ul || p.source.op = 103ul then
     p.source.arity = 2ul && unit p.left && is_zero p.right p.right0 &&
     p.left.arg0 = p.factor.id && same_sort p.factor p.source && selects r p.factor
   else false)

let candidate (p:request) : plan =
  if p.source.op = 102ul || p.source.op = 103ul then existing 400ul p.factor.id
  else if is_zero p.right p.right0 &&
          ((p.source.op = 100ul &&
            ((unary p.third 91ul && p.third.arg0 = p.left.id) ||
             (unit p.left && positive p.third p.bound) ||
             covers_extract p)) ||
           (p.source.op = 101ul && unit p.left))
  then existing 400ul p.left.id
  else { (failed ()) with rule = 400ul; kind = 309ul }

let reduce (p:request) : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = candidate p in if checked p r then r else failed ()

let faithful (#a:Type) (p:request) (v:U.t -> GTot (list a))
             (e:U.t -> GTot a) (n:U.t -> GTot int) : GTot prop =
  (empty_seq p.left ==> v p.left.id == []) /\
  (unit p.left ==> v p.left.id == [e p.factor.id]) /\
  (numeral p.right ==> n p.right.id = I.v p.right.number) /\
  (numeral p.third ==> n p.third.id = I.v p.third.number) /\
  (negated p.right p.right0 ==> n p.right.id = - (I.v p.right0.number)) /\
  (negated p.third p.bound ==> n p.third.id = - (I.v p.bound.number)) /\
  (unary p.third 91ul /\ p.third.arg0 = p.left.id ==>
     n p.third.id = Q.len (v p.left.id)) /\
  (p.left.op = 100ul /\ p.left.arity = 3ul /\ p.left.parameters = 0ul /\
     p.left.arg0 = p.factor.id /\ p.left.arg1 = p.atom.id ==>
     v p.left.id == Q.extract (v p.factor.id) (n p.atom.id) (n p.left.arg2)) /\
  (unary p.third 91ul /\ p.third.arg0 = p.factor.id ==>
     n p.third.id = Q.len (v p.factor.id)) /\
  (source_length p p.right ==> n p.right.id = Q.len (v p.left.id)) /\
  (source_length p p.right0 ==> n p.right0.id = Q.len (v p.left.id)) /\
  (source_length p p.right1 ==> n p.right1.id = Q.len (v p.left.id)) /\
  (numeral p.right0 ==> n p.right0.id = I.v p.right0.number) /\
  (numeral p.right1 ==> n p.right1.id = I.v p.right1.number) /\
  (binary p.right 3ul /\ p.right.arg0 = p.right0.id /\ p.right.arg1 = p.right1.id ==>
     n p.right.id = n p.right0.id * n p.right1.id)

let source_seq (#a:Type) (p:request) (v:U.t -> GTot (list a))
               (n:U.t -> GTot int) : GTot (list a) =
  if p.source.op = 100ul then Q.extract (v p.left.id) (n p.right.id) (n p.third.id)
  else Q.at (v p.left.id) (n p.right.id)
let plan_seq (#a:Type) (r:plan) (v:U.t -> GTot (list a)) : GTot (list a) =
  if r.kind = 309ul then [] else v r.result
let access (#a:Type) (s:list a) (i:int) : GTot (option a) =
  if i < 0 || i >= Q.len s then None else Some (Q.nth s i)

val lemma_sequence_sound (#a:Type) (p:request) (r:plan)
    (v:U.t -> GTot (list a)) (e:U.t -> GTot a) (n:U.t -> GTot int)
  : Lemma (requires checked p r /\ (p.source.op = 100ul \/ p.source.op = 101ul) /\
                    faithful p v e n)
          (ensures source_seq p v n == plan_seq r v)

val lemma_access_sound (#a:Type) (p:request) (r:plan)
    (v:U.t -> GTot (list a)) (e:U.t -> GTot a) (n:U.t -> GTot int)
  : Lemma (requires checked p r /\ (p.source.op = 102ul \/ p.source.op = 103ul) /\
                    faithful p v e n)
          (ensures access (v p.left.id) (n p.right.id) == Some (e r.result))
