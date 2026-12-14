module Z3.Arena.Seq.Rewriter

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module I = FStar.Int32
module U = FStar.UInt32
module L = FStar.List.Tot.Base

(* Sequence/regex tags are 5/6; width carries the opaque sort identity. *)
let same_sort (n s:node) = valid_id n && n.sort_tag = s.sort_tag && n.width = s.width
let empty_seq (n:node) = n.op = 88ul && n.arity = 0ul
let empty_re (n:node) = n.op = 92ul && n.arity = 0ul
let full_re (n:node) = n.op = 93ul && n.arity = 0ul
let selects (r:plan) (n:node) = r.kind = 1ul && r.result = n.id
let re_constant (r:plan) (full:bool) =
  r.kind = 304ul && r.number = (if full then I.one else I.zero)
let length_constant (r:plan) (unit:bool) =
  r.kind = 302ul && r.number = (if unit then I.one else I.zero)

let checked (p:request) (r:plan) =
  r.rule = 400ul && valid_id p.source && valid_id p.left &&
  p.source.parameters = 0ul && p.source.arg0 = p.left.id &&
  (if p.source.sort_tag = 5ul && p.source.op = 90ul then
     same_sort p.left p.source &&
     ((p.source.arity = 1ul && selects r p.left) ||
      (p.source.arity = 2ul && same_sort p.right p.source && p.source.arg1 = p.right.id &&
       ((empty_seq p.left && selects r p.right) || (empty_seq p.right && selects r p.left))))
   else if p.source.sort_tag = 1ul && unary p.source 91ul && p.left.sort_tag = 5ul then
     (empty_seq p.left && length_constant r false) ||
     (unary p.left 89ul && length_constant r true)
   else if p.source.sort_tag = 6ul && same_sort p.left p.source then
     if unary p.source 96ul then
       (unary p.left 96ul && same_sort p.factor p.source &&
        p.left.arg0 = p.factor.id && selects r p.factor) ||
       (empty_re p.left && re_constant r true) || (full_re p.left && re_constant r false)
     else if p.source.arity = 2ul && same_sort p.right p.source && p.source.arg1 = p.right.id then
       if p.source.op = 94ul then
         ((empty_re p.left || p.left.id = p.right.id) && selects r p.right) ||
         (empty_re p.right && selects r p.left) ||
         (full_re p.left && selects r p.left) || (full_re p.right && selects r p.right)
       else if p.source.op = 95ul then
         ((full_re p.left || p.left.id = p.right.id) && selects r p.right) ||
         (full_re p.right && selects r p.left) ||
         (empty_re p.left && selects r p.left) || (empty_re p.right && selects r p.right)
       else if p.source.op = 97ul then
         ((p.left.id = p.right.id || empty_re p.left || full_re p.right) && re_constant r false) ||
         (empty_re p.right && selects r p.left)
       else false
     else false
   else false)

let constant (kind:U.t) (one:bool) : plan =
  { (failed ()) with rule = 400ul; kind = kind; number = (if one then I.one else I.zero) }

let candidate (p:request) : plan =
  if p.source.op = 90ul then
    existing 400ul (if p.source.arity <> 1ul && empty_seq p.left then p.right.id else p.left.id)
  else if p.source.op = 91ul then constant 302ul (unary p.left 89ul)
  else if p.source.op = 96ul then
    if unary p.left 96ul then existing 400ul p.factor.id else constant 304ul (empty_re p.left)
  else if p.source.op = 94ul then
    existing 400ul (if empty_re p.left || full_re p.right || p.left.id = p.right.id
                   then p.right.id else p.left.id)
  else if p.source.op = 95ul then
    existing 400ul (if full_re p.left || empty_re p.right || p.left.id = p.right.id
                   then p.right.id else p.left.id)
  else if p.source.op = 97ul then
    if empty_re p.right && not (empty_re p.left) && p.left.id <> p.right.id
    then existing 400ul p.left.id else constant 304ul false
  else failed ()

let reduce (p:request) : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  let r = candidate p in if checked p r then r else failed ()

let faithful_seq (#a:Type) (p:request) (v:U.t -> GTot (list a)) : GTot prop =
  (empty_seq p.left ==> v p.left.id == []) /\
  (empty_seq p.right ==> v p.right.id == []) /\
  (unary p.left 89ul ==> L.length (v p.left.id) = 1)

val lemma_concat_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a))
  : Lemma (requires checked p r /\ p.source.sort_tag = 5ul /\ faithful_seq p v)
          (ensures (if p.source.arity = 1ul then v p.left.id
                    else L.append (v p.left.id) (v p.right.id)) == v r.result)

val lemma_length_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a))
  : Lemma (requires checked p r /\ p.source.sort_tag = 1ul /\ faithful_seq p v)
          (ensures L.length (v p.left.id) = I.v r.number)

(* Membership at any fixed word; pointwise equality establishes language equality. *)
let faithful_re (p:request) (v:U.t -> GTot bool) : GTot prop =
  (empty_re p.left ==> not (v p.left.id)) /\ (full_re p.left ==> v p.left.id) /\
  (empty_re p.right ==> not (v p.right.id)) /\ (full_re p.right ==> v p.right.id) /\
  (unary p.left 96ul ==> v p.left.id = not (v p.factor.id))

let source_re (p:request) (v:U.t -> GTot bool) : GTot bool =
  if p.source.op = 96ul then not (v p.left.id)
  else if p.source.op = 94ul then v p.left.id || v p.right.id
  else if p.source.op = 95ul then v p.left.id && v p.right.id
  else v p.left.id && not (v p.right.id)

let plan_re (r:plan) (v:U.t -> GTot bool) : GTot bool =
  if r.kind = 1ul then v r.result else r.number = I.one

val lemma_regex_sound (p:request) (r:plan) (v:U.t -> GTot bool)
  : Lemma (requires checked p r /\ p.source.sort_tag = 6ul /\ faithful_re p v)
          (ensures source_re p v = plan_re r v)
