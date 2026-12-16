module Z3.Arena.Seq.Rewriter

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module I = FStar.Int32
module U = FStar.UInt32
module L = FStar.List.Tot.Base
module B = Z3.Arena.Seq.Bounds
module A = Z3.Arena.Seq.AccessPrefix
module X = Z3.Arena.Seq.Lex
module P = Z3.Arena.Seq.Predicates
module C = Z3.Arena.Seq.Closures
module N = Z3.Arena.Seq.ClippedLength
module M = Z3.Arena.Seq.MapLength
module E = Z3.Arena.Seq.Reverse
module O = Z3.Arena.Seq.Loops
module K = Z3.Arena.Seq.StarClosures
module T = Z3.Arena.Seq.Singletons
module Y = Z3.Arena.Seq.Cancellation
module Z = Z3.Arena.Seq.Replacements
module F = Z3.Arena.Seq.Decimal
module D = Z3.Arena.Seq.Derivatives
module Q = Z3.Seq.Semantics
module J = Z3.Seq.Search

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
let complement_link (s n child:node) =
  unary n 96ul && same_sort n s && same_sort child s && n.arg0 = child.id
let complements (p:request) =
  (complement_link p.source p.left p.factor && p.factor.id = p.right.id) ||
  (complement_link p.source p.right p.right0 && p.right0.id = p.left.id)
let unary_plan (r:plan) (n:node) = r.kind = 305ul && r.operand = n.id
let binary_plan (r:plan) (op:U.t) (x y:node) =
  r.kind = 306ul && r.opcode = op && r.operand = x.id && r.second = y.id
let demorgan_plan (p:request) (r:plan) =
  (binary p.left 94ul || binary p.left 95ul) &&
  same_sort p.factor p.source && same_sort p.atom p.source &&
  p.left.arg0 = p.factor.id && p.left.arg1 = p.atom.id &&
  r.kind = 307ul && r.opcode = (if p.left.op = 94ul then 95ul else 94ul) &&
  r.operand = p.factor.id && r.second = p.atom.id

let short_piece (n:node) =
  (empty_seq n && U.lte n.parameters 1ul) || unary n 89ul
let compact_length (p:request) : option I.t =
  if p.source.width <> 0ul || not (same_sort p.factor p.left) ||
     p.left.arg0 <> p.factor.id || not (short_piece p.factor) then None
  else if binary p.left 90ul && same_sort p.atom p.left &&
          p.left.arg1 = p.atom.id && short_piece p.atom then
    Some (if unary p.factor 89ul && unary p.atom 89ul then 2l
          else if unary p.factor 89ul || unary p.atom 89ul then I.one else I.zero)
  else if binary p.left 112ul && valid_id p.atom && literal p.atom &&
          p.atom.width = 0ul && p.left.arg1 = p.atom.id then
    Some (if empty_seq p.factor || I.lte p.atom.number I.zero then I.zero else p.atom.number)
  else None
let compact_checked (p:request) (r:plan) =
  r.rule = 400ul && r.kind = 302ul && unary p.source 91ul &&
  p.source.sort_tag = 1ul && valid_id p.source && valid_id p.left &&
  p.source.arg0 = p.left.id && p.left.sort_tag = 5ul &&
  (match compact_length p with Some n -> r.number = n | _ -> false)
let compact_reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ compact_checked p r} =
  if not (unary p.source 91ul) then failed () else
  match compact_length p with
  | Some n ->
    let r = { (failed ()) with rule = 400ul; kind = 302ul; number = n } in
    if compact_checked p r then r else failed ()
  | None -> failed ()

let search_value (p:request) : option I.t =
  if p.source.op = 114ul && p.left.id = p.right.id then Some I.zero
  else if p.source.op = 113ul && valid_id p.third && literal p.third &&
          p.third.width = 0ul && p.source.arg2 = p.third.id then
    if I.lt p.third.number I.zero then Some (-1l)
    else if p.left.id = p.right.id then
      Some (if p.third.number = I.zero then I.zero else -1l)
    else if empty_seq p.right && U.lte p.right.parameters 1ul && p.third.number = I.zero
    then Some I.zero else None
  else None
let search_checked (p:request) (r:plan) =
  r.rule = 400ul && r.kind = 302ul && valid_id p.source &&
  valid_id p.left && same_sort p.right p.left && p.left.sort_tag = 5ul &&
  p.source.sort_tag = 1ul && p.source.width = 0ul && p.source.parameters = 0ul &&
  p.source.arg0 = p.left.id && p.source.arg1 = p.right.id &&
  ((p.source.op = 113ul && p.source.arity = 3ul) || binary p.source 114ul) &&
  (match search_value p with Some n -> r.number = n | _ -> false)
let search_reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ search_checked p r} =
  match search_value p with
  | Some n ->
    let r = { (failed ()) with rule = 400ul; kind = 302ul; number = n } in
    if search_checked p r then r else failed ()
  | None -> failed ()

let equality_checked (p:request) (r:plan) =
  r.rule = 400ul && r.kind = 4ul && r.number = I.zero &&
  valid_id p.source && binary p.source 51ul && p.source.sort_tag = 0ul &&
  p.source.width = 0ul && valid_id p.left && same_sort p.right p.left &&
  p.left.sort_tag = 5ul && p.source.arg0 = p.left.id && p.source.arg1 = p.right.id &&
  ((empty_seq p.left && U.lte p.left.parameters 1ul && unary p.right 89ul) ||
   (empty_seq p.right && U.lte p.right.parameters 1ul && unary p.left 89ul))
let equality_reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ equality_checked p r} =
  let r = { (failed ()) with rule = 400ul; kind = 4ul; number = I.zero } in
  if equality_checked p r then r else failed ()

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
       (empty_re p.left && re_constant r true) || (full_re p.left && re_constant r false) ||
       demorgan_plan p r
     else if p.source.arity = 2ul && same_sort p.right p.source && p.source.arg1 = p.right.id then
       if p.source.op = 94ul then
         ((empty_re p.left || p.left.id = p.right.id) && selects r p.right) ||
         (empty_re p.right && selects r p.left) ||
         (full_re p.left && selects r p.left) || (full_re p.right && selects r p.right) ||
         (complements p && re_constant r true)
       else if p.source.op = 95ul then
         ((full_re p.left || p.left.id = p.right.id) && selects r p.right) ||
         (full_re p.right && selects r p.left) ||
         (empty_re p.left && selects r p.left) || (empty_re p.right && selects r p.right) ||
         (complements p && re_constant r false)
       else if p.source.op = 97ul then
         ((p.left.id = p.right.id || empty_re p.left || full_re p.right) && re_constant r false) ||
         (empty_re p.right && selects r p.left) ||
         (r.kind = 308ul && r.operand = p.left.id && r.second = p.right.id)
       else if p.source.op = 99ul then
         (p.left.id = p.right.id && re_constant r false) ||
         (empty_re p.left && selects r p.right) || (empty_re p.right && selects r p.left) ||
         (full_re p.left && unary_plan r p.right) || (full_re p.right && unary_plan r p.left) ||
         (complement_link p.source p.left p.factor &&
          complement_link p.source p.right p.right0 && binary_plan r 99ul p.factor p.right0) ||
         (U.gt p.left.id p.right.id && binary_plan r 99ul p.right p.left)
       else false
     else false
   else false)

let constant (kind:U.t) (one:bool) : plan =
  { (failed ()) with rule = 400ul; kind = kind; number = (if one then I.one else I.zero) }
let construct (kind op:U.t) (x y:node) : plan =
  { (failed ()) with rule = 400ul; kind = kind; opcode = op; operand = x.id; second = y.id }

let candidate (p:request) : plan =
  if p.source.op = 90ul then
    existing 400ul (if p.source.arity <> 1ul && empty_seq p.left then p.right.id else p.left.id)
  else if p.source.op = 91ul then constant 302ul (unary p.left 89ul)
  else if p.source.op = 96ul then
    if unary p.left 96ul then existing 400ul p.factor.id
    else if binary p.left 94ul || binary p.left 95ul then
      construct 307ul (if p.left.op = 94ul then 95ul else 94ul) p.factor p.atom
    else constant 304ul (empty_re p.left)
  else if p.source.op = 94ul then
    if complements p then constant 304ul true
    else existing 400ul (if empty_re p.left || full_re p.right || p.left.id = p.right.id
                        then p.right.id else p.left.id)
  else if p.source.op = 95ul then
    if complements p then constant 304ul false
    else existing 400ul (if full_re p.left || empty_re p.right || p.left.id = p.right.id
                        then p.right.id else p.left.id)
  else if p.source.op = 97ul then
    if empty_re p.right && not (empty_re p.left) && p.left.id <> p.right.id
    then existing 400ul p.left.id
    else if p.left.id = p.right.id || empty_re p.left || full_re p.right
    then constant 304ul false
    else construct 308ul 95ul p.left p.right
  else if p.source.op = 99ul then
    if p.left.id = p.right.id then constant 304ul false
    else if empty_re p.left then existing 400ul p.right.id
    else if empty_re p.right then existing 400ul p.left.id
    else if full_re p.left then construct 305ul 96ul p.right p.right
    else if full_re p.right then construct 305ul 96ul p.left p.left
    else if complement_link p.source p.left p.factor &&
            complement_link p.source p.right p.right0 then construct 306ul 99ul p.factor p.right0
    else construct 306ul 99ul p.right p.left
  else failed ()

let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r \/ compact_checked p r \/ search_checked p r \/
           equality_checked p r \/
           B.checked p r \/ A.checked p r \/ X.checked p r \/ P.checked p r \/
           C.checked p r \/ N.checked p r \/ M.checked p r \/ E.checked p r \/ O.checked p r \/
           K.checked p r \/ K.membership_checked p r \/ K.union_membership_checked p r \/
           K.nonempty_checked p r \/ O.nonempty_checked p r \/ T.checked p r \/
           Y.checked p r \/ Z.checked p r \/ F.checked p r \/ D.checked p r} =
  let r = candidate p in
  if checked p r then r
  else let r = compact_reduce p in
    if r.kind <> 0ul then r
    else let r = search_reduce p in
    if r.kind <> 0ul then r
    else let r = equality_reduce p in
    if r.kind <> 0ul then r
    else let r = B.reduce p in
    if r.kind <> 0ul then r
    else let r = A.reduce p in
    if r.kind <> 0ul then r
    else let r = X.reduce p in
    if r.kind <> 0ul then r
    else let r = P.reduce p in
    if r.kind <> 0ul then r
    else let r = C.reduce p in
    if r.kind <> 0ul then r
    else let r = N.reduce p in
    if r.kind <> 0ul then r
    else let r = M.reduce p in
    if r.kind <> 0ul then r
    else let r = E.reduce p in
    if r.kind <> 0ul then r
    else let r = T.reduce p in
    if r.kind <> 0ul then r
    else let r = Y.reduce p in
    if r.kind <> 0ul then r
    else let r = Z.reduce p in
    if r.kind <> 0ul then r
    else let r = F.reduce p in
    if r.kind <> 0ul then r
    else let r = D.reduce p in
    if r.kind <> 0ul then r
    else let r = O.reduce p in if r.kind <> 0ul then r
    else let r = K.reduce p in if r.kind <> 0ul then r
    else let r = K.membership_reduce p in if r.kind <> 0ul then r
    else let r = K.union_membership_reduce p in if r.kind <> 0ul then r
    else let r = K.nonempty_reduce p in if r.kind <> 0ul then r else O.nonempty_reduce p

let faithful_seq (#a:Type) (p:request) (v:U.t -> GTot (list a)) : GTot prop =
  (empty_seq p.left ==> v p.left.id == []) /\
  (empty_seq p.right ==> v p.right.id == []) /\
  (unary p.left 89ul ==> L.length (v p.left.id) = 1)

let faithful_compact (#a:Type) (p:request) (v:U.t -> GTot (list a)) : GTot prop =
  (empty_seq p.factor ==> v p.factor.id == []) /\
  (empty_seq p.atom ==> v p.atom.id == []) /\
  (unary p.factor 89ul ==> L.length (v p.factor.id) = 1) /\
  (unary p.atom 89ul ==> L.length (v p.atom.id) = 1) /\
  (binary p.left 90ul ==>
    v p.left.id == Q.concat (v p.factor.id) (v p.atom.id)) /\
  (binary p.left 112ul /\ literal p.atom ==>
    v p.left.id == Q.power (v p.factor.id) (I.v p.atom.number))

val lemma_concat_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a))
  : Lemma (requires checked p r /\ p.source.sort_tag = 5ul /\ faithful_seq p v)
          (ensures (if p.source.arity = 1ul then v p.left.id
                    else L.append (v p.left.id) (v p.right.id)) == v r.result)

val lemma_length_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a))
  : Lemma (requires checked p r /\ p.source.sort_tag = 1ul /\ faithful_seq p v)
          (ensures L.length (v p.left.id) = I.v r.number)

val lemma_compact_length_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a))
  : Lemma (requires compact_checked p r /\ faithful_compact p v)
          (ensures L.length (v p.left.id) = I.v r.number)

let search_source (#a:Type) (p:request) (v:U.t -> GTot (list a)) : GTot int =
  if p.source.op = 113ul then J.semantic_index (v p.left.id) (v p.right.id) (I.v p.third.number)
  else J.semantic_last (v p.left.id) (v p.right.id)
val lemma_search_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a))
  : Lemma (requires search_checked p r /\ (empty_seq p.right ==> v p.right.id == []))
          (ensures search_source p v == I.v r.number)

let faithful_equality (#a:Type) (p:request) (v:U.t -> GTot (list a)) : GTot prop =
  (empty_seq p.left ==> v p.left.id == []) /\
  (empty_seq p.right ==> v p.right.id == []) /\
  (unary p.left 89ul ==> L.length (v p.left.id) = 1) /\
  (unary p.right 89ul ==> L.length (v p.right.id) = 1)
val lemma_equality_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a))
  : Lemma (requires equality_checked p r /\ faithful_equality p v)
          (ensures (v p.left.id == v p.right.id <==> r.number = I.one))

(* Membership at any fixed word; pointwise equality establishes language equality. *)
let faithful_re (p:request) (v:U.t -> GTot bool) : GTot prop =
  (empty_re p.left ==> not (v p.left.id)) /\ (full_re p.left ==> v p.left.id) /\
  (empty_re p.right ==> not (v p.right.id)) /\ (full_re p.right ==> v p.right.id) /\
  (unary p.left 96ul ==> v p.left.id = not (v p.factor.id)) /\
  (unary p.right 96ul ==> v p.right.id = not (v p.right0.id)) /\
  (binary p.left 94ul ==> v p.left.id = (v p.factor.id || v p.atom.id)) /\
  (binary p.left 95ul ==> v p.left.id = (v p.factor.id && v p.atom.id))

let source_re (p:request) (v:U.t -> GTot bool) : GTot bool =
  if p.source.op = 96ul then not (v p.left.id)
  else if p.source.op = 94ul then v p.left.id || v p.right.id
  else if p.source.op = 95ul then v p.left.id && v p.right.id
  else if p.source.op = 97ul then v p.left.id && not (v p.right.id)
  else v p.left.id <> v p.right.id

let binary_re (op:U.t) (x y:bool) : GTot bool =
  if op = 94ul then x || y else if op = 95ul then x && y else x <> y

let plan_re (r:plan) (v:U.t -> GTot bool) : GTot bool =
  if r.kind = 1ul then v r.result
  else if r.kind = 304ul then r.number = I.one
  else if r.kind = 305ul then not (v r.operand)
  else if r.kind = 306ul then binary_re r.opcode (v r.operand) (v r.second)
  else if r.kind = 307ul then binary_re r.opcode (not (v r.operand)) (not (v r.second))
  else v r.operand && not (v r.second)

val lemma_regex_sound (p:request) (r:plan) (v:U.t -> GTot bool)
  : Lemma (requires checked p r /\ p.source.sort_tag = 6ul /\ faithful_re p v)
          (ensures source_re p v = plan_re r v)
