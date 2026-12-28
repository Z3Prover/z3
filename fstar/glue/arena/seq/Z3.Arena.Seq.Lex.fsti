module Z3.Arena.Seq.Lex

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module I = FStar.Int32
module U = FStar.UInt32
module K = Z3.Seq.Character

let empty (n:node) =
  n.op = 88ul && n.arity = 0ul && U.lte n.parameters 1ul
let result (p:request) : option I.t =
  if p.source.op = 115ul && (p.left.id = p.right.id || empty p.right)
  then Some I.zero
  else if p.source.op = 116ul && p.left.id = p.right.id then Some I.one
  else None
let checked (p:request) (r:plan) =
  r.rule = 400ul && r.kind = 4ul &&
  valid_id p.source && valid_id p.left && valid_id p.right &&
  (binary p.source 115ul || binary p.source 116ul) &&
  p.source.sort_tag = 0ul && p.source.width = 0ul &&
  p.left.sort_tag = 5ul && p.right.sort_tag = 5ul &&
  p.left.width = p.right.width &&
  p.source.arg0 = p.left.id && p.source.arg1 = p.right.id &&
  (match result p with Some n -> r.number = n | _ -> false)
let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/ checked p r} =
  match result p with
  | Some n ->
    let r = { (failed ()) with rule = 400ul; kind = 4ul; number = n } in
    if checked p r then r else failed ()
  | None -> failed ()
let faithful (p:request) (v:U.t -> GTot (list int)) : GTot prop =
  empty p.right ==> v p.right.id == []
let source (p:request) (v:U.t -> GTot (list int)) : GTot bool =
  if p.source.op = 115ul then K.less (v p.left.id) (v p.right.id)
  else K.less_equal (v p.left.id) (v p.right.id)

val lemma_sound (p:request) (r:plan) (v:U.t -> GTot (list int))
  : Lemma (requires checked p r /\ faithful p v)
          (ensures source p v == (r.number = I.one))
