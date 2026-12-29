module Z3.Arena.Seq.Loops

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module U = FStar.UInt32
module W = Z3.Regex.Rewrites
module N = Z3.Regex.LoopLaws
module R = Z3.Regex.Semantics
module P = Z3.Regex.RepetitionLaws

let lemma_sound (#a:eqtype) p r v =
  if U.gt p.source.high p.source.low then
    W.lemma_loop_empty_inverted (v p.left.id) (U.v p.source.high) (U.v p.source.low)
  else if p.source.high = 0ul && p.source.low = 0ul then W.lemma_loop_0_0 (v p.left.id)
  else if p.source.high = 1ul && p.source.low = 1ul then W.lemma_loop_1_1 (v p.left.id)
  else N.lemma_loop_empty #a (U.v p.source.high) (U.v p.source.low)

let lemma_zero_loop (#a:eqtype) (n child:Z3.Arena.Protocol.node)
    (v:U.t -> GTot (R.lang a))
  : Lemma (requires zero_loop n child)
    (ensures ~(R.equiv (loop_language n child v) R.re_empty)) =
  if n.parameters = 1ul then (
    P.lemma_unbounded_counted (v child.id) 0;
    P.lemma_zero_nonempty (v child.id) None)
  else (
    P.lemma_loop_counted (v child.id) 0 (U.v n.low);
    P.lemma_zero_nonempty (v child.id) (Some (U.v n.low)))

let lemma_nonempty_sound (#a:eqtype) p r v =
  if empty_node p.right && zero_loop p.left p.factor then
    lemma_zero_loop p.left p.factor v
  else lemma_zero_loop p.right p.right0 v
