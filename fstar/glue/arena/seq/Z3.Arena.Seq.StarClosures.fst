module Z3.Arena.Seq.StarClosures

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module W = Z3.Regex.Rewrites
module R = Z3.Regex.Semantics

let lemma_sound (#a:eqtype) p r v =
  if p.source.op = 109ul then W.lemma_re_star_allchar #a
  else W.lemma_re_plus_plus_idem (v p.factor.id)

let lemma_membership_sound (#a:eqtype) p r word language =
  if p.right.op = 109ul then
    FStar.Classical.exists_intro (fun n -> R.mem [] (R.re_pow (language p.right0.id) n)) 0

let lemma_union_membership_sound (#a:eqtype) p r word language = ()

let lemma_nonempty_sound (#a:eqtype) p r word language =
  let n, child = if empty_language_node p.right then p.left, p.factor else p.right, p.right0 in
  if n.op = 109ul then
    FStar.Classical.exists_intro (fun count -> R.mem [] (R.re_pow (language child.id) count)) 0
  else assert (R.mem (word child.id) (language n.id))
