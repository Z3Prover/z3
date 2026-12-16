module Z3.Arena.Seq.Derivatives

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module R = Z3.Regex.Semantics
module Q = Z3.Seq.Semantics

let lemma_sound (#a:eqtype) (p:request) (r:plan) (word:U.t -> GTot (list a))
    (language:U.t -> GTot (R.lang a)) (element:U.t -> GTot a) =
  assert (Q.concat (word p.factor.id) (word p.atom.id) ==
    element p.left.id::word p.atom.id);
  assert (forall w. R.mem w (source p language element) <==>
    element p.left.id::w == element p.left.id::word p.atom.id)
