module Z3.Arena.Seq.Singletons

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module R = Z3.Regex.Semantics
module W = Z3.Regex.Rewrites
module P = Z3.Regex.SingletonLaws
module Q = Z3.Seq.Rewrites

let lemma_sound (#a:eqtype) (p:request) (r:plan) (word:U.t -> GTot (list a))
    (language:U.t -> GTot (R.lang a)) (element:U.t -> GTot a) =
  if p.source.op = 98ul then W.lemma_concat_to_re (word p.factor.id) (word p.right0.id)
  else (
    P.lemma_reverse_to_re (word p.factor.id);
    Q.lemma_reverse_unit (element p.factor.arg0))
