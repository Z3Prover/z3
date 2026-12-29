module Z3.Regex.SingletonLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module R = Z3.Regex.Semantics
module Q = Z3.Seq.Semantics

val lemma_reverse_to_re (#a:eqtype) (w:Q.seq a)
  : Lemma (R.equiv (R.re_reverse (R.re_to_re w)) (R.re_to_re (Q.reverse w)))
