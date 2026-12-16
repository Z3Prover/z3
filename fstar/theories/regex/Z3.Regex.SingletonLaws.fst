module Z3.Regex.SingletonLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module R = Z3.Regex.Semantics
module Q = Z3.Seq.Semantics
module C = FStar.Classical

let lemma_reverse_to_re (#a:eqtype) (w:Q.seq a) =
  let pointwise (x:Q.seq a)
    : Lemma (R.mem x (R.re_reverse (R.re_to_re w)) <==>
        R.mem x (R.re_to_re (Q.reverse w))) =
    R.lemma_reverse_reverse x;
    R.lemma_reverse_reverse w in
  C.forall_intro pointwise
