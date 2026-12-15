module Z3.Regex.ClosureLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module R = Z3.Regex.Semantics

val lemma_star_congr (#a:eqtype) (l k:R.lang a)
  : Lemma (requires R.equiv l k)
          (ensures R.equiv (R.re_star l) (R.re_star k))
val lemma_star_union_plus (#a:eqtype) (l k:R.lang a)
  : Lemma (R.equiv (R.re_star (R.re_union (R.re_plus l) k))
                  (R.re_star (R.re_union l k)))
val lemma_star_full_prefix (#a:eqtype) (l:R.lang a)
  : Lemma (R.equiv (R.re_star (R.re_concat R.re_full l))
                  (R.re_union (R.re_to_re []) (R.re_concat R.re_full l)))
