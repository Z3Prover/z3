; hypothesis: a local hypothesis; checked inside the subproofs of the lemma row
(declare-const p Bool)
(declare-const q Bool)
(assert (xor p q))
(assert (= p q))
(check-sat)
