; hypothesis: a local hypothesis; checked inside the subproofs of the lemma row
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(assert (xor p q))
(assert (xor q r))
(assert (xor p r))
(check-sat)
