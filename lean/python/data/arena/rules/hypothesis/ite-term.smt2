; hypothesis: a local hypothesis; checked inside the subproofs of the lemma row
(declare-const p Bool)
(declare-const x Int)
(declare-const y Int)
(assert (> (ite p x y) 3))
(assert (< x 0))
(assert (< y 0))
(check-sat)
