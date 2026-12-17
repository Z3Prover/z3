; th-lemma arith: an arithmetic lemma without a hint
(declare-const x Int)
(assert (= (div x 2) 3))
(assert (< x 5))
(check-sat)
