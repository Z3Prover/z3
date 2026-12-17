; th-lemma arith lp-input: an input bound of the LP solver's explanation
(declare-const x Int)
(assert (= (div x 2) 3))
(assert (< x 5))
(check-sat)
