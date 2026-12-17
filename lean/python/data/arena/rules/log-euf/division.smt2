; log euf: an equality lemma by transitivity, without congruence
(declare-const x Int)
(assert (= (div x 2) 3))
(assert (< x 5))
(check-sat)
