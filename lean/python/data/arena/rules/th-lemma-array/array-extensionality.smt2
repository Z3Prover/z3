; th-lemma array: an array axiom: read over write, extensionality
(declare-const x Int)
(declare-const A (Array Int Int))
(assert (= A (store A x 1)))
(assert (not (= (select A x) 1)))
(check-sat)
