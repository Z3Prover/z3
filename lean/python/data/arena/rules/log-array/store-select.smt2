; log array: an array axiom: read over write, extensionality
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(declare-const A (Array Int Int))
(assert (= (select (store A x y) z) 5))
(assert (= x z))
(assert (not (= y 5)))
(check-sat)
