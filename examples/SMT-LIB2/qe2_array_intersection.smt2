; Standalone qe2 benchmark for PR #12324.
; Expected projection: true (choose y = w = x).
(declare-const x (Array Int Bool))
(assert (exists ((y (Array Int Bool))
                 (w (Array Int Bool)))
  (= ((_ map and) y w) x)))
(apply qe2)
