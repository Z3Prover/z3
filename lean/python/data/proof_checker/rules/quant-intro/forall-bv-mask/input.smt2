(declare-fun V ((_ BitVec 4)) Bool)
(assert (forall ((x (_ BitVec 4))) (V (bvand x #xf))))
(assert (not (V #x6)))
(check-sat)
