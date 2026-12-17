; log eq2bit: equal slices have equal bits
(declare-const a (_ BitVec 4))
(declare-const b (_ BitVec 4))
(declare-fun h ((_ BitVec 4)) Int)
(assert (= ((_ extract 0 0) a) ((_ extract 0 0) b)))
(assert (= ((_ extract 3 1) a) ((_ extract 3 1) b)))
(assert (not (= (h a) (h b))))
(check-sat)
