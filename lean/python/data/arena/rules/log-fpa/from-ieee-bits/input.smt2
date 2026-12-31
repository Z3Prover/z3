(declare-const b (_ BitVec 6))
(assert (= ((_ extract 4 2) b) #b111))
(assert (fp.isNormal ((_ to_fp 3 3) b)))
(check-sat)
