(declare-const n Int)
(assert (= (mod n 2) 0))
(assert ((_ bit2bool 0) ((_ int_to_bv 2) n)))
(check-sat)
