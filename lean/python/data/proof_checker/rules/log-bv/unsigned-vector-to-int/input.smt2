(declare-const x (_ BitVec 3))
(assert (> (ubv_to_int x) 7))
(check-sat)
