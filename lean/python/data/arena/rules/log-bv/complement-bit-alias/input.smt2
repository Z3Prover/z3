(declare-const x (_ BitVec 3))
(assert ((_ bit2bool 0) (bvnot x)))
(assert ((_ bit2bool 0) x))
(check-sat)
