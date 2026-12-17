; log datatype: a cons is not nil
(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))
(declare-const l L)
(assert ((_ is cons) l))
(assert (= (tl l) nil))
(assert (= l nil))
(check-sat)
