(declare-fun tag ((Array Int Int)) Bool)
(assert (exists ((a (Array Int Int))) (and (tag a) (= (select a 0) 4))))
(assert (forall ((b (Array Int Int))) (! (=> (tag b) (distinct (select b 0) 4)) :pattern ((tag b)))))
(check-sat)
