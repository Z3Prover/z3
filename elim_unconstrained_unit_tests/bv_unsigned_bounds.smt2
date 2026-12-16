; expected: sat
; arena-only: legacy elim-uncnstr2 produces an invalid model at these boundaries.
(set-option :produce-models true)
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(declare-const hi (_ BitVec 8))
(declare-const lo (_ BitVec 8))
(assert (bvule x hi))
(assert (= hi #xff))
(assert (bvule lo y))
(assert (= lo #x00))
(echo "arena")
(check-sat-using (then elim-unconstrained-arena smt))
(get-value ((bvule x hi) (= hi #xff) (bvule lo y) (= lo #x00)))
