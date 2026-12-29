module Z3.Arith.Integer.SmallQuotient

module DV = Z3.Arith.Integer.DivisionSoundness

let lemma_small_quotient (x d:int)
  : Lemma (requires 0 <= x /\ x < d)
          (ensures DV.quotient_of x d == 0) = ()
