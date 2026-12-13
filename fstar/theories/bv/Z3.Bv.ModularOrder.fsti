module Z3.Bv.ModularOrder

#set-options "--fuel 0 --ifuel 0 --z3rlimit 10"

val lemma_add (modulus:pos) (a:nat{a < modulus}) (b:nat{b < modulus})
  : Lemma (((a + b) % modulus == (if a + b < modulus then a + b else a + b - modulus)) /\
           ((a <= (a + b) % modulus) <==> a + b < modulus))

val lemma_subtract (modulus:pos) (a:nat{a < modulus}) (delta:nat{delta < modulus})
  : Lemma (((a - delta) % modulus <= a) <==> delta <= a)

val lemma_offsets (modulus:pos) (x:nat{x < modulus}) (lo:nat{lo < modulus}) (hi:nat{hi < modulus})
  : Lemma (((x + lo) % modulus <= (x + hi) % modulus) <==>
           (if lo <= hi then x < modulus - hi \/ modulus - lo <= x
            else modulus - lo <= x /\ x < modulus - hi))

val lemma_difference (modulus:pos) (x:int) (lo:nat{lo < modulus}) (hi:nat{lo <= hi /\ hi < modulus})
  : Lemma (((x + lo) % modulus <= (x + hi) % modulus) <==>
           hi - lo <= (x + hi) % modulus)
