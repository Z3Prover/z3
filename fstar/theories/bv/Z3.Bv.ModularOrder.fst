module Z3.Bv.ModularOrder

#set-options "--fuel 0 --ifuel 0 --z3rlimit 10"

module M = FStar.Math.Lemmas

let lemma_add modulus a b =
  if a + b < modulus then M.small_mod (a + b) modulus
  else (
    M.small_mod (a + b - modulus) modulus;
    M.lemma_mod_plus (a + b - modulus) 1 modulus)

let lemma_subtract modulus a delta =
  if delta <= a then M.small_mod (a - delta) modulus
  else (
    M.small_mod (a - delta + modulus) modulus;
    M.lemma_mod_plus (a - delta) 1 modulus)

let lemma_offsets modulus x lo hi =
  lemma_add modulus x lo;
  lemma_add modulus x hi;
  if lo <= hi then (
    if x < modulus - hi then ()
    else if x < modulus - lo then ()
    else ())
  else (
    if x < modulus - lo then ()
    else if x < modulus - hi then ()
    else ())

let lemma_difference modulus x lo hi =
  M.lemma_mod_lt (x + hi) modulus;
  M.lemma_mod_add_distr (lo - hi) (x + hi) modulus;
  lemma_subtract modulus ((x + hi) % modulus) (hi - lo)
