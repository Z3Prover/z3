module Z3.Arith.Swine.Prime

(* Uses the checked library's ordinary divisibility-based definition of
   primality and Euclid's theorem, not a zero-divisor-free axiom.
   Checked by the parent WSL F* session; see ZWINE_NFV_REPORT.md. *)
module P = Z3.Arith.Swine.Power
module R = Z3.Arith.Swine.Refinements
module E = FStar.Math.Euclid

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10"

val prime_power (p:int{E.is_prime p}) (x:int) (n:nat)
  : Lemma
      (ensures (P.power x n % p == 0) <==> (x % p == 0 /\ n > 0))


val prime_clause_sound (p:int{E.is_prime p}) (x y:int)
  : Lemma (R.prime_clause x y p)
