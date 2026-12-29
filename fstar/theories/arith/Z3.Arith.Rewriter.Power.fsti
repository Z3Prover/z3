module Z3.Arith.Rewriter.Power

(*
   Companion module to theories/arith/Z3.Arith.Rewriter.fst: formalizes the exponent
   constant-folding and nested-power identities from mk_power_core in
   src/ast/rewriter/arith_rewriter.cpp. Split into its own file because
   combined verification together with the div/mod/abs lemmas is slow;
   each module verifies quickly on its own.
*)

open FStar.Real

let rec ipow (x:real) (n:nat) : real =
  if n = 0 then one else x *. ipow x (n - 1)

/// x^1 = x (mk_power_core's "y.is_one()" branch).
val power_one (x:real) : Lemma (ipow x 1 == x)

val power_zero (x:real) : Lemma (requires x =!= zero) (ensures ipow x 0 == one)

val power_zero_base (n:nat) : Lemma (requires n > 0) (ensures ipow zero n == zero)

val power_add (x:real) (m n:nat) :
  Lemma (ensures ipow x m *. ipow x n == ipow x (m + n))


val power_merge (x:real) (y1 y2:nat) :
  Lemma (ensures ipow (ipow x y1) y2 == ipow x (y1 * y2))
