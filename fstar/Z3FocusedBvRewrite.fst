module Z3FocusedBvRewrite

#set-options "--fuel 2 --ifuel 1 --z3rlimit 100"

open Z3AstTheory
open Z3ValueTheory
open Z3ResolutionProofTheory
module BV = Z3BvLemma
module N = Z3BvAddNormalize

let model (i:interpretation value) : prop =
  (exists (project:pos -> value -> int). BV.bv_model i project) /\
  Z3BooleanRewrite.boolean_rewrite_model i /\ Z3ArrayRewrite.term_ite_sound i

let check (a b:expr) : bool =
  if not (Some? (expression_budget 512 a) && Some? (expression_budget 512 b)) then false
  else BV.rewrite a = Some b || BV.rewrite b = Some a || N.equivalent a b

let lemma_check (i:interpretation value) (rho:env value) (a b:expr)
  : Lemma (requires model i /\ check a b) (ensures eval i a rho == eval i b rho) =
  let aux (project:pos -> value -> int)
    : Lemma (requires BV.bv_model i project) (ensures eval i a rho == eval i b rho) =
    if BV.rewrite a = Some b then BV.lemma_rewrite i rho project a b
    else if BV.rewrite b = Some a then BV.lemma_rewrite i rho project b a
    else N.lemma_equivalent a b i rho project in
  FStar.Classical.exists_elim (eval i a rho == eval i b rho)
    #(pos -> value -> int) #(fun project -> BV.bv_model i project) () (fun project -> aux project)
