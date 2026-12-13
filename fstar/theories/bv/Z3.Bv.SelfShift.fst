module Z3.Bv.SelfShift

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module K = Z3.Bv.Bitwise
module M = FStar.Math.Lemmas
module N = Z3.Bv.NumericBits
module S = Z3.Bv.Slice
module U = FStar.UInt

let lemma_width a b =
  if rewrite a = Some b then (match parts a with Some _ -> () | None -> ())
  else (match parts b with Some _ -> () | None -> ())

private let lemma_bit (number:expr -> GTot int) (e x:expr) (w:pos) (k:nat{k < w})
  : Lemma (requires S.model number /\ D.scoped [] e /\
                    S.classify e == Some (w, S.VariableShift S.LogicalRight w x x))
          (ensures not (K.bit (number e) k))
  =
  S.lemma_classify e w (S.VariableShift S.LogicalRight w x x);
  assert (BV.range_model number);
  assert (0 <= number x /\ number x < pow2 w);
  M.small_mod (number x) (pow2 w);
  assert (U.to_uint_t w (number x) == number x);
  assert (K.bit (number e) k == S.primitive number k (S.VariableShift S.LogicalRight w x x));
  if k + number x < w then (
    N.lemma_power_grows (number x);
    M.pow2_le_compat (k + number x) (number x);
    N.lemma_small_bit (number x) (k + number x))

private let lemma_zero (number:expr -> GTot int) (e x:expr) (w:pos)
  : Lemma (requires S.model number /\ D.scoped [] e /\
                    S.classify e == Some (w, S.VariableShift S.LogicalRight w x x))
          (ensures number e == 0)
  =
  S.lemma_classify e w (S.VariableShift S.LogicalRight w x x);
  let at (k:nat) : Lemma (k < w ==> K.bit (number e) k == K.bit 0 k) =
    if k < w then (
      lemma_bit number e x w k;
      N.lemma_small_bit 0 k) in
  FStar.Classical.forall_intro at;
  N.lemma_equal_numbers w (number e) 0

private let lemma_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires BV.word_model number truth /\ S.model number /\ D.scoped [] e /\
                    rewrite e == Some result)
          (ensures get_sort e == get_sort result /\ number e == number result)
  =
  match S.classify e with
  | Some (w, S.VariableShift S.LogicalRight v amount x) ->
    lemma_zero number e x w;
    BV.lemma_literal number truth w 0
  | _ -> ()

let lemma_check number truth a b =
  if rewrite a = Some b then lemma_rewrite number truth a b
  else lemma_rewrite number truth b a
