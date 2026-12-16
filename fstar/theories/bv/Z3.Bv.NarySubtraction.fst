module Z3.Bv.NarySubtraction

module L = FStar.List.Tot
module M = FStar.Math.Lemmas
module S = Z3.Bv.Semantics
module U = FStar.UInt

let rec lemma_append (#n:pos) (first:S.bv n) (prefix suffix:list (S.bv n))
  : Lemma (fold first (L.append prefix suffix) ==
           fold (fold first prefix) suffix)
          (decreases prefix) =
  match prefix with
  | [] -> ()
  | x :: rest -> lemma_append (S.bvsub first x) rest suffix

let lemma_lowering (#n:pos) (x y:S.bv n) (rest:list (S.bv n))
  : Lemma (evaluate (x :: y :: rest) == fold (S.bvsub x y) rest) = ()

let lemma_binary (#n:pos) (x y:S.bv n)
  : Lemma (evaluate [x; y] == S.bvsub x y) = ()

let lemma_unary (#n:pos) (x:S.bv n)
  : Lemma (evaluate [x] == x) = ()

let rec lemma_fold_value (#n:pos) (first:S.bv n) (rest:list (S.bv n))
  : Lemma (fold first rest == (first - sum rest) % pow2 n)
          (decreases rest) =
  match rest with
  | [] -> ()
  | x :: tail ->
    lemma_fold_value (S.bvsub first x) tail;
    U.lemma_mod_sub_distr_l (first - x) (sum tail) (pow2 n)

let lemma_value (#n:pos) (x y:S.bv n) (rest:list (S.bv n))
  : Lemma (evaluate (x :: y :: rest) == (x - y - sum rest) % pow2 n) =
  lemma_fold_value x (y :: rest)

let lemma_tail_sum (#n:pos) (first:S.bv n) (rest:list (S.bv n))
  : Lemma (fold first rest == S.bvsub first (S.bv_of_int (sum rest))) =
  lemma_fold_value first rest;
  M.lemma_mod_sub_distr first (sum rest) (pow2 n)
