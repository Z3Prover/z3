module Z3.Bv.NarySubtraction

module L = FStar.List.Tot
module S = Z3.Bv.Semantics

let rec fold (#n:pos) (first:S.bv n) (rest:list (S.bv n))
  : Tot (S.bv n) (decreases rest) =
  match rest with
  | [] -> first
  | next :: tail -> fold (S.bvsub first next) tail

(* Only the internal accumulator fold admits an empty tail, not evaluate. *)
let evaluate (#n:pos) (args:list (S.bv n){L.length args >= 2}) : S.bv n =
  match args with
  | first :: rest -> fold first rest
  | [] -> FStar.Pervasives.false_elim ()

let rec sum (#n:pos) (xs:list (S.bv n)) : Tot nat (decreases xs) =
  match xs with
  | [] -> 0
  | x :: rest -> x + sum rest

val lemma_append (#n:pos) (first:S.bv n) (prefix suffix:list (S.bv n))
  : Lemma (fold first (L.append prefix suffix) ==
           fold (fold first prefix) suffix)

val lemma_lowering (#n:pos) (x y:S.bv n) (rest:list (S.bv n))
  : Lemma (evaluate (x :: y :: rest) == fold (S.bvsub x y) rest)

val lemma_binary (#n:pos) (x y:S.bv n)
  : Lemma (evaluate [x; y] == S.bvsub x y)

val lemma_fold_value (#n:pos) (first:S.bv n) (rest:list (S.bv n))
  : Lemma (fold first rest == (first - sum rest) % pow2 n)

val lemma_value (#n:pos) (x y:S.bv n) (rest:list (S.bv n))
  : Lemma (evaluate (x :: y :: rest) == (x - y - sum rest) % pow2 n)

val lemma_tail_sum (#n:pos) (first:S.bv n) (rest:list (S.bv n))
  : Lemma (fold first rest == S.bvsub first (S.bv_of_int (sum rest)))
