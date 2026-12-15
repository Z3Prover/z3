module Z3.Arena.Seq.AccessPrefix

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module I = FStar.Int32
module B = Z3.Arena.Seq.Bounds
module Q = Z3.Seq.Semantics

let lemma_concat_pair (#a:Type) (x y:a) (tail:Q.seq a)
  : Lemma (Q.concat [x] (Q.concat [y] tail) == x :: y :: tail) =
  assert_norm (Q.concat [x] (Q.concat [y] tail) == x :: y :: tail)

let lemma_access_pair (#a:Type) (x y:a) (tail:Q.seq a)
  : Lemma (B.access (x :: y :: tail) 1 == Some y) =
  ()

let lemma_sound (#a:Type) (p:request) (r:plan)
    (v:FStar.UInt32.t -> GTot (Q.seq a)) (element:FStar.UInt32.t -> GTot a) =
  if p.atom.op = 90ul then (
    lemma_concat_pair (element p.factor.arg0) (element p.bound.id) (v p.right0.id);
    lemma_access_pair (element p.factor.arg0) (element p.bound.id) (v p.right0.id)
  ) else if p.left.arity = 2ul then (
    lemma_concat_pair (element p.factor.arg0) (element p.bound.id) [];
    lemma_access_pair (element p.factor.arg0) (element p.bound.id) []
  ) else (
    lemma_concat_pair (element p.factor.arg0) (element p.bound.id) (v p.third.id);
    lemma_access_pair (element p.factor.arg0) (element p.bound.id) (v p.third.id)
  )
