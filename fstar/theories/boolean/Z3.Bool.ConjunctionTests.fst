module Z3.Bool.ConjunctionTests

module Q = Z3.Bool.TruthTable
module C = Z3.Bool.Conjunction

let a : Q.formula int = Q.Atom 0
let b : Q.formula int = Q.Atom 1
let c : Q.formula int = Q.Atom 2

let lemma_cases () : Lemma True =
  assert_norm (C.equivalent
    (Q.Nary Q.And [a; Q.Nary Q.And [b; a]; Q.Eq c c; Q.Bool true])
    (Q.Nary Q.And [b; a]));
  assert_norm (not (C.equivalent (Q.Nary Q.And [a; b]) a));
  assert_norm (not (C.equivalent (Q.Nary Q.And [a; b]) (Q.Nary Q.Or [a; b])));
  assert_norm (not (C.equivalent (Q.Nary Q.And [a; Q.Eq b c]) a))
