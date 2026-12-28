module Z3.Arena.Bool.Choice

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

module U = FStar.UInt32
module B = Z3.Arena.Pb.Rewriter

let lemma_selector (p:B.packet) (x y z:bool)
  : Lemma (requires B.check p)
          (ensures selector p false x y z == selector p true x y z) =
  let _ = B.check p in ()

let lemma_selected (p:packet) (x y z:bool)
  : Lemma (requires B.check p.first /\ B.check p.second /\ B.check p.third)
          (ensures selected p false x y z == selected p true x y z) =
  lemma_selector p.first x y z;
  lemma_selector p.second x y z;
  lemma_selector p.third x y z

let lemma_choice (#a:Type0) (m:interpretation a) (p:packet) (x y z:bool)
  : Lemma (requires B.check p.first /\ B.check p.second /\ B.check p.third)
          (ensures choice m p false x y z == choice m p true x y z) =
  lemma_selected p x y z

let lemma_literals (a b:node)
  : Lemma (literal_equal a b == (literal_value a=literal_value b)) =
  if a.negative then (if b.negative then () else ())
  else (if b.negative then () else ())

let lemma_boolean_distinct (a b c:bool)
  : Lemma (not (a<>b && a<>c && b<>c)) =
  if a then (if b then () else (if c then () else ()))
  else (if b then (if c then () else ()) else ())

let lemma_check #a (m:interpretation a) (p:packet) (x y z:bool) =
  if p.source.kind=1ul then lemma_choice m p x y z
  else if p.source.kind=2ul then lemma_selected p x y z
  else if p.source.op=2ul then (
    if p.source.arg0<>p.source.arg1 then lemma_literals p.left p.right)
  else if p.source.input_kind=0ul then
    lemma_boolean_distinct (m.boolean p.source.arg0) (m.boolean p.source.arg1) (m.boolean p.source.arg2)
  else ()
