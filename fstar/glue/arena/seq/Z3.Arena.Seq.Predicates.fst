module Z3.Arena.Seq.Predicates

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module Q = Z3.Seq.Semantics

let rec lemma_prefix_self (#a:Type) (s:list a)
  : Lemma (Q.semantic_prefix s s = true) =
  match s with [] -> () | _::tail -> lemma_prefix_self tail

let lemma_prefix_empty (#a:Type) (s:list a)
  : Lemma ((Q.semantic_prefix s [] = true) <==> (s == [])) =
  match s with [] -> () | _::_ -> ()

let lemma_concat_unit (#a:Type) (s:list a) (x:a)
  : Lemma (~ (Q.concat s [x] == [])) =
  match s with [] -> () | _::_ -> ()

let lemma_reverse_empty (#a:Type) (s:list a)
  : Lemma ((Q.reverse s == []) <==> (s == [])) =
  match s with [] -> () | x::tail -> lemma_concat_unit (Q.reverse tail) x

let lemma_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a))
  : Lemma (requires checked p r /\ faithful p v)
          (ensures source p v <==> target r v) =
  if p.source.op = 104ul then ()
  else if p.source.op = 106ul then (
    lemma_prefix_self (v p.left.id);
    lemma_prefix_empty (v p.right.id))
  else if p.source.op = 107ul then (
    lemma_prefix_self (v p.left.id);
    lemma_prefix_empty (v p.left.id))
  else (
    lemma_prefix_self (Q.reverse (v p.left.id));
    lemma_prefix_empty (Q.reverse (v p.left.id));
    lemma_reverse_empty (v p.left.id))
