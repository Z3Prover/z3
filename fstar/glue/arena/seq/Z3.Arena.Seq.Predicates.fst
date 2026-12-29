module Z3.Arena.Seq.Predicates

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module Q = Z3.Seq.Semantics
module P = Z3.Seq.PredicateLaws
module R = Z3.Seq.SelfReplacementLaws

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

let rec lemma_extract_prefix (#a:Type) (s:list a) (n:nat)
  : Lemma (Q.semantic_prefix (Q.extract_nat s 0 n) s == true) =
  match s with
  | [] -> ()
  | _ :: rest -> if n > 0 then lemma_extract_prefix rest (n - 1)

let rec lemma_contains_extract_nat (#a:Type) (s:list a) (i n:nat)
  : Lemma (Q.semantic_contains s (Q.extract_nat s i n) == true)
          (decreases s) =
  match s with
  | [] -> ()
  | _ :: rest ->
    if i > 0 then lemma_contains_extract_nat rest (i - 1) n
    else lemma_extract_prefix s n

let lemma_contains_extract (#a:Type) (s:list a) (i n:int)
  : Lemma (Q.semantic_contains s (Q.extract s i n) == true) =
  if i >= 0 && n > 0 then lemma_contains_extract_nat s i n

let lemma_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a))
    (integer:U.t -> GTot int)
  : Lemma (requires checked p r /\ faithful p v integer)
          (ensures source p v <==> target r v) =
  if p.source.op = 104ul then ()
  else if p.source.op = 106ul then (
    if extracted p then
      lemma_contains_extract (v p.left.id) (integer p.right.arg1) (integer p.right.arg2);
    if front_pair p then
      P.lemma_contains_front_pair (v p.left.arg0) (v p.atom.arg0) (v p.atom.arg1);
    lemma_prefix_self (v p.left.id);
    lemma_prefix_empty (v p.right.id))
  else if p.source.op = 107ul then (
    if self_replaced p then R.lemma_boundaries (v p.factor.id) (v p.right.id);
    lemma_prefix_self (v p.left.id);
    lemma_prefix_empty (v p.left.id))
  else (
    if self_replaced p then R.lemma_boundaries (v p.factor.id) (v p.right.id);
    lemma_prefix_self (Q.reverse (v p.left.id));
    lemma_prefix_empty (Q.reverse (v p.left.id));
    lemma_reverse_empty (v p.left.id))
