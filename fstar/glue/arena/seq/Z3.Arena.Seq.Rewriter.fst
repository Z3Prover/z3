module Z3.Arena.Seq.Rewriter

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module I = FStar.Int32
module U = FStar.UInt32
module L = FStar.List.Tot.Base
module Q = Z3.Seq.Semantics
module J = Z3.Seq.Search

let rec lemma_append_empty (#a:Type) (s:list a) : Lemma (L.append s [] == s) =
  match s with
  | [] -> ()
  | _::tail -> lemma_append_empty tail

let lemma_concat_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a))
  : Lemma (requires checked p r /\ p.source.sort_tag = 5ul /\ faithful_seq p v)
          (ensures (if p.source.arity = 1ul then v p.left.id
                    else L.append (v p.left.id) (v p.right.id)) == v r.result) =
  lemma_append_empty (v p.left.id)

let rec lemma_concat_length (#a:Type) (s t:list a)
  : Lemma (L.length (Q.concat s t) == L.length s + L.length t) =
  match s with [] -> () | _ :: rest -> lemma_concat_length rest t

let rec lemma_power_length (#a:Type) (s:list a) (n:nat)
  : Lemma (L.length (Q.power_nat s n) == n * L.length s) =
  if n > 0 then (
    lemma_power_length s (n - 1);
    lemma_concat_length s (Q.power_nat s (n - 1)))

let lemma_length_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a))
  : Lemma (requires checked p r /\ p.source.sort_tag = 1ul /\ faithful_seq p v)
          (ensures L.length (v p.left.id) = I.v r.number) = ()

let lemma_compact_length_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a))
  : Lemma (requires compact_checked p r /\ faithful_compact p v)
          (ensures L.length (v p.left.id) = I.v r.number) =
  if binary p.left 90ul then lemma_concat_length (v p.factor.id) (v p.atom.id)
  else if binary p.left 112ul && I.v p.atom.number > 0 then
    lemma_power_length (v p.factor.id) (I.v p.atom.number)

let lemma_search_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a)) =
  if p.source.op = 114ul then J.lemma_last_self (v p.left.id)
  else if I.v p.third.number < 0 then ()
  else if p.left.id = p.right.id then J.lemma_index_self (v p.left.id) (I.v p.third.number)
  else J.lemma_index_empty (v p.left.id)

let lemma_equality_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a)) = ()

let lemma_regex_sound (p:request) (r:plan) (v:U.t -> GTot bool)
  : Lemma (requires checked p r /\ p.source.sort_tag = 6ul /\ faithful_re p v)
          (ensures source_re p v = plan_re r v) = ()
