module Z3.Arena.Seq.Rewriter

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module I = FStar.Int32
module U = FStar.UInt32
module L = FStar.List.Tot.Base

let rec lemma_append_empty (#a:Type) (s:list a) : Lemma (L.append s [] == s) =
  match s with
  | [] -> ()
  | _::tail -> lemma_append_empty tail

let lemma_concat_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a))
  : Lemma (requires checked p r /\ p.source.sort_tag = 5ul /\ faithful_seq p v)
          (ensures (if p.source.arity = 1ul then v p.left.id
                    else L.append (v p.left.id) (v p.right.id)) == v r.result) =
  lemma_append_empty (v p.left.id)

let lemma_length_sound (#a:Type) (p:request) (r:plan) (v:U.t -> GTot (list a))
  : Lemma (requires checked p r /\ p.source.sort_tag = 1ul /\ faithful_seq p v)
          (ensures L.length (v p.left.id) = I.v r.number) = ()

let lemma_regex_sound (p:request) (r:plan) (v:U.t -> GTot bool)
  : Lemma (requires checked p r /\ p.source.sort_tag = 6ul /\ faithful_re p v)
          (ensures source_re p v = plan_re r v) = ()
