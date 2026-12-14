module Z3.Arena.Seq.Bounds

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module Q = Z3.Seq.Semantics
module T = Z3.Seq.TraversalLaws

let rec lemma_full (#a:Type) (s:list a)
  : Lemma (Q.extract_nat s 0 (Q.len s) == s) =
  match s with [] -> () | _::tail -> lemma_full tail

let rec lemma_extract_past (#a:Type) (s:list a) (i:nat) (n:nat)
  : Lemma (requires i >= Q.len s) (ensures Q.extract_nat s i n == []) =
  match s with [] -> () | _ :: rest -> lemma_extract_past rest (i - 1) n

let lemma_past_end (#a:Type) (p:request) (v:U.t -> GTot (list a))
    (e:U.t -> GTot a) (n:U.t -> GTot int)
  : Lemma (requires faithful p v e n /\ past_end p)
          (ensures n p.right.id >= Q.len (v p.left.id)) =
  if source_length p p.right then ()
  else if numeral p.right0 && FStar.Int32.gt p.right0.number FStar.Int32.zero
  then ()
  else ()

let lemma_sequence_sound (#a:Type) (p:request) (r:plan)
    (v:U.t -> GTot (list a)) (e:U.t -> GTot a) (n:U.t -> GTot int)
  : Lemma (requires checked p r /\ (p.source.op = 100ul \/ p.source.op = 101ul) /\
                    faithful p v e n)
          (ensures source_seq p v n == plan_seq r v) =
  if p.source.op = 100ul && r.kind = 1ul then (
    if covers_extract p then
      T.lemma_extract_outer (v p.factor.id) (n p.atom.id) (n p.left.arg2) (n p.third.id)
    else lemma_full (v p.left.id))
  else if past_end p then (
    lemma_past_end p v e n;
    if p.source.op = 100ul && n p.third.id > 0 then
      lemma_extract_past (v p.left.id) (n p.right.id) (n p.third.id))
  else ()

let lemma_access_sound (#a:Type) (p:request) (r:plan)
    (v:U.t -> GTot (list a)) (e:U.t -> GTot a) (n:U.t -> GTot int)
  : Lemma (requires checked p r /\ (p.source.op = 102ul \/ p.source.op = 103ul) /\
                    faithful p v e n)
          (ensures access (v p.left.id) (n p.right.id) == Some (e r.result)) = ()
