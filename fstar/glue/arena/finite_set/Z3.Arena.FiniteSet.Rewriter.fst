module Z3.Arena.FiniteSet.Rewriter

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32

let lemma_set_sound (#a:Type0) (p:request) (r:plan) (v:U.t -> a -> GTot bool)
                    (eq:a -> a -> GTot bool) (element:U.t -> GTot a) (x:a)
  : Lemma (requires checked p r /\ p.source.sort_tag = 7ul /\ faithful p v eq element)
          (ensures source_set p v x = target_set r v x) = ()

let lemma_subset_sound (#a:Type0) (p:request) (r:plan) (v:U.t -> a -> GTot bool)
                       (eq:a -> a -> GTot bool) (element:U.t -> GTot a)
  : Lemma (requires checked p r /\ p.source.op = 125ul /\ p.source.sort_tag = 0ul /\
                    faithful p v eq element)
          (ensures (forall x. v p.left.id x ==> v p.right.id x) <==> target_subset r v) = ()

let lemma_membership_sound (#a:Type0) (p:request) (r:plan) (v:U.t -> a -> GTot bool)
                           (eq:a -> a -> GTot bool) (element:U.t -> GTot a)
  : Lemma (requires checked p r /\ p.source.op = 126ul /\ p.source.sort_tag = 0ul /\
                    faithful p v eq element)
          (ensures v p.right.id (element p.left.id) = target_membership r v eq element) = ()
