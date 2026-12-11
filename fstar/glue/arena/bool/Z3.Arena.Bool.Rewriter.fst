module Z3.Arena.Bool.Rewriter

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module I = FStar.Int32
module U = FStar.UInt32

let lemma_checked_sound (p:request) (r:plan) (v:U.t -> GTot bool)
  : Lemma (requires checked p r /\ faithful p v)
          (ensures source_value p v = plan_value r v) = ()

let lemma_reduce_extension_sound (p:request) (v:U.t -> GTot bool)
  : Lemma (requires (reduce p).rule = 300ul /\ faithful p v)
          (ensures source_value p v = plan_value (reduce p) v) =
  lemma_checked_sound p (reduce p) v
