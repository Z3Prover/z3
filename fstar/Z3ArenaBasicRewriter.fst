module Z3ArenaBasicRewriter

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3ArenaPilot

let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/
           (r.rule = 1ul /\ r.kind = 1ul /\ check (realize p r) = 1ul)} =
  if classify p = 1ul then
    let r = existing 1ul p.left.arg0 in
    lemma_realize_classify p r;
    r
  else failed ()
