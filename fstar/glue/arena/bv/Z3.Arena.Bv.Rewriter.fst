module Z3.Arena.Bv.Rewriter

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module U = FStar.UInt32
module I = FStar.Int32
module C = Z3.Arena.Bv.Certificates

#push-options "--fuel 0 --ifuel 0 --z3rlimit 200"
#pop-options
