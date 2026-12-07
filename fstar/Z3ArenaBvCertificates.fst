module Z3ArenaBvCertificates

// Fail-closed semantic certificates. No dependency on the runtime producer.
// The caller supplies a faithful semantic snapshot of the native AST views.
// In particular operands contains ALL children, not just arg0/arg1/arg2.
// The snapshot and native plan interpretation are trusted boundaries; no
// semantic equation about an external division-by-zero function is assumed.
// Typed source/plan projections enlarge the SMT context beyond the scalar
// semantic library; keep its resource limit local to this certificate module.
#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 200"

open Z3ArenaPilot
module N = FStar.UInt32
module J = FStar.Int32
module U = FStar.UInt
module L = FStar.List.Tot.Base
module M = FStar.Math.Lemmas
module E = Z3ArenaBvSemantics
module V = FStar.BitVector
module S = FStar.Seq.Base

open Z3ArenaBvCertificateModel
open Z3ArenaBvCertificateCommon
open Z3ArenaBvCertificateExtra
open Z3ArenaBvCertificateExtended
module Model = Z3ArenaBvCertificateModel

type semantic_snapshot = Model.semantic_snapshot
let checked (p:request) (r:plan) : Tot bool = Model.checked p r
let faithful (p:request) (m:semantic_snapshot) : GTot prop = Model.faithful p m
let source_value (p:request) (m:semantic_snapshot) : GTot int = Model.source_value p m
let plan_value (p:request) (r:plan) (m:semantic_snapshot) : GTot int = Model.plan_value p r m
let valid (p:request) (r:plan) : GTot prop = Model.valid p r

let checked_sound (p:request) (r:plan)
  : Lemma (requires checked p r) (ensures valid p r) =
  if r.kind=0ul then () else (
    let point (m:semantic_snapshot) : Lemma (faithful p m ==> source_value p m == plan_value p r m) =
      if faithful p m then (if basic_checked p r then checked_value_sound p r m
        else if extra_checked p r then extra_checked_value_sound p r m
        else if extended_checked p r then extended_checked_value_sound p r m
        else if remaining_checked p r then remaining_checked_value_sound p r m
        else final_checked_value_sound p r m) else () in
    FStar.Classical.forall_intro point)
let valid_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires valid p r /\ faithful p m /\ r.kind<>0ul)
    (ensures source_value p m == plan_value p r m) = ()
