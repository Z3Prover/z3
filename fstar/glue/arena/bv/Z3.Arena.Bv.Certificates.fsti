module Z3.Arena.Bv.Certificates

// Fail-closed semantic certificates. No dependency on the runtime producer.
// The caller supplies a faithful semantic snapshot of the native AST views.
// In particular operands contains ALL children, not just arg0/arg1/arg2.
// The snapshot and native plan interpretation are trusted boundaries; no
// semantic equation about an external division-by-zero function is assumed.
// Typed source/plan projections enlarge the SMT context beyond the scalar
// semantic library; keep its resource limit local to this certificate module.
#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 200"

open Z3.Arena.Protocol
module N = FStar.UInt32
module J = FStar.Int32
module U = FStar.UInt
module L = FStar.List.Tot.Base
module M = FStar.Math.Lemmas
module E = Z3.Arena.Bv.Semantics
module V = FStar.BitVector
module S = FStar.Seq.Base

open Z3.Arena.Bv.CertificateModel
open Z3.Arena.Bv.CoreCertificates
open Z3.Arena.Bv.StructuralCertificates
open Z3.Arena.Bv.OperatorCertificates
module Model = Z3.Arena.Bv.CertificateModel

type semantic_snapshot = Model.semantic_snapshot
let checked (p:request) (r:plan) : Tot bool = Model.checked p r
let faithful (p:request) (m:semantic_snapshot) : GTot prop = Model.faithful p m
let source_value (p:request) (m:semantic_snapshot) : GTot int = Model.source_value p m
let plan_value (p:request) (r:plan) (m:semantic_snapshot) : GTot int = Model.plan_value p r m
let valid (p:request) (r:plan) : GTot prop = Model.valid p r

val checked_sound (p:request) (r:plan)
  : Lemma (requires checked p r) (ensures valid p r)

val valid_sound (p:request) (r:plan) (m:semantic_snapshot)
  : Lemma (requires valid p r /\ faithful p m /\ r.kind<>0ul)
    (ensures source_value p m == plan_value p r m)
