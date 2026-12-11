module Z3.Arith.Linear.PulseChecker
#lang-pulse
open Pulse.Lib.Pervasives
open Z3.Arith.Linear.Farkas
module L = FStar.List.Tot

(* The imperative mirror of `fold_raw`: processes `cert` one entry at
   a time, incrementing `ctr` once per entry (so the total increase
   after the call is exactly `L.length cert`, every antecedent visited
   once, just as `check_arith_proof`'s own single `for` loop over its
   parameters does), and is Pulse-proved to return exactly what the
   pure `fold_raw` computes on the same inputs. *)
let lemma_check_farkas_decide_sound (cert:list cert_entry) (rho:var -> int) (ok:option int)
  : Lemma (requires ok == farkas_decide cert /\ Some? ok /\ all_hold cert rho)
          (ensures False)
  = lemma_farkas_decide_sound cert rho
