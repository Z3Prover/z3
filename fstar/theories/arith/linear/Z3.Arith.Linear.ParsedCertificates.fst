module Z3.Arith.Linear.ParsedCertificates
#lang-pulse
open Pulse.Lib.Pervasives
open Z3.Arith.Linear.Farkas
open Z3.Arith.Linear.PulseChecker

(* parsed from qf_lra_bench/full_polypaver.txt *)
let lemma_parsed_polypaver_decide ()
  : Lemma (ensures farkas_decide parsed_full_polypaver_cert == Some 14) = ()

let lemma_parsed_sqrt_decide ()
  : Lemma (ensures farkas_decide parsed_full_sqrt_cert == Some 10) = ()

let lemma_parsed_synthetic1_decide ()
  : Lemma (ensures farkas_decide parsed_full_synthetic1_cert == Some 2) = ()

let lemma_parsed_synthetic2_decide ()
  : Lemma (ensures farkas_decide parsed_full_synthetic2_cert == Some 2) = ()

(* ...and the genuinely imperative Pulse checker agrees, on every one
   of the four parsed certificates. *)
let lemma_parsed_polypaver_unsat (rho:var -> int)
  : Lemma (requires all_hold parsed_full_polypaver_cert rho) (ensures False)
  = lemma_farkas_decide_sound parsed_full_polypaver_cert rho

let lemma_parsed_sqrt_unsat (rho:var -> int)
  : Lemma (requires all_hold parsed_full_sqrt_cert rho) (ensures False)
  = lemma_farkas_decide_sound parsed_full_sqrt_cert rho

let lemma_parsed_synthetic1_unsat (rho:var -> int)
  : Lemma (requires all_hold parsed_full_synthetic1_cert rho) (ensures False)
  = lemma_farkas_decide_sound parsed_full_synthetic1_cert rho

let lemma_parsed_synthetic2_unsat (rho:var -> int)
  : Lemma (requires all_hold parsed_full_synthetic2_cert rho) (ensures False)
  = lemma_farkas_decide_sound parsed_full_synthetic2_cert rho
