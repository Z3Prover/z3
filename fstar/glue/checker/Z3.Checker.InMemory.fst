module Z3.Checker.InMemory
#lang-pulse
open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module L = FStar.List.Tot
module Arithmetic = Z3.Arith.RewriteDispatch
module BitVector = Z3.Bv.RewriteDispatch

let lemma_checker_sound (#value:Type) (i:interpretation value) (p:proof) (rho:env value) (a b:expr)
  : Lemma (requires all_leaves_sound i p /\ quant_extensional i /\ fact p == Some (a, b))
          (ensures eval i a rho == eval i b rho)
  = lemma_proof_sound i p rho
