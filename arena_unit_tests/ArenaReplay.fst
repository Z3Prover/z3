module ArenaReplay
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module P = Z3.Checker.InMemory
module K = Z3.Proof.Checker
module S = Z3.Datatype.Signature
module U = Z3.Proof.Syntax
module I = FStar.UInt32
module A = Z3.Arith.RewriteDispatch
module B = Z3.Bv.RewriteDispatch
module Basic = Z3.Proof.BasicRewrite
module Regex = Z3.Regex.RewriteDispatch
module Sets = Z3.FiniteSet.RewriteDispatch
module Fields = Z3.FiniteField.RewriteDispatch
module Field = Z3.FiniteField.Soundness
module Sequence = Z3.Seq.RewriteDispatch
module ScalarSequence = Z3.Seq.ScalarDispatch
module PredicateSequence = Z3.Seq.PredicateDispatch
module TraversalSequence = Z3.Seq.TraversalDispatch
module WindowSequence = Z3.Seq.WindowDispatch
module GroundSequence = Z3.Seq.GroundDispatch
module SearchSequence = Z3.Seq.SearchDispatch
module GroundPredicateSequence = Z3.Seq.GroundPredicateDispatch

let empty_schema : S.checked_schema =
  let s = { S.sorts = []; cases = [] } in
  assert_norm (S.valid s);
  s

let leaf_pending (a b:expr) : nat =
  if Basic.check a b || A.check 64 a b || B.check a b || Regex.check a b ||
     Sequence.check a b || ScalarSequence.check a b || PredicateSequence.check a b ||
     TraversalSequence.check a b || WindowSequence.check a b || GroundSequence.check a b ||
     SearchSequence.check a b || GroundPredicateSequence.check a b ||
     Sets.check a b || Fields.check a b || Field.term_equivalent a b then 0
  else
    let node = { U.kind = U.RewriteRule; conclusion = U.Equal a b; premises = [] } in
    match K.check_node empty_schema [] node with
    | Some (_, 0) -> 0
    | _ -> 1

let rec pending (p:proof) : Tot nat (decreases p) =
  match p with
  | Refl _ -> 0
  | Sym q | QuantIntro _ _ q -> pending q
  | Trans q r -> pending q + pending r
  | Congr _ _ _ ps -> pending_list ps
  | Rewrite a b -> leaf_pending a b

and pending_list (ps:list proof) : Tot nat (decreases ps) =
  match ps with
  | [] -> 0
  | p :: rest -> pending p + pending_list rest

let pending_either (x:P.proof_or_list) : nat =
  match x with
  | P.PNode p -> pending p
  | P.PList ps -> pending_list ps

fn rec check_leaves (x:P.proof_or_list)
  requires emp
  returns result:nat
  ensures pure (result == pending_either x)
  decreases P.combined_size x
{
  match x {
    P.PNode p -> {
      match p {
        Refl _ -> { 0 }
        Sym q -> { check_leaves (P.PNode q) }
        QuantIntro _ _ q -> { check_leaves (P.PNode q) }
        Trans q r -> {
          let left = check_leaves (P.PNode q);
          let right = check_leaves (P.PNode r);
          left + right
        }
        Congr _ _ _ ps -> { check_leaves (P.PList ps) }
        Rewrite a b -> {
          let basic = P.check_basic_rewrite a b;
          let arithmetic = P.check_arithmetic_rewrite a b;
          let bitvector = P.check_bitvector_rewrite a b;
          let regex = P.check_regex_rewrite a b;
          let sequence = P.check_sequence_rewrite a b;
          if (basic || arithmetic || bitvector || regex || sequence) { 0 } else { leaf_pending a b }
        }
      }
    }
    P.PList ps -> {
      match ps {
        [] -> { 0 }
        p :: rest -> {
          let head = check_leaves (P.PNode p);
          let tail = check_leaves (P.PList rest);
          head + tail
        }
      }
    }
  }
}

let outcome (p:proof) (source target:expr) : nat =
  if fact p = Some (source, target) then
    if pending p < 4294967294 then pending p else 4294967294
  else 4294967295

fn check (p:proof) (source target:expr)
  requires emp
  returns result:I.t
  ensures pure (I.v result == outcome p source target)
{
  let structural = P.checker_accepts p;
  if (structural && fact p = Some (source, target)) {
    let obligations = check_leaves (P.PNode p);
    if (obligations < 4294967294) { I.uint_to_t obligations }
    else { 4294967294ul }
  } else { 4294967295ul }
}
