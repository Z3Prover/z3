module ArenaContextReplay
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module P = Z3.Checker.InMemory
module F = Z3.Semantics.FiniteContext
module I = FStar.UInt32
module L = FStar.List.Tot

let rec collect_proof (p:proof) (state:option F.context)
  : Tot (option F.context) (decreases p) =
  match p with
  | Refl e -> F.collect e state
  | Sym q -> collect_proof q state
  | QuantIntro _ _ q -> collect_proof q state
  | Trans q r -> collect_proof r (collect_proof q state)
  | Congr f args result ps ->
    collect_proofs ps (F.collect (App f result) (F.collect (App f args) state))
  | Rewrite a b -> F.collect b (F.collect a state)

and collect_proofs (ps:list proof) (state:option F.context)
  : Tot (option F.context) (decreases ps) =
  match ps with
  | [] -> state
  | p :: rest -> collect_proofs rest (collect_proof p state)

let context (p:proof) : option F.context = collect_proof p (Some [])

let rec pending_in (ctx:F.context) (scope:list sort) (p:proof)
  : Tot nat (decreases p) =
  match p with
  | Refl _ -> 0
  | Sym q -> pending_in ctx scope q
  | QuantIntro _ bound q ->
    pending_in ctx (L.append (L.rev bound) scope) q
  | Trans q r -> pending_in ctx scope q + pending_in ctx scope r
  | Congr _ _ _ ps -> pending_list_in ctx scope ps
  | Rewrite a b ->
    if F.check ctx a b then 0 else ArenaReplay.leaf_pending_in scope a b

and pending_list_in (ctx:F.context) (scope:list sort) (ps:list proof)
  : Tot nat (decreases ps) =
  match ps with
  | [] -> 0
  | p :: rest -> pending_in ctx scope p + pending_list_in ctx scope rest

(* Zero pending leaves is relative to F.admissible for this one root context.
   The context-free ArenaReplay contract and entry point are unchanged. *)
let outcome (p:proof) (source target:expr) : n:nat{n <= 4294967295} =
  match context p with
  | Some ctx ->
    if F.valid ctx && fact p = Some (source, target) then
      let n = pending_in ctx [] p in
      if n < 4294967294 then n else 4294967294
    else 4294967295
  | None -> 4294967295

fn check (p:proof) (source target:expr)
  requires emp
  returns result:I.t
  ensures pure (I.v result == outcome p source target)
{
  let structural = P.checker_accepts p;
  if (structural && fact p = Some (source, target)) {
    I.uint_to_t (outcome p source target)
  } else { 4294967295ul }
}
