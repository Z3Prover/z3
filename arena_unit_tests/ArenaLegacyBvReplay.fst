module ArenaLegacyBvReplay
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Proof.Semantics
module P = Z3.Checker.InMemory
module I = FStar.UInt32
module W = Z3.Bv.LegacyDiv0

(* No fallback to standard BV division: its zero-case model is incompatible. *)
let rec pending (p:proof) : Tot nat (decreases p) =
  match p with
  | Refl _ -> 0
  | Sym q -> pending q
  | QuantIntro _ _ q -> pending q
  | Trans q r -> pending q + pending r
  | Congr _ _ _ ps -> pending_list ps
  | Rewrite a b -> if W.check a b then 0 else 1
and pending_list (ps:list proof) : Tot nat (decreases ps) =
  match ps with
  | [] -> 0
  | p :: rest -> pending p + pending_list rest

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
    let n = pending p;
    if (n < 4294967294) { I.uint_to_t n } else { 4294967294ul }
  } else { 4294967295ul }
}
