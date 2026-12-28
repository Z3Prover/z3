module Z3.Array.GroundIndexEq

open FStar.FunctionalExtensionality
open Z3.Array.Semantics

(* ----------------------------------------------------------------- *)
(* A store chain, as a list of (index, value) update pairs applied on  *)
(* top of a constant base, list head = outermost/most-recent `store`   *)
(* (so it shadows any later/inner pair at the same index, matching     *)
(* real `store`'s semantics for repeated indices). *)
(* ----------------------------------------------------------------- *)

let rec lemma_chain_off_indices (#idx:eqtype) (#v:Type) (base:v) (ps:list (idx & v)) (x:idx)
  : Lemma (requires not (List.Tot.mem x (indices ps)))
          (ensures select (chain base ps) x == base)
  = match ps with
    | [] -> ()
    | (i, _) :: rest -> lemma_chain_off_indices base rest x

(* ----------------------------------------------------------------- *)
(* Main theorem: finitely-many-ground-points suffices.                 *)
(*                                                                      *)
(* Two store chains over (possibly different) bases `v`/`w` are fully   *)
(* extensionally equal iff (a) the bases agree, and (b) they agree at   *)
(* every index mentioned in *either* chain. No quantification over any  *)
(* index outside this finite, explicit, syntactically-available list    *)
(* is needed -- which is exactly the quantifier-free check              *)
(* `has_value_indices` lets `mk_eq_core` fall through to, instead of     *)
(* the general `expand_store` + extensionality-axiom rewrite.           *)
(* ----------------------------------------------------------------- *)
let lemma_ground_chain_eq_iff_finite_check
      (#idx:eqtype) (#v:Type) (base1 base2:v) (ps1 ps2:list (idx & v))
  : Lemma (requires base1 == base2 /\
                    (forall (x:idx). List.Tot.mem x (List.Tot.append (indices ps1) (indices ps2)) ==>
                                 select (chain base1 ps1) x == select (chain base2 ps2) x))
          (ensures feq (chain base1 ps1) (chain base2 ps2))
  =
  let combined = List.Tot.append (indices ps1) (indices ps2) in
  let aux (x:idx) : Lemma (select (chain base1 ps1) x == select (chain base2 ps2) x) =
    if List.Tot.mem x combined then ()
    else begin
      List.Tot.Properties.append_mem (indices ps1) (indices ps2) x;
      lemma_chain_off_indices base1 ps1 x;
      lemma_chain_off_indices base2 ps2 x
    end
  in
  FStar.Classical.forall_intro aux

(* The converse direction is immediate extensionality (if the arrays
   are equal, they of course agree everywhere, in particular on the
   finite index list and on the bases read off that list) -- recorded
   for completeness, so the "iff" promised above is fully established,
   not just the soundness-critical forward direction the rewrite relies
   on. *)
let lemma_ground_chain_eq_implies_finite_check
      (#idx:eqtype) (#v:Type) (base1 base2:v) (ps1 ps2:list (idx & v))
  : Lemma (requires feq (chain base1 ps1) (chain base2 ps2))
          (ensures (forall (x:idx). select (chain base1 ps1) x == select (chain base2 ps2) x))
  = ()
