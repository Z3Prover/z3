module Z3.Quantifier.VacuitySemantics

open Z3.Ast.Syntax
open Z3.Quantifier.Vacuity
module L = FStar.List.Tot

let lemma_removed_shift (#value:Type) (cutoff:nat) (source target:env value) (vs:list value)
  : Lemma (requires removed_environment cutoff source target)
          (ensures removed_environment (cutoff + L.length vs) (shift vs source) (shift vs target)) =
  let aux (n:nat{n <> cutoff + L.length vs}) : Lemma
      (shift vs source n ==
       shift vs target (if n < cutoff + L.length vs then n else n - 1)) = ()
  in FStar.Classical.forall_intro aux

let lemma_erased_environment (#value:Type) (n:nat) (vs:list value) (rho:env value)
  : Lemma (requires n < L.length vs)
          (ensures removed_environment n (shift vs rho) (shift (erase n vs) rho)) =
  lemma_erase_length n vs;
  let aux (j:nat{j <> n}) : Lemma
      (shift vs rho j ==
       shift (erase n vs) rho (if j < n then j else j - 1)) =
    if j < L.length vs then lemma_erase_index n j vs
  in FStar.Classical.forall_intro aux

let lemma_all_assignments_by (#value:Type) (witness:value) (holds:value -> prop)
                             (n count:nat) (body result:expr) (truth:bool)
                             (i:interpretation value) (rho:env value)
  : Lemma (requires quant_extensional i /\ n < count /\ lower n body == Some result)
          (ensures all_assignments_by holds i rho count body truth <==>
                   all_assignments_by holds i rho (count - 1) result truth) =
  FStar.Classical.impl_intro
    #(all_assignments_by holds i rho count body truth)
    #(all_assignments_by holds i rho (count - 1) result truth)
    (fun _ ->
      let aux (vs:list value{L.length vs = count - 1})
        : Lemma (holds (eval i result (shift vs rho)) <==> truth) =
        lemma_insert_erase n witness vs;
        let full = insert n witness vs in
        lemma_erased_environment n full rho;
        lemma_lower_sound n body result i (shift full rho) (shift vs rho)
      in FStar.Classical.forall_intro aux);
  FStar.Classical.impl_intro
    #(all_assignments_by holds i rho (count - 1) result truth)
    #(all_assignments_by holds i rho count body truth)
    (fun _ ->
      let aux (vs:list value{L.length vs = count})
        : Lemma (holds (eval i body (shift vs rho)) <==> truth) =
        lemma_erase_length n vs;
        lemma_erased_environment n vs rho;
        lemma_lower_sound n body result i (shift vs rho) (shift (erase n vs) rho)
      in FStar.Classical.forall_intro aux)
