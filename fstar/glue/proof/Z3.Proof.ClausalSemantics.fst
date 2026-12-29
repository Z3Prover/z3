module Z3.Proof.ClausalSemantics

open Z3.Ast.Syntax
module C = Z3.Ast.Operators
module P = Z3.Proof.Semantics
module L = FStar.List.Tot

(* A proof-only valuation works for both unindexed interpretations and
   sort-indexed carriers, including ghost function-space arrays. *)
let lemma_complementary_sym (a b:literal)
  : Lemma (complementary a b == complementary b a)
  = ()

let rec lemma_clause_member (rho:valuation) (c:clause) (l:literal)
  : Lemma (requires L.memP l c /\ rho l)
          (ensures clause_holds rho c)
          (decreases c)
  = match c with
    | [] -> ()
    | x :: rest -> if x <> l then lemma_clause_member rho rest l

let rec lemma_conj_member (rho:valuation) (c:clause) (l:literal)
  : Lemma (requires conj_holds rho c /\ L.memP l c)
          (ensures rho l)
          (decreases c)
  = match c with
    | [] -> ()
    | x :: rest -> if x <> l then lemma_conj_member rho rest l

let rec lemma_clause_false_member (rho:valuation) (c:clause) (l:literal)
  : Lemma (requires not (clause_holds rho c) /\ L.memP l c)
          (ensures not (rho l))
          (decreases c)
  = match c with
    | [] -> ()
    | x :: rest -> if x <> l then lemma_clause_false_member rho rest l

let rec lemma_clause_shrink (rho:valuation) (c:clause) (l:literal)
  : Lemma (requires clause_holds rho c /\ not (rho l))
          (ensures clause_holds rho (remove_first c l))
          (decreases c)
  = match c with
    | [] -> ()
    | x :: rest -> if x <> l && not (rho x) then lemma_clause_shrink rho rest l

let rec lemma_remove_complements (rho:valuation) (c:clause) (l:literal)
  : Lemma (requires complement_model rho /\ clause_holds rho c /\ rho l)
          (ensures clause_holds rho (remove_complements c l))
          (decreases c)
  = match c with
    | [] -> ()
    | x :: rest ->
      if complementary x l then (
        lemma_complementary_sym x l;
        lemma_remove_complements rho rest l)
      else if not (rho x) then lemma_remove_complements rho rest l

let rec lemma_unit_resolution (rho:valuation) (c:clause) (units:list literal)
  : Lemma (requires complement_model rho /\ clause_holds rho c /\ conj_holds rho units)
          (ensures clause_holds rho (unit_resolve c units))
          (decreases units)
  = match units with
    | [] -> ()
    | l :: rest ->
      lemma_remove_complements rho c l;
      lemma_unit_resolution rho (remove_complements c l) rest

let rec lemma_conj_intro (rho:valuation) (c:clause)
  : Lemma (requires forall (l:literal). L.memP l c ==> rho l)
          (ensures conj_holds rho c)
          (decreases c)
  = match c with
    | [] -> ()
    | _ :: rest -> lemma_conj_intro rho rest

(* Resolution implementations can supply their own elimination/coverage
   test; the disjunction argument does not depend on that syntax. *)
let rec lemma_clause_consequence (rho:valuation) (c:clause) (conclusion:expr)
  : Lemma (requires clause_holds rho c /\
                    (forall (l:literal). L.memP l c /\ rho l ==> rho conclusion))
          (ensures rho conclusion)
          (decreases c)
  = match c with
    | [] -> ()
    | l :: rest -> if not (rho l) then lemma_clause_consequence rho rest conclusion
