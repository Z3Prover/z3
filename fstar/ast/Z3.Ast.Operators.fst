module Z3.Ast.Operators

open Z3.Ast.Syntax
open Z3.Ast.Tags

let lemma_canonical_tag (f:func_decl)
  : Lemma (requires canonical_connective f)
          (ensures Some? f.interp /\ Some?.v f.interp < 100 /\
                   (f.interp = Some op_true \/ f.interp = Some op_false \/ f.interp = Some op_not \/
                    f.interp = Some op_and \/ f.interp = Some op_or \/ f.interp = Some op_implies \/
                    f.interp = Some op_eq))
  = ()

(* The canonical connectives are pairwise distinct: a declaration is at
   most one of them. *)
let lemma_canonical_exclusive (f:func_decl)
  : Lemma ((canonical_true f ==> ~(canonical_false f \/ canonical_not f \/ canonical_and f \/
                                   canonical_or f \/ canonical_implies f \/ canonical_eq f)) /\
           (canonical_false f ==> ~(canonical_not f \/ canonical_and f \/ canonical_or f \/
                                    canonical_implies f \/ canonical_eq f)) /\
           (canonical_not f ==> ~(canonical_and f \/ canonical_or f \/ canonical_implies f \/
                                  canonical_eq f)) /\
           (canonical_and f ==> ~(canonical_or f \/ canonical_implies f \/ canonical_eq f)) /\
           (canonical_or f ==> ~(canonical_implies f \/ canonical_eq f)) /\
           (canonical_implies f ==> ~(canonical_eq f)))
  = ()

(* The canonical declarations themselves, as the checkers build them. *)
let rec lemma_boolean_domain (n:nat)
  : Lemma (ensures boolean_sorts (boolean_domain n)) (decreases n)
  = if n = 0 then () else lemma_boolean_domain (n - 1)

let lemma_canonical_decls (s:sort) (n:nat)
  : Lemma (canonical_true true_decl /\ canonical_false false_decl /\ canonical_not not_decl /\
           canonical_eq (eq_decl s) /\ canonical_and (and_decl n) /\ canonical_or (or_decl n))
  = lemma_boolean_domain n
