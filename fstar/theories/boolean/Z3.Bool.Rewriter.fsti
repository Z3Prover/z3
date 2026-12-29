module Z3.Bool.Rewriter

(*
   F star formalization of the propositional-logic tautologies encoded by
   Z3's boolean rewriter: src/ast/rewriter/bool_rewriter.cpp /
   src/ast/rewriter/bool_rewriter.h.

   Every rewrite rule in bool_rewriter.cpp replaces one boolean-valued term
   by another that denotes the same truth value under every assignment of
   its atoms.  We model an atom's truth value abstractly as an F star `bool`
   variable (the valuation of some AST subterm under a fixed model) and
   state each rewrite as an equation between two `bool` expressions built
   from `&&`, `||`, `not`, `=`, `<>`, and `if .. then .. else`.  Because
   quantifier-free boolean equalities over free `bool` variables are
   decided completely by Z3's built-in propositional reasoning, each lemma
   below is discharged automatically (empty proof term `()`); no manual
   case analysis is needed.

   Rules that depend on domain-specific oracles (`are_equal`, `are_distinct`,
   `is_value`, ...) or that perform search/context-propagation rather than
   stating a standalone tautology (`local_ctx_simp`, `try_ite_value`,
   `decompose_ite`, ...) are summarized, not formalized; see
   BOOL_ARITH_REWRITER_REPORT.md for the full scope discussion.
*)

(* ----------------------------------------------------------------- *)
(* mk_nflat_and_core / mk_flat_and_core : AND identities              *)
(* ----------------------------------------------------------------- *)

/// (and) with no arguments is the neutral element true; (and p) is p.
val and_unit (p:bool) : Lemma ((p && true) == p)

val and_dup (p q:bool) : Lemma ((p && p && q) == (p && q))

val and_false_absorb (p:bool) : Lemma ((p && false) == false)

val and_contradiction (p:bool) : Lemma ((p && (not p)) == false)

val and_singleton (p q:bool) : Lemma ((p == true ==> (p && q) == q))

val or_unit (p:bool) : Lemma ((p || false) == p)

val or_dup (p q:bool) : Lemma ((p || p || q) == (p || q))

val or_true_absorb (p:bool) : Lemma ((p || true) == true)

val or_excluded_middle (p:bool) : Lemma ((p || (not p)) == true)

val and_as_or (p q:bool) : Lemma ((p && q) == (not ((not p) || (not q))))

val not_not (p:bool) : Lemma ((not (not p)) == p)

let not_true : squash ((not true) == false) = ()
let not_false : squash ((not false) == true) = ()

/// not(eq(a,b)) is pushed to eq(not a, b) for boolean a, b.
val not_eq_push (a b:bool) : Lemma ((not (a = b)) == ((not a) = b))

val ite_true_cond (t e:bool) : Lemma ((if true then t else e) == t)

val ite_false_cond (t e:bool) : Lemma ((if false then t else e) == e)

val ite_same_branches (c t:bool) : Lemma ((if c then t else t) == t)

val ite_true_false (c:bool) : Lemma ((if c then true else false) == c)

val ite_false_true (c:bool) : Lemma ((if c then false else true) == (not c))

val ite_true_branch (c x:bool) : Lemma ((if c then true else x) == (c || x))

val ite_false_branch (c x:bool) : Lemma ((if c then false else x) == ((not c) && x))

val ite_true_else (c x:bool) : Lemma ((if c then x else true) == ((not c) || x))

val ite_false_else (c x:bool) : Lemma ((if c then x else false) == (c && x))

val ite_neg_cond (c t e:bool) : Lemma
  ((if (not c) then t else e) == (if c then e else t))

val ite_nested_same_cond_else (c t t1 t2:bool) : Lemma
  ((if c then t else (if c then t1 else t2)) == (if c then t else t2))

val ite_nested_same_cond_then (c t1 t2 e:bool) : Lemma
  ((if c then (if c then t1 else t2) else e) == (if c then t1 else e))

val ite_merge_then_eq (c c2 t1 t2:bool) : Lemma
  ((if c then t1 else (if c2 then t1 else t2)) == (if (c || c2) then t1 else t2))

val ite_extra_merge (c1 c2 t1 t2:bool) : Lemma
  ((if c1 then (if c2 then t1 else t2) else t1) ==
   (if (c1 && (not c2)) then t2 else t1))

val eq_refl (p:bool) : Lemma ((p = p) == true)

val eq_complement (p:bool) : Lemma ((p = (not p)) == false)

val eq_true_lhs (p:bool) : Lemma ((true = p) == p)

val eq_false_lhs (p:bool) : Lemma ((false = p) == (not p))

val eq_not_not (a b:bool) : Lemma (((not a) = (not b)) == (a = b))

val eq_nested_cancel (a b:bool) : Lemma (((a = b) = (not (a = b))) == false)

val distinct2 (a b:bool) : Lemma ((a <> b) == (not (a = b)))

val distinct3_bool_false (a b c:bool) : Lemma
  ((a <> b) && (b <> c) && (a <> c) ==> False)

val xor_def (a b:bool) : Lemma ((a <> b) == ((not a) = b))

val implies_def (a b:bool) : Lemma ((a ==> b) == ((not a) || b))

val nand_def (a b:bool) : Lemma ((not (a && b)) == ((not a) || (not b)))

val nor_def (a b:bool) : Lemma ((not (a || b)) == ((not a) && (not b)))

let ge2 (a b c:bool) : bool = (a && b) || (a && c) || (b && c)

/// The constant-folding short-circuits mk_ge2 applies when one argument
/// is a known constant reduce to the expected and/or of the remaining two.
val ge2_with_false (a b:bool) : Lemma (ge2 a b false == (a && b))

val ge2_with_true (a b:bool) : Lemma (ge2 a b true == (a || b))
