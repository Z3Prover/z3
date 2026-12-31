module Z3.Proof.Semantics

open Z3.Ast.Syntax
module C = Z3.Ast.Operators

(* ----------------------------------------------------------------- *)
(* The `not` connective, recognized structurally                      *)
(* ----------------------------------------------------------------- *)

(* `mk_transitivity`'s double-negation fixup (see below) needs to
   recognize `(not (not e))`. Like `ast_manager::is_not`, which checks
   the basic family and `OP_NOT`, this recognizes only the canonical
   `not` of `Z3.Ast.Operators`: its name, kind tag, `[Bool]` domain,
   `Bool` range and empty parameters. A user declaration that merely
   carries the name `not`, such as a datatype accessor, is not a
   negation. *)
let lemma_mk_refl_wf (e:expr)
  : Lemma (fact (mk_refl e) == Some (e, e))
  = ()

let lemma_mk_sym_wf (p:proof) (a b:expr)
  : Lemma (requires fact p == Some (a, b))
          (ensures fact (mk_sym p) == Some (b, a))
  = ()

(* The two optimizations `ast_manager::mk_symmetry` actually performs
   (short-circuiting on `is_reflexivity`/`is_symmetry`) are sound:
   reflexivity is its own symmetric fact, and double-symmetry recovers
   the original fact, exactly the conclusions `mk_sym` would also
   reach via the general `Sym` wrapping (just via a different, more
   compact, proof shape). *)
let lemma_mk_sym_refl (e:expr)
  : Lemma (fact (mk_refl e) == fact (mk_sym (mk_refl e)))
  = ()

let lemma_mk_sym_sym (p:proof) (a b:expr)
  : Lemma (requires fact p == Some (a, b))
          (ensures fact (mk_sym (mk_sym p)) == Some (a, b))
  = ()

(* `mk_trans`'s direct case (no double-negation bridge needed). *)
let lemma_mk_trans_wf_direct (p1 p2:proof) (a b d:expr)
  : Lemma (requires fact p1 == Some (a, b) /\ fact p2 == Some (b, d))
          (ensures fact (mk_trans p1 p2) == Some (a, d))
  = ()

(* `mk_trans`'s double-negation-bridge case, first orientation
   (`b = not(not c)`). *)
let lemma_mk_trans_wf_bridge1 (p1 p2:proof) (a b c d:expr)
  : Lemma (requires fact p1 == Some (a, b) /\ fact p2 == Some (c, d) /\
                    ~(b == c) /\ is_not_not b == Some c)
          (ensures fact (mk_trans p1 p2) == Some (a, d))
  = ()

(* Second orientation (`c = not(not b)`). *)
let lemma_mk_trans_wf_bridge2 (p1 p2:proof) (a b c d:expr)
  : Lemma (requires fact p1 == Some (a, b) /\ fact p2 == Some (c, d) /\
                    ~(b == c) /\ None? (is_not_not b) /\ is_not_not c == Some b)
          (ensures fact (mk_trans p1 p2) == Some (a, d))
  = ()

(* `mk_congr`'s well-formedness is exactly `congr_matched`, spelled out
   as a reusable side condition (so call sites just need to discharge
   this one predicate, matching how `rewriter_def.h` always supplies
   premises for exactly the positions it changed and relies on
   `elim_reflex_prs`/positional unconcern for the rest). *)
let lemma_mk_congr_wf (f:func_decl) (args1 args2:list expr) (prfs:list proof)
  : Lemma (requires List.Tot.length args1 = List.Tot.length args2 /\
                    congr_matched args1 args2 (facts_of prfs))
          (ensures fact (mk_congr f args1 args2 prfs) == Some (App f args1, App f args2))
  = ()

let lemma_mk_rewrite_wf (s t:expr)
  : Lemma (fact (mk_rewrite_leaf s t) == Some (s, t))
  = ()

let lemma_mk_quant_intro_wf (qk:quantifier_kind) (bound_sorts:list sort) (p:proof) (body1 body2:expr)
  : Lemma (requires fact p == Some (body1, body2))
          (ensures fact (mk_quant_intro qk bound_sorts p) ==
                   Some (Quantifier qk bound_sorts (quant_sort qk bound_sorts (get_sort body1)) body1,
                         Quantifier qk bound_sorts (quant_sort qk bound_sorts (get_sort body2)) body2))
  = ()

(* ----------------------------------------------------------------- *)
(* Semantics and soundness                                             *)
(* ----------------------------------------------------------------- *)

(* `all_leaves_sound i p` holds iff every `Rewrite` leaf reachable
   inside `p` denotes a semantically true equation under interpretation
   `i`, for every variable environment. This is exactly, and only, the
   obligation each rewriter plugin's own correctness report discharges
   for the specific `(s, t)` pairs it ever hands to `mk_rewrite`/
   `mk_rewrite_leaf` (this file does not re-derive those facts, it
   only shows that *if* every leaf is sound, the whole constructed
   proof tree's conclusion is too). *)
