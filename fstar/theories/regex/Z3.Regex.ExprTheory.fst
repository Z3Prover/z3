module Z3.Regex.ExprTheory

open Z3.Ast.Syntax
open Z3.Seq.Semantics
open Z3.Regex.Semantics
open Z3.Bool.Semantics
module T = Z3.Ast.Eval
module Classical = FStar.Classical

(* ----------------------------------------------------------------- *)
(* The regex fragment of `seq_op_kind` (src/ast/seq_decl_plugin.h)     *)
(* ----------------------------------------------------------------- *)

(* Mirrors the subset of `enum seq_op_kind` whose values are regular
   expressions, plus `OP_SEQ_TO_RE` (the embedding of a sequence
   literal into RE_SORT). `Re_power` (OP_RE_POWER, a parsing-only
   alias eagerly rewritten to a fixed `OP_RE_CONCAT` chain by Z3, see
   seq_rewriter.cpp) and `Re_derivative` (OP_RE_DERIVATIVE, an
   internal Brzozozwski-derivative helper, not user-facing regex
   syntax) are intentionally omitted: both denote regular languages
   but neither contributes a *new* combinator beyond what is already
   modeled by Z3.Regex.Semantics. *)
let lemma_decl_kind_of_injective (op1 op2:re_op)
  : Lemma (requires decl_kind_of op1 = decl_kind_of op2) (ensures op1 == op2)
  = ()

(* `f` is (the declaration of) an application of `op`, i.e.
   `get_decl_kind() = decl_kind_of op` for the appropriate family. *)
let lemma_eval_leaf_ground (#a:eqtype) (sl sl':seq_lit a) (e:expr)
  : Lemma (requires same_classification sl sl' /\ is_ground_leaf sl e)
          (ensures eval_leaf sl e == eval_leaf sl' e)
  = ()

(* ----------------------------------------------------------------- *)
(* Sequence-aware condition evaluation                                 *)
(* ----------------------------------------------------------------- *)

(* A dedicated marker sort, analogous to `Z3.Ast.Syntax.bool_sort`,
   standing in for Z3's real `seq_sort`/string sort: an
   expression is recognized as genuinely sequence-valued here by
   comparing its `get_sort` against this marker. This is exactly the
   missing piece `cond_interp`'s doc comment above flagged: without
   it, `=`/`distinct` between `seq a`-sorted arguments cannot be told
   apart from equality/distinctness between any other (opaque) sort,
   since `Z3.Ast.Eval.teval_bool` is monomorphic in a single
   `value:eqtype` for an entire condition tree and so cannot itself
   recurse into real `seq a` semantics mid-tree. *)
let lemma_eval_cond_eq (#a:eqtype) (sl:seq_lit a)
    (f_eq:func_decl{is_basic_op f_eq Op_eq}) (x y:expr)
  : Lemma (requires is_seq_sorted x /\ is_seq_sorted y)
          (ensures eval_cond sl (App f_eq [x; y]) == (eval_leaf sl x = eval_leaf sl y))
  = ()

(* Soundness payoff: a seq-sorted equality condition between two
   *ground* leaves (`is_ground_leaf`) gets the exact same truth value
   under any two `seq_lit`s that agree on classification, regardless
   of how they otherwise interpret symbolic leaves or `cond_interp`'s
   atoms -- i.e. such a condition is genuinely model-independent, the
   same guarantee `lemma_eval_leaf_ground` gives for bare leaves,
   lifted through `eval_cond`. *)
let lemma_eval_cond_eq_ground (#a:eqtype) (sl sl':seq_lit a)
    (f_eq:func_decl{is_basic_op f_eq Op_eq}) (x y:expr)
  : Lemma (requires same_classification sl sl' /\
                    is_seq_sorted x /\ is_seq_sorted y /\
                    is_ground_leaf sl x /\ is_ground_leaf sl y)
          (ensures eval_cond sl (App f_eq [x; y]) == eval_cond sl' (App f_eq [x; y]))
  = lemma_eval_leaf_ground sl sl' x;
    lemma_eval_leaf_ground sl sl' y

(* `distinct` really does demand pairwise sequence inequality when its
   arguments are sequence-sorted, mirroring
   `Z3.Bool.Semantics.lemma_eval_bool_distinct_pairwise`. *)
let lemma_eval_cond_distinct_pairwise (#a:eqtype) (sl:seq_lit a)
    (f_di:func_decl{is_basic_op f_di Op_distinct}) (x y:expr)
  : Lemma (requires is_seq_sorted x /\ eval_cond sl (App f_di [x; y]))
          (ensures eval_leaf sl x <> eval_leaf sl y)
  = ()

(* The `distinct` analogue of `lemma_eval_cond_eq_ground`: a seq-sorted
   distinctness condition between two ground leaves is likewise
   model-independent. *)
let lemma_eval_cond_distinct_ground (#a:eqtype) (sl sl':seq_lit a)
    (f_di:func_decl{is_basic_op f_di Op_distinct}) (x y:expr)
  : Lemma (requires same_classification sl sl' /\
                    is_seq_sorted x /\
                    is_ground_leaf sl x /\ is_ground_leaf sl y)
          (ensures eval_cond sl (App f_di [x; y]) == eval_cond sl' (App f_di [x; y]))
  = lemma_eval_leaf_ground sl sl' x;
    lemma_eval_leaf_ground sl sl' y

(* A character range test, taken as the two endpoint sequences
   already evaluated to ground words: `x` is "in range" iff `wl`,
   `[x]`, and `wh` are pointwise ordered as the one-character
   sequences they denote, using `sl`'s supplied element order. *)
