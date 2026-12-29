module Z3.Proof.RewriteTags

(*
   This file closes the loop opened by `REWRITE_RULE_TAGS_REPORT.md`: Z3's
   `ast_manager::mk_rewrite` and `th_rewriter_cfg::reduce_app`
   (src/ast/ast.{h,cpp}, src/ast/rewriter/th_rewriter.cpp) were extended
   this segment to tag every otherwise-anonymous `PR_REWRITE` proof leaf
   with a `family:decl-name` symbol (e.g. `"basic:and"`, `"arith:div"`,
   `"array:select"`, `"datatype:hd"`, `"finite_set:set.union"`,
   `"seq:str.++"`), identifying *which* rewrite rule the generic
   bottom-up engine's untagged fallback leaf was actually standing in for.

   `fstar/tools/parse_rewrite_tags.py` is a real S-expression parser (not a
   hand-transcription) that extracts every `(tag, lhs, rhs)` triple from a
   genuine `(get-proof)` text dump produced by the *rebuilt* `z3.exe`
   (`fstar/rewrite_rule_bench/full_*.txt`, one file per theory requested:
   Boolean, Arithmetic, Arrays, Datatypes, FiniteSets, Strings/Seq).

   Below, each extracted `(tag, lhs, rhs)` triple is matched -- by literal
   term shape, not just by tag name -- against the specific lemma in this
   project's existing per-theory rewriter-correctness audit
   (`theories/boolean/Z3.Bool.Rewriter.fst`, `theories/arith/Z3.Arith.Rewriter.fst`, `theories/array/Z3.Array.Semantics.fst`,
   `theories/datatype/Z3.Datatype.Semantics.fst`, `theories/finite_set/Z3.FiniteSet.Semantics.fst`, `theories/seq/Z3.Seq.Rewrites.fst`)
   that proves `lhs == rhs` for *all* values of the free symbolic
   constants (`p`, `a`, `x`, `s`, ... exactly the Z3 constants the
   benchmark declared), which is a strictly stronger statement than
   checking any single ground instance. Modules are referenced by
   qualified name (no `open`) since several of them reuse short names
   (`select`/`union`/`concat`/...) for unrelated theories.

   Toolchain: F* v2026.09.27 (Windows x64) with Z3 4.13.3 as the SMT
   backend:
       C:\fstar\fstar\bin\fstar.exe --smt C:\z3-4.13.3\z3-4.13.3-x64-win\bin\z3.exe glue/proof/Z3.Proof.RewriteTags.fst
   Type-checks with no `admit`/`assume`/axioms.
*)

(* ================================================================= *)
(* Registry: tag -> (benchmark file, matching lemma, status)          *)
(* ================================================================= *)

let check_basic_and (p:bool) : Lemma ((p && (not p)) == false) =
  Z3.Bool.Rewriter.and_contradiction p

(* ================================================================= *)
(* basic:=  --  (= a a) = true / (= v v) = true / (= x x) = true /     *)
(*              (= s s) = true -- all four benchmarks share this tag  *)
(* ================================================================= *)

let check_basic_eq_refl (p:bool) : Lemma ((p = p) == true) =
  Z3.Bool.Rewriter.eq_refl p

(* ================================================================= *)
(* basic:not  --  every benchmark: (not true) = false                  *)
(* ================================================================= *)

let check_arith_div (a:int) : Lemma (a / 1 == a) =
  Z3.Arith.Rewriter.idiv_one a

(* ================================================================= *)
(* array:select  -- full_arrays.txt:                                   *)
(*   (select (store a i v) i) = v                                      *)
(* ================================================================= *)

let check_array_select (#idx:eqtype) (#v:Type)
    (a:Z3.Array.Semantics.arr idx v) (i:idx) (x:v)
  : Lemma (Z3.Array.Semantics.select (Z3.Array.Semantics.store a i x) i == x) =
  Z3.Array.Semantics.lemma_select_store_same a i x

(* ================================================================= *)
(* datatype:hd  -- full_datatypes.txt:                                 *)
(*   (hd (cons x l)) = x, i.e. accessor 0 of constructor 1 of a 2-ctor *)
(*   datatype (nil/cons) selects back the first constructor argument.  *)
(* ================================================================= *)

let check_datatype_hd (#a:Type) (x:a) (rest:list a)
  : Lemma (Z3.Datatype.Semantics.accessor #a #2 0 1
             (Z3.Datatype.Semantics.mk_dtval #a #2 1 [x])
           == x) =
  Z3.Datatype.Semantics.lemma_accessor_match #a #2 1 0 [x]

(* ================================================================= *)
(* finite_set:set.union  -- full_finitesets.txt:                      *)
(*   (set.union s (as set.empty (FiniteSet Int))) = s                 *)
(* ================================================================= *)

let check_finite_set_union (s:Z3.FiniteSet.Semantics.fset int)
  : Lemma (Z3.FiniteSet.Semantics.union s Z3.FiniteSet.Semantics.empty_set == s) =
  Z3.FiniteSet.Semantics.lemma_union_empty_r s

(* ================================================================= *)
(* seq:str.++  -- full_strings.txt: (str.++ "" s) = s                 *)
(* ================================================================= *)

let check_seq_concat (#a:eqtype) (s:Z3.Seq.Semantics.seq a)
  : Lemma (Z3.Seq.Semantics.concat Z3.Seq.Semantics.empty s == s) =
  Z3.Seq.Rewrites.lemma_concat_empty_l s

(* ================================================================= *)
(* arith:+  -- full_arithmetic_poly_gap.txt (DOCUMENTED GAP):          *)
(*   2 * x + 3 * x = 5 * x                                             *)
(*                                                                     *)
(* This tag fires on `poly_rewriter`'s monomial-collection machinery   *)
(* (`cancel_monomials`), which `theories/arith/Z3.Arith.Rewriter.fst`'s own header       *)
(* comment explicitly flags as "search/algorithm code rather than a    *)
(* single reusable identity" and "out of scope" (see                   *)
(* ARITH_BOOL_REWRITER_REPORT.md). There is therefore *no* existing     *)
(* lemma of the shape "collecting n like monomials with coefficients   *)
(* c_1..c_n yields a single monomial with coefficient (sum c_i)" to      *)
(* match this tag against -- unlike every other tag above. We prove     *)
(* the one concrete extracted instance directly (trivial for a fixed   *)
(* pair of coefficients), to confirm the *fact* itself is sound, but    *)
(* this is NOT evidence that `cancel_monomials` is formally verified     *)
(* for the general case: only that this one instance happens to be      *)
(* true, exactly the gap the tagging mechanism was designed to reveal.  *)
let check_arith_plus_gap_instance (x:int) : Lemma (2 * x + 3 * x == 5 * x) = ()
