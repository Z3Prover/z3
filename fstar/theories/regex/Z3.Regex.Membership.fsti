(*
   theories/regex/Z3.Regex.Membership.fst

   Formalizes `(str.in_re s r)` (`OP_SEQ_IN_RE`, seq_decl_plugin.h:56)
   -- the one place a string and a regular expression meet as a
   constraint -- and certifies a representative set of the algebraic
   rewrite rules `seq_rewriter.cpp`'s `mk_str_in_regexp` (the
   `OP_SEQ_IN_RE` handler, seq_rewriter.cpp:3396-3527) applies,
   working at the `Z3.Regex.Semantics.lang a` level (the same level
   `Z3.Regex.ExprTheory.to_lang` denotes regex *expressions* into): each
   lemma below states, for the `lang a` combinator(s) `to_lang` maps a
   given `re_op` shape to, exactly the membership fact the
   corresponding `mk_str_in_regexp` branch relies on.

   `theories/regex/Z3.Regex.ExprTheory.fst`'s own header explicitly scoped
   `OP_SEQ_IN_RE` out as "left for a higher-level theory of asserts" --
   this module is that higher-level theory, for the fragment of
   `mk_str_in_regexp` reachable without additionally modeling
   `str.len`/`str.<=` (lexicographic order) or `str.replace_all`. *)
module Z3.Regex.Membership

open Z3.Seq.Semantics
open Z3.Regex.Semantics
open Z3.Seq.Rewrites
open Z3.Seq.Derive
module Classical = FStar.Classical

(* `str.in_re s r`'s own denotation is just language membership. Named
   for readability at call sites below. *)
let in_re (#a:eqtype) (w:seq a) (l:lang a) : prop = mem w l

(* ----------------------------------------------------------------- *)
(* Base cases -- seq_rewriter.cpp:3401-3408                            *)
(* ----------------------------------------------------------------- *)

(* (str.in_re e re.none) ==> false -- seq_rewriter.cpp:3401-3404. *)
val lemma_in_re_empty (#a:eqtype) (w:seq a)
  : Lemma (in_re w re_empty <==> False)

val lemma_in_re_full (#a:eqtype) (w:seq a)
  : Lemma (in_re w re_full <==> True)

val lemma_in_re_to_re (#a:eqtype) (w s:seq a)
  : Lemma (in_re w (re_to_re s) <==> (w == s))

val lemma_in_re_empty_string (#a:eqtype) (l:lang a)
  : Lemma (in_re empty l <==> is_nullable l)

val lemma_in_re_ground (#a:eqtype) (w:seq a) (l:lang a)
  : Lemma (in_re w l <==> is_nullable (derivs w l))

val lemma_len_zero_iff_empty (#a:eqtype) (w:seq a)
  : Lemma (len w = 0 <==> w == empty)

val lemma_in_re_opt (#a:eqtype) (w:seq a) (l:lang a)
  : Lemma (in_re w (re_opt l) <==> (len w = 0 \/ in_re w l))

val lemma_in_re_prefix (#a:eqtype) (e w:seq a)
  : Lemma (in_re w (re_concat (re_to_re e) re_full) <==> is_prefix e w == true)

val lemma_in_re_suffix (#a:eqtype) (e w:seq a)
  : Lemma (in_re w (re_concat re_full (re_to_re e)) <==> is_suffix e w == true)
