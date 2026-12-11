(*
   theories/seq/Z3.Seq.Derive.fst

   Formalizes the mathematical content of src/ast/rewriter/seq_derive.cpp:
   symbolic (Brzozowski) derivatives of regular languages, and the
   membership-via-derivative-chase theorem that `seq_rewriter.cpp`'s
   `mk_str_in_regexp` relies on for ground strings.

   `seq_derive.cpp`'s `derive::derive_core` computes, for a regex `r`
   and a (possibly symbolic, de-Bruijn-var-0) character `ele`, an
   ITE-tree representation of the derivative -- evaluating the tree at
   a concrete character `a` yields the classical Brzozowski derivative
   `delta_a(r)`. This module works purely at the denotational `lang a`
   level (`theories/regex/Z3.Regex.Semantics.fst`): `deriv c l` is *defined* as the
   residual language `{ w | c::w in L(l) }`, and the lemmas below show
   this semantic operator satisfies exactly the recursive equations
   `derive_core` dispatches on (one lemma per `if re().is_X(r, ...)`
   branch, cited by `seq_derive.cpp` line number). This certifies the
   *mathematical content* of `derive_core`'s case split is sound; the
   ITE-tree hoisting, path/interval pruning, cofactor enumeration, and
   memoization machinery built on top of it (the bulk of
   `seq_derive.cpp`'s code) is a performance/representation layer and
   is not modeled here -- see REGEX_REPORT.md's addendum for the full
   covered/not-covered breakdown.
*)
module Z3.Seq.Derive

open Z3.Seq.Semantics
open Z3.Regex.Semantics
module Classical = FStar.Classical

(* ----------------------------------------------------------------- *)
(* The semantic derivative and nullability                            *)
(* ----------------------------------------------------------------- *)

(* The (left) derivative/residual of `l` with respect to `c`: the
   words that, prefixed by `c`, are in `l`. This is the ground-truth
   specification `derive_core` computes a syntactic representation
   of. *)
let deriv (#a:eqtype) (c:a) (l:lang a) : lang a = fun w -> mem (c :: w) l

(* `r` accepts the empty word -- `seq_derive.cpp`'s `is_nullable`,
   restricted to its Boolean (non-symbolic) outcome; this is also
   exactly `theories/regex/Z3.Regex.Info.fst`'s `info.nullable == LTrue` condition. *)
let is_nullable (#a:eqtype) (l:lang a) : prop = mem empty l

(* Iterated derivative along a whole word: `derivs w l` is the
   language reached after consuming `w` one character at a time via
   `deriv`, mirroring `mk_str_in_regexp`'s loop `r := mk_derivative(ch, r)`
   over each character of a ground string (seq_rewriter.cpp, the
   "Just check membership" block). *)
let rec derivs (#a:eqtype) (w:seq a) (l:lang a) : Tot (lang a) (decreases w) =
  match w with
  | [] -> l
  | c :: rest -> derivs rest (deriv c l)

(* The key correctness theorem for the ground-string `str.in_re`
   rewrite: `w` is in `l` iff the language reached by chasing `l`'s
   derivative along every character of `w` is nullable. This is
   exactly what justifies replacing `(str.in_re w b)` for a concrete
   `w` by `true`/`false` after iterating `mk_derivative` and consulting
   `re().get_info(r).nullable` (seq_rewriter.cpp's `mk_str_in_regexp`). *)
val lemma_derivs_correct (#a:eqtype) (w:seq a) (l:lang a)
  : Lemma (ensures (mem w l <==> is_nullable (derivs w l)))

val lemma_deriv_empty (#a:eqtype) (c:a)
  : Lemma (equiv (deriv c re_empty) re_empty)

val lemma_deriv_epsilon (#a:eqtype) (c:a)
  : Lemma (equiv (deriv c (re_to_re empty)) re_empty)

val lemma_deriv_full (#a:eqtype) (c:a)
  : Lemma (equiv (deriv c re_full) re_full)

val lemma_deriv_allchar (#a:eqtype) (c:a)
  : Lemma (equiv (deriv c re_allchar) (re_to_re empty))

val lemma_deriv_of_pred (#a:eqtype) (p:a -> bool) (c:a)
  : Lemma (equiv (deriv c (re_of_pred p))
                 (if p c then re_to_re empty else re_empty))

val lemma_deriv_to_re (#a:eqtype) (s:seq a) (c:a)
  : Lemma (equiv (deriv c (re_to_re s))
                 (match s with
                  | c' :: s' -> if c' = c then re_to_re s' else re_empty
                  | [] -> re_empty))

val lemma_deriv_union (#a:eqtype) (l1 l2:lang a) (c:a)
  : Lemma (equiv (deriv c (re_union l1 l2)) (re_union (deriv c l1) (deriv c l2)))

val lemma_deriv_xor (#a:eqtype) (l1 l2:lang a) (c:a)
  : Lemma (equiv (deriv c (re_xor l1 l2)) (re_xor (deriv c l1) (deriv c l2)))

val lemma_deriv_inter (#a:eqtype) (l1 l2:lang a) (c:a)
  : Lemma (equiv (deriv c (re_inter l1 l2)) (re_inter (deriv c l1) (deriv c l2)))

val lemma_deriv_complement (#a:eqtype) (l:lang a) (c:a)
  : Lemma (equiv (deriv c (re_compl l)) (re_compl (deriv c l)))

val lemma_deriv_diff (#a:eqtype) (l1 l2:lang a) (c:a)
  : Lemma (equiv (deriv c (re_diff l1 l2)) (re_inter (deriv c l1) (re_compl (deriv c l2))))

let guarded (#a:eqtype) (p:prop) (l:lang a) : lang a = fun w -> p /\ mem w l

(* delta(r1 . r2) = delta(r1).r2 | (guarded (nullable r1) delta(r2))
   -- seq_derive.cpp:201-224: when `is_nullable(r1)` is concretely
   true/false this reduces to the `mk_union(d1_r2, derive_rec(r2))` /
   plain `d1_r2` branches; the `mk_ite(nullable_r1, d2, nothing())`
   branch (nullable_r1 symbolic) is exactly `guarded`. *)
val lemma_deriv_concat (#a:eqtype) (l1 l2:lang a) (c:a) (w:seq a)
  : Lemma (mem w (deriv c (re_concat l1 l2)) <==>
           (mem w (re_concat (deriv c l1) l2) \/ (is_nullable l1 /\ mem w (deriv c l2))))

val lemma_deriv_pow_star (#a:eqtype) (l:lang a) (c:a) (n:nat) (w:seq a)
  : Lemma (requires mem (c :: w) (re_pow l n))
          (ensures mem w (re_concat (deriv c l) (re_star l)))


val lemma_deriv_star (#a:eqtype) (l:lang a) (c:a)
  : Lemma (equiv (deriv c (re_star l)) (re_concat (deriv c l) (re_star l)))

val lemma_deriv_plus (#a:eqtype) (l:lang a) (c:a)
  : Lemma (equiv (deriv c (re_plus l)) (re_concat (deriv c l) (re_star l)))

val lemma_deriv_opt (#a:eqtype) (l:lang a) (c:a)
  : Lemma (equiv (deriv c (re_opt l)) (deriv c l))
