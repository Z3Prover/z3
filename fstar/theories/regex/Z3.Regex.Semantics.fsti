(*
   theories/regex/Z3.Regex.Semantics.fst

   A self-contained axiomatization, in F*, of Z3's theory of regular
   expressions over sequences, built on top of theories/seq/Z3.Seq.Semantics.fst. A
   regular language is modeled directly by its semantics: a predicate
   on finite sequences (`lang a = seq a -> Type0`), i.e. the set of
   words it accepts. This gives every combinator below a denotational
   meaning for free and lets closure/identity lemmas be proved by
   simple (in)equivalence-of-predicates reasoning, without committing
   to any particular automaton or term representation.

   Each combinator corresponds to one Z3 regex symbol from
   src/ast/seq_decl_plugin.h's `seq_op_kind` (the `OP_RE_*` and the
   regex-relevant `OP_SEQ_*` constants):

     re_empty    ~  (re.empty re)              [OP_RE_EMPTY_SET]
     re_full     ~  (re.all re) / (re.allchar)* [OP_RE_FULL_SEQ_SET]
     re_allchar  ~  (re.allchar re)             [OP_RE_FULL_CHAR_SET]
     re_of_pred  ~  internal: a character class guarded by a predicate
                    [OP_RE_OF_PRED], used also to model OP_RE_RANGE
     re_to_re    ~  (seq.to_re s)               [OP_SEQ_TO_RE]
     re_unit     ~  (seq.to_re (seq.unit x)), the single-symbol regex
                    ("unit") that every character/range literal bottoms
                    out at
     re_concat   ~  (re.++ r1 r2)               [OP_RE_CONCAT]
     re_union    ~  (re.union r1 r2)            [OP_RE_UNION]
     re_inter    ~  (re.inter r1 r2)       (a.k.a. intersect)
                                                 [OP_RE_INTERSECT]
     re_compl    ~  (re.complement r)           [OP_RE_COMPLEMENT]
     re_diff     ~  (re.diff r1 r2)             [OP_RE_DIFF]
     re_xor      ~  (xor r1 r2) on regular sets [OP_RE_XOR]
     re_star     ~  (re.* r)                    [OP_RE_STAR]
     re_plus     ~  (re.+ r)                    [OP_RE_PLUS]
     re_opt      ~  (re.opt r)                  [OP_RE_OPTION]
     re_loop     ~  (re.loop r lo hi), bounded   [OP_RE_LOOP, 2 args]
     re_loop_lo  ~  (re.loop r lo), unbounded    [OP_RE_LOOP, 1 arg]
     re_reverse  ~  internal reverse-of-language helper
                                                 [OP_RE_REVERSE]

   The element type `a` is the same arbitrary `eqtype` used throughout
   Z3.Seq.Semantics (characters for str.*/re.*, or a general element sort
   for seq.*/re.* over non-string sequences).

   Existentials of arity >= 2 (as needed by re_concat) are modeled, per
   FStar.Classical's own recommendation, by tupling the witnesses and
   letting a pair-typed existential stand for the two-variable one;
   `intro_concat`/`elim_concat` package this up once and for all below.
*)
module Z3.Regex.Semantics

open Z3.Seq.Semantics
module Classical = FStar.Classical

(* ----------------------------------------------------------------- *)
(* Languages: a regular language is its set of accepted words         *)
(* ----------------------------------------------------------------- *)

type lang (a:eqtype) = seq a -> prop

(* Word membership, spelled out for readability in statements below. *)
let mem (#a:eqtype) (w:seq a) (l:lang a) : prop = l w

(* Language equivalence: same accepted words. *)
let equiv (#a:eqtype) (l1 l2:lang a) : prop =
  forall (w:seq a). mem w l1 <==> mem w l2

(* ----------------------------------------------------------------- *)
(* Base languages                                                      *)
(* ----------------------------------------------------------------- *)

(* re.empty: accepts nothing. *)
let re_empty (#a:eqtype) : lang a = fun _ -> False

(* re.all: accepts every word. *)
let re_full (#a:eqtype) : lang a = fun _ -> True

(* (seq.to_re s): the singleton language containing exactly s. *)
let re_to_re (#a:eqtype) (s:seq a) : lang a = fun w -> w == s

(* A single symbol constrained by a predicate p -- the general shape
   of a character class / range literal (re.range, re.of_pred). *)
let re_of_pred (#a:eqtype) (p:a -> bool) : lang a =
  fun w -> (match w with | [x] -> p x == true | _ -> False)

(* re.allchar: any single symbol. *)
let re_allchar (#a:eqtype) : lang a = re_of_pred (fun _ -> true)

(* re.range lo hi, parameterized by an explicit "in range" test since
   `a` carries no built-in order; this is exactly how Z3 treats a
   range literal once its two endpoints have been resolved into a
   membership predicate. *)
let re_range (#a:eqtype) (in_range:a -> bool) : lang a = re_of_pred in_range

(* (seq.to_re (seq.unit x)): the "unit" regex -- the single-symbol
   literal language used to build up every character/range regex. *)
let re_unit (#a:eqtype) (x:a) : lang a = re_to_re (unit x)

(* ----------------------------------------------------------------- *)
(* Concatenation                                                      *)
(* ----------------------------------------------------------------- *)

let re_concat (#a:eqtype) (l1 l2:lang a) : lang a =
  fun w -> exists (p:(seq a & seq a)). w == concat (fst p) (snd p) /\ mem (fst p) l1 /\ mem (snd p) l2

(* ----------------------------------------------------------------- *)
(* Boolean combinators                                                 *)
(* ----------------------------------------------------------------- *)

let re_union (#a:eqtype) (l1 l2:lang a) : lang a = fun w -> mem w l1 \/ mem w l2

let re_inter (#a:eqtype) (l1 l2:lang a) : lang a = fun w -> mem w l1 /\ mem w l2

let re_compl (#a:eqtype) (l:lang a) : lang a = fun w -> ~(mem w l)

(* r \ s = r & not(s). Z3: OP_RE_DIFF, see seq_decl_plugin.cpp's
   `rex::info::diff` comment "Lambda(r \ s) is contained in Lambda(r)". *)
let re_diff (#a:eqtype) (l1 l2:lang a) : lang a = re_inter l1 (re_compl l2)

(* symmetric difference. *)
let re_xor (#a:eqtype) (l1 l2:lang a) : lang a =
  fun w -> (mem w l1 /\ ~(mem w l2)) \/ (~(mem w l1) /\ mem w l2)

(* ----------------------------------------------------------------- *)
(* Iteration: power, star, plus, opt, loop                             *)
(* ----------------------------------------------------------------- *)

(* L^n : words formed by concatenating exactly n words of L. *)
let rec re_pow (#a:eqtype) (l:lang a) (n:nat) : lang a =
  if n = 0 then re_to_re empty
  else re_concat l (re_pow l (n - 1))

(* re.* : zero or more repetitions. *)
let re_star (#a:eqtype) (l:lang a) : lang a =
  fun w -> exists (n:nat). mem w (re_pow l n)

(* re.+ : one or more repetitions. *)
let re_plus (#a:eqtype) (l:lang a) : lang a =
  fun w -> exists (n:nat{n >= 1}). mem w (re_pow l n)

(* re.opt : zero or one occurrence. *)
let re_opt (#a:eqtype) (l:lang a) : lang a = re_union (re_to_re empty) l

(* re.loop r lo hi (bounded): between lo and hi repetitions, inclusive. *)
let re_loop (#a:eqtype) (l:lang a) (lo hi:nat) : lang a =
  fun w -> exists (n:nat{lo <= n /\ n <= hi}). mem w (re_pow l n)

(* re.loop r lo (unbounded): at least lo repetitions.
   Matches Z3's single-argument re.loop, i.e. `i1.loop(lower_bound, UINT_MAX)`
   with the upper bound left unconstrained. *)
let re_loop_lo (#a:eqtype) (l:lang a) (lo:nat) : lang a =
  re_concat (re_pow l lo) (re_star l)

(* ----------------------------------------------------------------- *)
(* Reverse                                                             *)
(* ----------------------------------------------------------------- *)

(* re.reverse: a word is in reverse(L) iff its reversal is in L. *)
let re_reverse (#a:eqtype) (l:lang a) : lang a = fun w -> mem (reverse w) l

(* ================================================================= *)
(* Helper facts about concat/reverse reused throughout                *)
(* ================================================================= *)

val lemma_concat_empty_r (#a:eqtype) (s:seq a)
  : Lemma (concat s empty == s)

val lemma_concat_empty_l (#a:eqtype) (s:seq a)
  : Lemma (concat empty s == s)

val lemma_concat_assoc (#a:eqtype) (s t u:seq a)
  : Lemma (concat (concat s t) u == concat s (concat t u))

val lemma_reverse_concat (#a:eqtype) (s t:seq a)
  : Lemma (reverse (concat s t) == concat (reverse t) (reverse s))

val lemma_reverse_reverse (#a:eqtype) (s:seq a)
  : Lemma (reverse (reverse s) == s)

val intro2 (#a:eqtype) (q:((seq a & seq a) -> prop)) (w1 w2:seq a)
  : Lemma (requires q (w1, w2)) (ensures exists (p:(seq a & seq a)). q p)

val intro_concat (#a:eqtype) (l1 l2:lang a) (w w1 w2:seq a)
  : Lemma (requires w == concat w1 w2 /\ mem w1 l1 /\ mem w2 l2)
          (ensures mem w (re_concat l1 l2))

val elim_concat (#a:eqtype) (l1 l2:lang a) (w:seq a) (goal:prop)
          (f: (w1:seq a -> w2:seq a -> Lemma (requires w == concat w1 w2 /\ mem w1 l1 /\ mem w2 l2) (ensures goal)))
  : Lemma (requires mem w (re_concat l1 l2)) (ensures goal)

val lemma_concat_assoc_lang_fwd (#a:eqtype) (l1 l2 l3:lang a) (w:seq a)
  : Lemma (requires mem w (re_concat (re_concat l1 l2) l3))
          (ensures mem w (re_concat l1 (re_concat l2 l3)))

val lemma_concat_assoc_lang_bwd (#a:eqtype) (l1 l2 l3:lang a) (w:seq a)
  : Lemma (requires mem w (re_concat l1 (re_concat l2 l3)))
          (ensures mem w (re_concat (re_concat l1 l2) l3))

val lemma_concat_assoc_lang (#a:eqtype) (l1 l2 l3:lang a)
  : Lemma (equiv (re_concat (re_concat l1 l2) l3) (re_concat l1 (re_concat l2 l3)))

val lemma_concat_unit_r (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_concat l (re_to_re empty)) l)

val lemma_concat_unit_l (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_concat (re_to_re empty) l) l)

val lemma_union_comm (#a:eqtype) (l1 l2:lang a)
  : Lemma (equiv (re_union l1 l2) (re_union l2 l1))

val lemma_inter_comm (#a:eqtype) (l1 l2:lang a)
  : Lemma (equiv (re_inter l1 l2) (re_inter l2 l1))

val lemma_compl_compl (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_compl (re_compl l)) l)

val lemma_diff_is_inter_compl (#a:eqtype) (l1 l2:lang a)
  : Lemma (equiv (re_diff l1 l2) (re_inter l1 (re_compl l2)))

val lemma_xor_is_union_diff (#a:eqtype) (l1 l2:lang a)
  : Lemma (equiv (re_xor l1 l2) (re_union (re_diff l1 l2) (re_diff l2 l1)))

val lemma_union_inter_compl_demorgan (#a:eqtype) (l1 l2:lang a)
  : Lemma (equiv (re_compl (re_union l1 l2)) (re_inter (re_compl l1) (re_compl l2)))

val lemma_star_nil (#a:eqtype) (l:lang a)
  : Lemma (mem empty (re_star l))

val lemma_star_contains_self (#a:eqtype) (l:lang a) (w:seq a)
  : Lemma (requires mem w l) (ensures mem w (re_star l))

val lemma_star_unfold_fwd (#a:eqtype) (l:lang a) (w:seq a)
  : Lemma (requires mem w (re_star l))
          (ensures mem w (re_union (re_to_re empty) (re_concat l (re_star l))))

val lemma_star_unfold_bwd (#a:eqtype) (l:lang a) (w:seq a)
  : Lemma (requires mem w (re_union (re_to_re empty) (re_concat l (re_star l))))
          (ensures mem w (re_star l))

val lemma_star_unfold (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_star l) (re_union (re_to_re empty) (re_concat l (re_star l))))

val lemma_plus_is_concat_star_fwd (#a:eqtype) (l:lang a) (w:seq a)
  : Lemma (requires mem w (re_plus l)) (ensures mem w (re_concat l (re_star l)))

val lemma_plus_is_concat_star_bwd (#a:eqtype) (l:lang a) (w:seq a)
  : Lemma (requires mem w (re_concat l (re_star l))) (ensures mem w (re_plus l))

val lemma_plus_is_concat_star (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_plus l) (re_concat l (re_star l)))

val lemma_loop_exact (#a:eqtype) (l:lang a) (n:nat)
  : Lemma (equiv (re_loop l n n) (re_pow l n))

val lemma_opt_is_loop_0_1 (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_opt l) (re_loop l 0 1))

val lemma_loop_lo_def (#a:eqtype) (l:lang a) (lo:nat)
  : Lemma (equiv (re_loop_lo l lo) (re_concat (re_pow l lo) (re_star l)))

val lemma_reverse_reverse_lang (#a:eqtype) (l:lang a)
  : Lemma (equiv (re_reverse (re_reverse l)) l)

val lemma_reverse_concat_lang_fwd (#a:eqtype) (l1 l2:lang a) (w:seq a)
  : Lemma (requires mem w (re_reverse (re_concat l1 l2)))
          (ensures mem w (re_concat (re_reverse l2) (re_reverse l1)))

val lemma_reverse_concat_lang_bwd (#a:eqtype) (l1 l2:lang a) (w:seq a)
  : Lemma (requires mem w (re_concat (re_reverse l2) (re_reverse l1)))
          (ensures mem w (re_reverse (re_concat l1 l2)))

val lemma_reverse_concat_lang (#a:eqtype) (l1 l2:lang a)
  : Lemma (equiv (re_reverse (re_concat l1 l2)) (re_concat (re_reverse l2) (re_reverse l1)))
