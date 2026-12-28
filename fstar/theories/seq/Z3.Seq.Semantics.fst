module Z3.Seq.Semantics

(* ----------------------------------------------------------------- *)
(* Sequences                                                          *)
(* ----------------------------------------------------------------- *)

let rec lemma_semantic_prefix (#a:eqtype) (p s:seq a)
  : Lemma (semantic_prefix p s == is_prefix p s) (decreases p) =
  match p, s with
  | _ :: rest, _ :: tail -> lemma_semantic_prefix rest tail
  | _, _ -> ()

let lemma_semantic_suffix (#a:eqtype) (p s:seq a)
  : Lemma (semantic_suffix p s == is_suffix p s) =
  lemma_semantic_prefix (reverse p) (reverse s)

let rec lemma_semantic_contains (#a:eqtype) (s t:seq a)
  : Lemma (semantic_contains s t == contains s t) (decreases s) =
  lemma_semantic_prefix t s;
  match s with [] -> () | _ :: rest -> lemma_semantic_contains rest t

(* ----------------------------------------------------------------- *)
(* replace (first occurrence)                                         *)
(* ----------------------------------------------------------------- *)

(* Z3 convention (see mk_seq_replace): replacing the empty pattern
   prepends the replacement: replace s [] rep = concat rep s. This
   falls out of the definition below since `is_prefix [] s` is always
   true. *)
let rec lemma_semantic_replace (#a:eqtype) (s pat rep:seq a)
  : Lemma (semantic_replace s pat rep == replace s pat rep) (decreases s) =
  lemma_semantic_prefix pat s;
  if is_prefix pat s then ()
  else match s with [] -> () | _ :: rest -> lemma_semantic_replace rest pat rep

(* ----------------------------------------------------------------- *)
(* map / mapi / fold_left / fold_lefti                                 *)
(*                                                                      *)
(* These model (seq.map f s), (seq.mapi f i s), (seq.foldl f b s),      *)
(* (seq.foldli f i b s) (OP_SEQ_MAP/MAPI/FOLDL/FOLDLI,                  *)
(* seq_decl_plugin.h:60-63). In Z3 `f` (and `f` applied to a running    *)
(* index, for the `i`-suffixed variants) is an uninterpreted Z3 Array   *)
(* sort value selected via `array.mk_select`; here it is simply an      *)
(* arbitrary F* function, which is a sound abstraction of "any          *)
(* function value" since the rewrite rules below never inspect `f`'s   *)
(* internals -- they only ever apply it (via `select`) to concrete      *)
(* element/index arguments, exactly as modeled by ordinary function     *)
(* application below.                                                   *)
(* ----------------------------------------------------------------- *)

(* map f s : apply f to every element of s, left to right. *)
