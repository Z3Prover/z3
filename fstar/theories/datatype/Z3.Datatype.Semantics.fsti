module Z3.Datatype.Semantics

(*
   F star formalization of the rewrite rules in
   src/ast/rewriter/datatype_rewriter.cpp (`datatype_rewriter::mk_app_core`
   and `datatype_rewriter::mk_eq_core`).

   Z3's algebraic datatypes are free algebras: a value of a datatype sort is
   a constructor tag together with the list of field values it was built
   from (`OP_DT_CONSTRUCTOR`), with no further identifications ("no junk, no
   confusion"). We model this directly: a value of an `nctors`-constructor
   datatype is a dependent pair of a tag `c < nctors` and a (flat) list of
   field values of an abstract type `a` -- flat/one-level because
   datatype_rewriter.cpp's rewrites are all *local*, firing on a single
   `mk_app_core`/`mk_eq_core` call rather than recursing into sub-structure;
   recursive descent through nested constructors is handled elsewhere by the
   generic `rewriter` engine applying these same local rules bottom-up, so a
   one-level model suffices to justify every rewrite below.

   `OP_DT_RECOGNISER`, `OP_DT_ACCESSOR`, `OP_DT_UPDATE_FIELD` and the
   constructor-based `mk_eq_core` short-circuit are all modeled and proved
   below; `OP_DT_SUBTERM` has no rewrite in datatype_rewriter.cpp (`return
   BR_FAILED`) and so needs no lemma.
*)

open FStar.List.Tot

(* ----------------------------------------------------------------- *)
(* Core representation                                                *)
(* ----------------------------------------------------------------- *)

/// A value of an `nctors`-constructor datatype: a tag identifying which
/// constructor built it, plus the list of field values passed to that
/// constructor (`OP_DT_CONSTRUCTOR`'s arguments).
type dtval (a:Type) (nctors:pos) = (n:nat{n < nctors} & list a)

let mk_dtval (#a:Type) (#nctors:pos) (c:nat{c < nctors}) (args:list a) : dtval a nctors =
  (| c, args |)

let tag_of (#a:Type) (#nctors:pos) (v:dtval a nctors) : nat = dfst v
let args_of (#a:Type) (#nctors:pos) (v:dtval a nctors) : list a = dsnd v

/// Replace the element at index `i` of a list, leaving all others
/// unchanged -- the structural core of `OP_DT_UPDATE_FIELD`.
let rec list_set (#a:Type) (l:list a) (i:nat{i < length l}) (w:a) : list a =
  match l with
  | x :: xs -> if i = 0 then w :: xs else x :: list_set xs (i - 1) w

val list_set_length (#a:Type) (l:list a) (i:nat{i < length l}) (w:a)
  : Lemma (ensures length (list_set l i w) == length l)
          [SMTPat (length (list_set l i w))]

val list_set_nth (#a:Type) (l:list a) (i:nat{i < length l}) (w:a) (j:nat)
  : Lemma (ensures nth (list_set l i w) j == (if j = i then Some w else nth l j))


val lemma_dtval_eq (#a:Type) (#nctors:pos) (c:nat{c < nctors}) (args1 args2:list a)
  : Lemma (mk_dtval #a #nctors c args1 == mk_dtval c args2 <==> args1 == args2)

let recognize (#a:Type) (#nctors:pos) (c:nat{c < nctors}) (v:dtval a nctors) : bool =
  tag_of v = c

/// `mk_app_core`'s `OP_DT_RECOGNISER` case rewrites the "tester" form
/// `f(x)` (where `f`'s recognized constructor is `c`) to `is_c(x)` --
/// i.e. the two notations denote the very same predicate, by definition:
/// `recognize` *is* that predicate, so no separate lemma is needed.

/// `is_c(mk_c(args)) = true` -- `OP_DT_IS`'s matching-constructor branch.
val lemma_recognize_match (#a:Type) (#nctors:pos) (c:nat{c < nctors}) (args:list a)
  : Lemma (recognize c (mk_dtval #a #nctors c args) == true)

val lemma_recognize_mismatch
    (#a:Type) (#nctors:pos) (c d:nat{c < nctors /\ d < nctors}) (args:list a)
  : Lemma (requires c <> d) (ensures recognize c (mk_dtval #a #nctors d args) == false)

val lemma_recognize_single_ctor (#a:Type) (v:dtval a 1) : Lemma (recognize 0 v == true)

val index_is_nth (#a:Type) (l:list a) (i:nat{i < length l})
  : Lemma (ensures nth l i == Some (index l i))

let accessor (#a:Type) (#nctors:pos) (i:nat) (c:nat{c < nctors}) (v:dtval a nctors{tag_of v = c /\ i < length (args_of v)})
  : a = index (args_of v) i

val lemma_accessor_match
    (#a:Type) (#nctors:pos) (c:nat{c < nctors}) (i:nat) (args:list a{i < length args})
  : Lemma (accessor i c (mk_dtval #a #nctors c args) == index args i)

let update_field
    (#a:Type) (#nctors:pos) (c:nat{c < nctors}) (i:nat) (v:dtval a nctors) (w:a)
  : dtval a nctors =
  if tag_of v <> c then v
  else if i >= length (args_of v) then v
  else mk_dtval c (list_set (args_of v) i w)

/// Matching-constructor case: `update_{c,i}(mk_c(args), w) = mk_c(args[i:=w])`.
val lemma_update_match
    (#a:Type) (#nctors:pos) (c:nat{c < nctors}) (i:nat) (args:list a{i < length args}) (w:a)
  : Lemma (update_field c i (mk_dtval #a #nctors c args) w == mk_dtval c (list_set args i w))

val lemma_update_mismatch
    (#a:Type) (#nctors:pos) (c:nat{c < nctors}) (i:nat) (v:dtval a nctors) (w:a)
  : Lemma (requires tag_of v <> c) (ensures update_field c i v w == v)

val lemma_update_preserves_tag
    (#a:Type) (#nctors:pos) (c:nat{c < nctors}) (i:nat) (v:dtval a nctors) (w:a)
  : Lemma (tag_of (update_field c i v w) == tag_of v)

val lemma_is_update_field
    (#a:Type) (#nctors:pos) (c' c:nat{c' < nctors /\ c < nctors}) (i:nat) (v:dtval a nctors) (w:a)
  : Lemma (recognize c' (update_field c i v w) == recognize c' v)

val lemma_accessor_update_same
    (#a:Type) (#nctors:pos) (c:nat{c < nctors}) (i:nat) (args:list a{i < length args}) (w:a)
  : Lemma (accessor i c (mk_dtval #a #nctors c (list_set args i w)) == w)

val lemma_accessor_update_other
    (#a:Type) (#nctors:pos) (c:nat{c < nctors}) (i j:nat) (args:list a{i < length args /\ j < length args}) (w:a)
  : Lemma (requires j <> i)
          (ensures accessor j c (mk_dtval #a #nctors c (list_set args i w)) == accessor j c (mk_dtval #a #nctors c args))

val lemma_eq_diff_ctor
    (#a:Type) (#nctors:pos) (c d:nat{c < nctors /\ d < nctors}) (args1 args2:list a)
  : Lemma (requires c <> d) (ensures mk_dtval #a #nctors c args1 =!= mk_dtval d args2)

val lemma_eq_same_ctor
    (#a:Type) (#nctors:pos) (c:nat{c < nctors}) (args1 args2:list a)
  : Lemma (mk_dtval #a #nctors c args1 == mk_dtval c args2 <==> args1 == args2)
