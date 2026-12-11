module Z3.Seq.RewriterExtract

(*
   Length-only audit of the nested-extract flattening rules in
   src/ast/rewriter/seq_rewriter.cpp::mk_seq_extract (lines 1017-1085).

   We model only the exact SMT-LIB extract/substring length semantics:

     extract_result_len(|s|, offset, req) =
       0                           if offset >= |s|
       min(req, |s| - offset)      otherwise

   All offsets/length requests below are naturals, which is enough for the
   branches audited here: every flattening rule in question is guarded by
   non-negative numerals or by syntactic `is_prefix` / `is_suffix` shapes
   whose arithmetic parameters are themselves natural "trim counts".
*)

let min_nat (x y:nat) : nat =
  if x < y then x else y

let remaining_len (base_len offset:nat) : nat =
  if offset < base_len then base_len - offset else 0

let extract_result_len (base_len offset req_len:nat) : nat =
  min_nat req_len (remaining_len base_len offset)

/// extract(s, p, |s|-p) is exactly the suffix of length |s|-p.
val suffix_exact_len (base_len offset:nat) : Lemma
  (extract_result_len base_len offset (remaining_len base_len offset) == remaining_len base_len offset)

val suffix_suffix_flatten_len (base_len p1 p2:nat) : Lemma
  (extract_result_len
      (extract_result_len base_len p1 (remaining_len base_len p1))
      p2
      (remaining_len (extract_result_len base_len p1 (remaining_len base_len p1)) p2)
   ==
   extract_result_len base_len (p1 + p2) (remaining_len (remaining_len base_len p1) p2))

val nested_numeric_flatten_len (base_len p1 l1 p2 l2:nat) : Lemma
  (requires p2 <= l1)
  (ensures
    extract_result_len
      (extract_result_len base_len p1 l1)
      p2
      l2
    ==
    extract_result_len
      base_len
      (p1 + p2)
      (if remaining_len l1 p2 < l2 then remaining_len l1 p2 else l2))

val zero_offset_covering_shortcut_len (base_len l1 p2 l2:nat) : Lemma
  (requires l1 >= p2 + l2)
  (ensures
    extract_result_len
      (extract_result_len base_len 0 l1)
      p2
      l2
    ==
    extract_result_len base_len p2 l2)

val prefix_prefix_flatten_len (base_len d1 d2:nat{d1 > 0 /\ d2 > 0}) : Lemma
  (extract_result_len
      (extract_result_len base_len 0 (remaining_len base_len d1))
      0
      (remaining_len (extract_result_len base_len 0 (remaining_len base_len d1)) d2)
   ==
   extract_result_len base_len 0 (remaining_len (remaining_len base_len d1) d2))

val prefix_of_suffix_flatten_len (base_len p d:nat{d > 0}) : Lemma
  (extract_result_len
      (extract_result_len base_len p (remaining_len base_len p))
      0
      (remaining_len (extract_result_len base_len p (remaining_len base_len p)) d)
   ==
   extract_result_len base_len p (remaining_len (remaining_len base_len p) d))

val nested_extract_identity_len_of_base (base_len p l:nat) : Lemma
  (extract_result_len
      (extract_result_len base_len p l)
      0
      base_len
   ==
   extract_result_len base_len p l)

val nested_extract_identity_len_of_same_request (base_len p l:nat) : Lemma
  (extract_result_len
      (extract_result_len base_len p l)
      0
      l
   ==
   extract_result_len base_len p l)

val suffix_of_numeric_flatten_len (base_len p1 l1 p2:nat{p2 > 0}) : Lemma
  (extract_result_len
      (extract_result_len base_len p1 l1)
      p2
      (remaining_len (extract_result_len base_len p1 l1) p2)
   ==
   extract_result_len base_len (p1 + p2) (remaining_len l1 p2))

val nfv_witness_semantics () : Lemma
  (extract_result_len
      (extract_result_len 1 0 2)
      0
      (remaining_len (extract_result_len 1 0 2) 1)
   == 0)
