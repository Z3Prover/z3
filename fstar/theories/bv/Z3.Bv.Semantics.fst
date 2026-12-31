module Z3.Bv.Semantics

(*
   F star formalization of fixed-width bit-vector semantics, as a foundation
   for verifying the rewrite rules in src/ast/rewriter/bv_rewriter.cpp /
   src/ast/rewriter/bv_rewriter.h.

   Representation: a width-`n` bit-vector is modeled as `FStar.UInt.uint_t n`,
   i.e. a natural number `x` with `0 <= x < pow2 n` (big-endian / "integer"
   semantics, matching Z3's internal `rational` + `size` pair for
   `BV_NUM`/mk_numeral). This mirrors Z3's own representation: a bit-vector
   value is simply a numeral modulo `2^n`, and every bvadd/bvmul/bvand/...
   operation reduces to ordinary modular/bitwise arithmetic on that numeral.

   We deliberately reuse `FStar.UInt`'s *already proved* bitwise/shift/rotate
   lemma library instead of re-deriving commutativity, associativity,
   idempotence, shift-value and rotate-value facts from scratch: our
   `bvand`/`bvor`/`bvxor`/`bvnot`/`bvadd`/`bvsub`/`bvmul`/`bvshl`/`bvlshr`/
   `rotate_left`/`rotate_right`/`zero_extend` are literally (not just
   semantically) the corresponding `FStar.UInt` functions, so every lemma
   already proved there (`logand_commutative`, `logxor_self`,
   `shift_left_value_lemma`, `rotate_left_lemma`, ...) applies to our
   operations without any extra proof obligation. Operations with no direct
   library counterpart (extract, concat, sign_extend, arithmetic shift
   right, signed comparisons, signed/unsigned division and remainder with
   Z3's division-by-zero convention) are defined here from first principles
   as plain `nat` arithmetic (div/mod/mult), matching bv_rewriter.cpp's own
   definitions (bv_rewriter.h's `norm`, `mk_numeral`, and the `OP_B*`
   semantics documented in `bv_decl_plugin.h`).
*)

(* ----------------------------------------------------------------- *)
(* Core representation                                                *)
(* ----------------------------------------------------------------- *)

/// A width-indexed bit-vector value: a natural number below `2^n`.
/// Identical to `FStar.UInt.uint_t n`, reused here under a local name.
