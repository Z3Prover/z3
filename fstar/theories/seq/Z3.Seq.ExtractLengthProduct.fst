module Z3.Seq.ExtractLengthProduct

open Z3.Seq.Semantics

(* ----------------------------------------------------------------- *)
(* The arithmetic core: c * n^k >= n for n:nat, c >= 1, k >= 1.        *)
(* ----------------------------------------------------------------- *)

let rec lemma_pow_ge_self (n:nat) (k:pos)
  : Lemma (pow n k >= n)
  = if k = 1 then ()
    else begin
      lemma_pow_ge_self n (k - 1);
      // pow n k == n * pow n (k-1), and pow n (k-1) >= n by IH.
      // If n = 0, pow n k = 0 = n trivially. If n >= 1, n * pow n (k-1)
      // >= n * n >= n * 1 = n (since pow n (k-1) >= n >= 1... but more
      // directly: n * x >= n whenever x >= 1, and pow n (k-1) >= n >= 0;
      // if n = 0 both sides are 0; if n >= 1 then pow n (k-1) >= n >= 1).
      ()
    end

(* Step 2: c * m >= m for any c >= 1, m:nat (scaling up by a factor
   >= 1 never decreases a nonnegative quantity). *)
let lemma_scale_ge_self (c:pos) (m:nat)
  : Lemma (c * m >= m)
  = ()

(* Main arithmetic theorem: c * n^k >= n. *)
let lemma_coeff_times_power_ge_base (n:nat) (c k:pos)
  : Lemma (c * pow n k >= n)
  =
  lemma_pow_ge_self n k;
  lemma_scale_ge_self c (pow n k)

(* ----------------------------------------------------------------- *)
(* Consequence for `extract`: an offset at or past the string's own    *)
(* length always yields an empty extract, for any size.                *)
(* ----------------------------------------------------------------- *)

(* `extract_nat` empties out once `pos` has consumed the whole list; a
   direct induction confirms this for every `pos >= len s`. *)
let rec lemma_extract_nat_oob (#a:eqtype) (s:seq a) (pos:nat) (ln:nat)
  : Lemma (requires pos >= len s)
          (ensures extract_nat s pos ln == empty)
  = match s with
    | [] -> ()
    | _ :: s' -> lemma_extract_nat_oob s' (pos - 1) ln

let lemma_extract_oob (#a:eqtype) (s:seq a) (pos ln:int)
  : Lemma (requires pos >= len s)
          (ensures extract s pos ln == empty)
  =
  if pos < 0 || ln <= 0 then ()
  else lemma_extract_nat_oob s pos ln

(* ----------------------------------------------------------------- *)
(* The rewrite's full correctness: substr at offset c * len(s)^k, any   *)
(* size, is always empty, for c >= 1, k >= 1. This is the F* mirror    *)
(* of `seq_rewriter::mk_seq_extract`'s new branch together with the    *)
(* `out_of_bounds`-implying arithmetic fact it is built on.            *)
(* ----------------------------------------------------------------- *)
let lemma_extract_length_power_offset_empty
      (#a:eqtype) (s:seq a) (c k:pos) (size:int)
  : Lemma (extract s (c * pow (len s) k) size == empty)
  =
  lemma_coeff_times_power_ge_base (len s) c k;
  lemma_extract_oob s (c * pow (len s) k) size
