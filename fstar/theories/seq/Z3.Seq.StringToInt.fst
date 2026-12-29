module Z3.Seq.StringToInt

open Z3.Seq.Semantics
open Z3.Seq.Rewrites

(* ================================================================= *)
(* Digits and their round-trip with naturals                           *)
(* ================================================================= *)

let lemma_pow10_succ (k:nat)
  : Lemma (ensures pow10 (k + 1) == 10 * pow10 k)
  = ()

(* MSB-first decimal spelling of a natural number; always nonempty
   (itos(0) = "0", a single '0' digit, not the empty string). *)
let rec lemma_digits_of_nat_nonempty (n:nat)
  : Lemma (ensures digits_of_nat n <> empty)
          (decreases n)
  = if n < 10 then ()
    else lemma_digits_of_nat_nonempty (n / 10)

(* The value spelled out by a (MSB-first) digit sequence. *)
let rec lemma_nat_of_digits_append (ds:seq digit) (d:digit)
  : Lemma (ensures nat_of_digits (concat ds (unit d)) == 10 * nat_of_digits ds + d)
          (decreases ds)
  = match ds with
    | [] -> ()
    | x :: ds' ->
      lemma_nat_of_digits_append ds' d;
      lemma_len_concat ds' (unit d);
      lemma_pow10_succ (len ds')

(* Round-trip: spelling out `n` in decimal and reading it back gives
   `n` again. *)
let rec lemma_digits_of_nat_round_trip (n:nat)
  : Lemma (ensures nat_of_digits (digits_of_nat n) == n)
          (decreases n)
  = if n < 10 then ()
    else begin
      lemma_digits_of_nat_round_trip (n / 10);
      lemma_nat_of_digits_append (digits_of_nat (n / 10)) ((n % 10) <: digit)
    end

(* The canonical spelling of a positive number never starts with the
   digit 0 (no leading zeros); this is what distinguishes the
   canonical spelling from an arbitrary digit sequence that also
   round-trips to the same value. *)
let rec lemma_digits_of_nat_head_nonzero (n:nat{n > 0})
  : Lemma (ensures (match digits_of_nat n with
                     | d :: _ -> d <> 0
                     | [] -> False))
          (decreases n)
  = if n < 10 then ()
    else begin
      lemma_digits_of_nat_nonempty (n / 10);
      lemma_digits_of_nat_head_nonzero (n / 10)
    end

(* `itos` : seq_axioms.cpp's `str.from_int`, as a total function
   `int -> seq digit` (empty string for negative inputs). *)
let lemma_itos_empty_iff_neg (n:int)
  : Lemma (ensures (itos n == empty) == (n < 0))
  = if n >= 0 then lemma_digits_of_nat_nonempty n

(* len(itos(n)) >= 0 : trivial (lengths are natural numbers), included
   only for parity with the C++ clause `add_clause(mk_ge(mk_len(e),0))`. *)
let lemma_itos_len_nonneg (n:int)
  : Lemma (ensures len (itos n) >= 0)
  = ()

(* n = 0 ==> itos(n) = "0". *)
let lemma_itos_zero (n:int)
  : Lemma (requires n == 0)
          (ensures itos n == unit (0 <: digit))
  = ()

(* itos(n) does not start with "0" when n > 0 : i.e. whenever
   at(itos(n), 0) = "0", n must be 0. *)
let lemma_itos_no_leading_zero (n:int)
  : Lemma (requires n > 0)
          (ensures at (itos n) 0 <> unit (0 <: digit))
  = lemma_digits_of_nat_nonempty n;
    lemma_digits_of_nat_head_nonzero n

(* ================================================================= *)
(* stoi_core : a generic left-to-right digit-string parser, over any   *)
(* element type `a` equipped with an `is_digit`/`digit_val` pair       *)
(* (mirroring Z3's `is_digit`/`mk_digit2int`). This is the ground-     *)
(* truth model for `str.to_int` used to justify `stoi_axiom`.          *)
(* ================================================================= *)

(* Accumulate digits left-to-right (MSB first); -1 permanently once a
   non-digit character is seen (matching seq_axioms.cpp's
   `stoi(s,i-1) < 0 ==> stoi(s,i) = -1` propagation). *)
let rec lemma_stoi_acc_ge_m1 (#a:eqtype) (is_digit:a -> bool) (digit_val:(c:a{is_digit c}) -> digit)
                              (s:seq a) (acc:int)
  : Lemma (requires acc >= 0)
          (ensures stoi_acc is_digit digit_val s acc >= -1)
          (decreases s)
  = match s with
    | [] -> ()
    | c :: s' ->
      if not (is_digit c) then ()
      else lemma_stoi_acc_ge_m1 is_digit digit_val s' (10 * acc + digit_val c)

(* stoi(s) >= -1. *)
let lemma_stoi_ge_m1 (#a:eqtype) (is_digit:a -> bool) (digit_val:(c:a{is_digit c}) -> digit)
                      (s:seq a)
  : Lemma (ensures stoi_core is_digit digit_val s >= -1)
  = match s with
    | [] -> ()
    | c :: s' -> if not (is_digit c) then () else lemma_stoi_acc_ge_m1 is_digit digit_val s' (digit_val c)

(* stoi("") = -1. *)
let lemma_stoi_empty (#a:eqtype) (is_digit:a -> bool) (digit_val:(c:a{is_digit c}) -> digit)
  : Lemma (ensures stoi_core is_digit digit_val empty == -1)
  = ()

(* stoi(s) >= 0 ==> is_digit(nth(s,0)) /\ len(s) >= 1. *)
let lemma_stoi_nonneg_implies_first_digit
      (#a:eqtype) (is_digit:a -> bool) (digit_val:(c:a{is_digit c}) -> digit) (s:seq a)
  : Lemma (requires stoi_core is_digit digit_val s >= 0)
          (ensures len s >= 1 /\ is_digit (nth s 0))
  = match s with
    | [] -> ()
    | c :: s' -> ()

(* ================================================================= *)
(* Round-trip : stoi(itos(n)) = n for n >= 0, instantiated at the      *)
(* digit sequence itself (a := digit, is_digit = const true,           *)
(* digit_val = id). This is the Z3 clause                              *)
(*   "n >= 0 => stoi(itos(n)) = n"                                     *)
(* from `itos_axiom`.                                                  *)
(* ================================================================= *)

let rec lemma_stoi_acc_d_digits (ds:seq digit) (acc:nat)
  : Lemma (ensures stoi_acc digit_is_digit digit_digit_val ds acc
                   == acc * pow10 (len ds) + nat_of_digits ds)
          (decreases ds)
  = match ds with
    | [] -> ()
    | d :: ds' ->
      lemma_stoi_acc_d_digits ds' (10 * acc + d);
      lemma_pow10_succ (len ds')

let lemma_stoi_d_digits (ds:seq digit{ds <> empty})
  : Lemma (ensures stoi_d ds == nat_of_digits ds)
  = match ds with
    | d :: ds' -> lemma_stoi_acc_d_digits ds' d

let lemma_itos_stoi_round_trip (n:int)
  : Lemma (requires n >= 0)
          (ensures stoi_d (itos n) == n)
  = lemma_digits_of_nat_nonempty n;
    lemma_stoi_d_digits (digits_of_nat n);
    lemma_digits_of_nat_round_trip n
