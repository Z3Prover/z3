(*
   theories/seq/Z3.Seq.StringToInt.fst

   Soundness proofs for the `str.to_int`/`str.from_int` (itos/stoi)
   axioms of src/ast/seq/seq_axioms.cpp (`seq::axioms::itos_axiom`,
   `stoi_axiom`). These axioms relate a Z3 string to the (mathematical)
   natural number it spells out in decimal, so unlike the rest of the
   seq_axioms.cpp development (which stays at the abstract `seq a`
   level), a concrete digit model is needed here:

     - `digit`      : the refined element type 0..9 ("a decimal digit").
     - `digits_of_nat`/`nat_of_digits` : the (MSB-first) round-trip
       between a `nat` and its canonical digit-sequence spelling,
       giving a ground-truth model of `str.from_int` on `seq digit`.
     - `stoi_core`  : a generic left-to-right parse of an arbitrary
       character sequence into an int, parametrized by an abstract
       `is_digit`/`digit_val` pair (mirroring Z3's `is_digit`/
       `mk_digit2int`), giving a ground-truth model of `str.to_int`
       for *any* element type, not just `digit` itself.

   Not covered (documented, not formalized):
     - `stoi_axiom_re` (seq_axioms.cpp, regex-based non-negativity via
       membership in `[0-9]+`): a variant encoding of the same
       `stoi(s) >= 0 <=> ...` fact via `Z3.Regex.Membership`'s `in_re`
       rather than character-by-character recursion; out of scope here.
     - `stoi_axiom(e,k)`/`itos_axiom(s,k)` (the exact-length-k
       overloads, seq_axioms.cpp ~900+): these only refine *how* the
       same `stoi`/`itos` values are computed incrementally (via a
       Skolemized `seq.stoi(s,i)` family for bounded unrolling), not
       *what* they compute; `stoi_core`/`itos` above already pin down
       the latter.
*)
module Z3.Seq.StringToInt

open Z3.Seq.Semantics
open Z3.Seq.Rewrites

(* ================================================================= *)
(* Digits and their round-trip with naturals                           *)
(* ================================================================= *)

type digit = d:int{0 <= d /\ d <= 9}

let rec pow10 (k:nat) : Tot nat (decreases k) =
  if k = 0 then 1 else 10 * pow10 (k - 1)

val lemma_pow10_succ (k:nat)
  : Lemma (ensures pow10 (k + 1) == 10 * pow10 k)

let rec digits_of_nat (n:nat) : Tot (seq digit) (decreases n)
  = if n < 10 then unit (n <: digit)
    else concat (digits_of_nat (n / 10)) (unit ((n % 10) <: digit))

val lemma_digits_of_nat_nonempty (n:nat)
  : Lemma (ensures digits_of_nat n <> empty)


let rec nat_of_digits (ds:seq digit) : Tot nat (decreases ds)
  = match ds with
    | [] -> 0
    | d :: ds' -> d * pow10 (len ds') + nat_of_digits ds'

(* Appending one more (least-significant) digit multiplies the running
   value by 10 and adds the new digit. *)
val lemma_nat_of_digits_append (ds:seq digit) (d:digit)
  : Lemma (ensures nat_of_digits (concat ds (unit d)) == 10 * nat_of_digits ds + d)


val lemma_digits_of_nat_round_trip (n:nat)
  : Lemma (ensures nat_of_digits (digits_of_nat n) == n)


val lemma_digits_of_nat_head_nonzero (n:nat{n > 0})
  : Lemma (ensures (match digits_of_nat n with
                     | d :: _ -> d <> 0
                     | [] -> False))


let itos (n:int) : seq digit =
  if n < 0 then empty else digits_of_nat n

(* ================================================================= *)
(* itos_axiom, seq_axioms.cpp (`axioms::itos_axiom`)                    *)
(* ================================================================= *)

(* itos(n) = "" <=> n < 0. *)
val lemma_itos_empty_iff_neg (n:int)
  : Lemma (ensures (itos n == empty) == (n < 0))

val lemma_itos_len_nonneg (n:int)
  : Lemma (ensures len (itos n) >= 0)

val lemma_itos_zero (n:int)
  : Lemma (requires n == 0)
          (ensures itos n == unit (0 <: digit))

val lemma_itos_no_leading_zero (n:int)
  : Lemma (requires n > 0)
          (ensures at (itos n) 0 <> unit (0 <: digit))

let rec stoi_acc (#a:eqtype) (is_digit:a -> bool) (digit_val:(c:a{is_digit c}) -> digit)
                  (s:seq a) (acc:int)
  : Tot int (decreases s)
  = match s with
    | [] -> acc
    | c :: s' ->
      if not (is_digit c) then -1
      else stoi_acc is_digit digit_val s' (10 * acc + digit_val c)

let stoi_core (#a:eqtype) (is_digit:a -> bool) (digit_val:(c:a{is_digit c}) -> digit)
              (s:seq a)
  : int
  = match s with
    | [] -> -1
    | c :: s' -> if not (is_digit c) then -1 else stoi_acc is_digit digit_val s' (digit_val c)

(* ================================================================= *)
(* stoi_axiom, seq_axioms.cpp (`axioms::stoi_axiom`)                    *)
(* ================================================================= *)

(* stoi_acc never produces a result below -1 (indeed, starting from a
   nonnegative accumulator it always stays nonnegative). *)
val lemma_stoi_acc_ge_m1 (#a:eqtype) (is_digit:a -> bool) (digit_val:(c:a{is_digit c}) -> digit)
                              (s:seq a) (acc:int)
  : Lemma (requires acc >= 0)
          (ensures stoi_acc is_digit digit_val s acc >= -1)


val lemma_stoi_ge_m1 (#a:eqtype) (is_digit:a -> bool) (digit_val:(c:a{is_digit c}) -> digit)
                      (s:seq a)
  : Lemma (ensures stoi_core is_digit digit_val s >= -1)

val lemma_stoi_empty (#a:eqtype) (is_digit:a -> bool) (digit_val:(c:a{is_digit c}) -> digit)
  : Lemma (ensures stoi_core is_digit digit_val empty == -1)

val lemma_stoi_nonneg_implies_first_digit
      (#a:eqtype) (is_digit:a -> bool) (digit_val:(c:a{is_digit c}) -> digit) (s:seq a)
  : Lemma (requires stoi_core is_digit digit_val s >= 0)
          (ensures len s >= 1 /\ is_digit (nth s 0))

let digit_is_digit (_:digit) : bool = true
let digit_digit_val (c:digit{digit_is_digit c}) : digit = c

let stoi_d (s:seq digit) : int = stoi_core digit_is_digit digit_digit_val s

val lemma_stoi_acc_d_digits (ds:seq digit) (acc:nat)
  : Lemma (ensures stoi_acc digit_is_digit digit_digit_val ds acc
                   == acc * pow10 (len ds) + nat_of_digits ds)


val lemma_stoi_d_digits (ds:seq digit{ds <> empty})
  : Lemma (ensures stoi_d ds == nat_of_digits ds)

val lemma_itos_stoi_round_trip (n:int)
  : Lemma (requires n >= 0)
          (ensures stoi_d (itos n) == n)
