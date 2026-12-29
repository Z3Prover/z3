module Z3.Seq.DecimalLaws

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

module J = Z3.Seq.StringToInt
module Q = Z3.Seq.Semantics
module L = FStar.List.Tot

let digit (c:int) = 48 <= c && c < 58
let digit_value (c:int{digit c}) : J.digit = c - 48
let code (d:J.digit) : int = 48 + d
let to_int (s:list int) = J.stoi_core digit digit_value s
let from_int (n:int) = L.map code (J.itos n)
let single_digit (s:list int) =
  match s with [c] -> digit c | _ -> false
let equal_literal (n:int) (s:list int) =
  if s = [] then n < 0
  else let k = to_int s in k >= 0 && from_int k = s && n = k

val lemma_empty (n:int)
  : Lemma ((from_int n = []) == (n < 0))
val lemma_round_trip (n:int)
  : Lemma (to_int (from_int n) == (if n < 0 then -1 else n))
val lemma_append_digit (s:list int) (c:int{digit c})
  : Lemma (to_int (Q.concat s [c]) ==
      (if s = [] then c - 48
       else if to_int s >= 0 then 10 * to_int s + c - 48 else -1))
val lemma_leading_zero (s:list int)
  : Lemma (to_int (48 :: s) == (if s = [] then 0 else to_int s))
val lemma_short_round_trip (s:list int)
  : Lemma (requires Q.len s <= 1)
    (ensures from_int (to_int s) == (if single_digit s then s else []))
val lemma_equal_literal (n:int) (s:list int)
  : Lemma ((from_int n = s) == equal_literal n s)
