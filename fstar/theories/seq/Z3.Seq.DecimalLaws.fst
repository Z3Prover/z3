module Z3.Seq.DecimalLaws

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

module J = Z3.Seq.StringToInt
module Q = Z3.Seq.Semantics
module L = FStar.List.Tot

let rec lemma_ascii_acc (ds:list J.digit) (acc:nat)
  : Lemma (J.stoi_acc digit digit_value (L.map code ds) acc ==
      J.stoi_acc J.digit_is_digit J.digit_digit_val ds acc)
    (decreases ds) =
  match ds with
  | [] -> ()
  | d :: rest -> lemma_ascii_acc rest (10 * acc + d)

let lemma_empty (n:int) =
  J.lemma_itos_empty_iff_neg n;
  match J.itos n with [] -> () | _ :: _ -> ()

let lemma_round_trip (n:int) =
  if n < 0 then () else (
    J.lemma_itos_stoi_round_trip n;
    J.lemma_digits_of_nat_nonempty n;
    match J.itos n with
    | [] -> ()
    | d :: rest -> lemma_ascii_acc rest d)

let rec lemma_acc_append (s:list int) (acc:nat) (c:int{digit c})
  : Lemma (J.stoi_acc digit digit_value (Q.concat s [c]) acc ==
      (let n = J.stoi_acc digit digit_value s acc in
       if n >= 0 then 10 * n + c - 48 else -1))
    (decreases s) =
  match s with
  | [] -> ()
  | d :: rest ->
    if digit d then lemma_acc_append rest (10 * acc + d - 48) c

let lemma_append_digit (s:list int) (c:int{digit c}) =
  match s with
  | [] -> ()
  | d :: rest -> if digit d then lemma_acc_append rest (d - 48) c

let lemma_leading_zero (s:list int) =
  match s with [] -> () | _ :: _ -> ()

let lemma_short_round_trip (s:list int) =
  match s with
  | [] -> ()
  | c :: rest ->
    (match rest with
     | [] -> ()
     | _ :: _ -> ())

let lemma_equal_literal (n:int) (s:list int) =
  lemma_empty n;
  lemma_round_trip n;
  if from_int n = s then () else ()
