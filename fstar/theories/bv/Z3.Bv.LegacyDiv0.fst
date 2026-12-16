module Z3.Bv.LegacyDiv0

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module R = Z3.Proof.Clause

private let lemma_literals (number:expr -> GTot word) (truth:expr -> GTot bool)
  (external:external0) : Lemma (requires model number truth external)
    (ensures number (literal 0) == 0 /\ number (literal 255) == 255) =
  assert_norm (B.numeral (literal 0) == Some (8, 0));
  assert_norm (B.numeral (literal 255) == Some (8, 255))

private let lemma_expansion (number:expr -> GTot word) (truth:expr -> GTot bool)
  (external:external0) (a b:expr)
  : Lemma (requires model number truth external /\ expansion a == Some b)
          (ensures number a == number b) =
  lemma_literals number truth external;
  match binary a with
  | Some (op, x, y) ->
    assert (get_sort x == sort8 /\ get_sort y == sort8);
    assert (number a == primitive external op (number x) (number y));
    if op = 109 || op = 110 then (
      assert (unary (zero_application op x) == Some (op, x));
      assert (number (zero_application op x) == external op (number x));
      if B.numeral y = Some (8, 0) then ()
      else (
        assert (binary (application (op + 50) x y) == Some (op + 50, x, y));
        assert (number (application (op + 50) x y) ==
          primitive external (op + 50) (number x) (number y));
        assert (op + 50 == 159 \/ op + 50 == 160);
        assert (number (application (op + 50) x y) ==
          internal (op + 50) (number x) (number y));
        assert (truth (R.mk_eq_expr y (literal 0)) == (number y = 0));
        assert (number b == (if truth (R.mk_eq_expr y (literal 0))
          then number (zero_application op x)
          else number (application (op + 50) x y)))
      )
    ) else ()
  | None -> ()

private let lemma_predecessor_value (x:word)
  : Lemma ((255 + x) % 256 == (if x = 0 then 255 else x - 1) /\
           (x <> 0 ==> ((255 + x) % 256) % x == (255 + x) % 256)) = ()

private let lemma_predecessor (number:expr -> GTot word) (truth:expr -> GTot bool)
  (external:external0) (a b:expr)
  : Lemma (requires model number truth external /\ predecessor a == Some b)
          (ensures number a == number b) =
  lemma_literals number truth external;
  match binary a with
  | Some (110, x, y) ->
    assert (get_sort y == sort8);
    assert (binary x == Some (104, literal 255, y));
    assert (number x == primitive external 104 (number (literal 255)) (number y));
    assert (number x == (255 + number y) % 256);
    lemma_predecessor_value (number y);
    assert (unary (zero_application 110 (literal 255)) == Some (110, literal 255));
    assert (number (zero_application 110 (literal 255)) == external 110 255);
    assert (truth (R.mk_eq_expr y (literal 0)) == (number y = 0));
    assert (number b == (if number y = 0 then external 110 255 else number x));
    assert (number a == primitive external 110 (number x) (number y));
    assert (primitive external 110 (number x) (number y) ==
      (if number y = 0 then external 110 (number x) else number x % number y))
  | _ -> ()

private let lemma_zero_value (y:word)
  : Lemma (internal 110 0 y == 0 /\ internal 137 0 y == 0) =
  assert_norm (pow2 8 == 256 /\ pow2 7 == 128)

private let lemma_zero_dividend (number:expr -> GTot word) (truth:expr -> GTot bool)
  (external:external0) (a b:expr)
  : Lemma (requires model number truth external /\ zero_dividend a == Some b)
          (ensures number a == number b) =
  lemma_literals number truth external;
  match binary a with
  | Some (op, x, y) ->
    assert (op == 110 \/ op == 137);
    assert (B.numeral x == Some (8, 0));
    assert (number x == 0);
    assert (unary (zero_application op x) == Some (op, x));
    assert (number (zero_application op x) == external op 0);
    assert (truth (R.mk_eq_expr y (literal 0)) == (number y = 0));
    lemma_zero_value (number y);
    if op = 137 then (
      assert (binary (application 110 x y) == Some (110, x, y));
      assert (number (application 110 x y) ==
        primitive external 110 0 (number y));
      assert (number b == (if number y = 0 then external 137 0
        else number (application 110 x y)))
    ) else (
      assert (number b == (if number y = 0 then external 110 0 else 0))
    );
    assert (number a == primitive external op 0 (number y))
  | _ -> ()

private let lemma_absorb_choice (number:expr -> GTot word) (truth:expr -> GTot bool)
  (external:external0) (a b:expr)
  : Lemma (requires model number truth external /\ absorb_choice a == Some b)
          (ensures number a == number b) =
  match a with
  | App f [c; x; App g [d; y; z]] ->
    assert (a == choice c x (choice c y z));
    assert (number (choice c y z) == (if truth c then number y else number z));
    assert (number a == (if truth c then number x else number (choice c y z)));
    assert (number b == (if truth c then number x else number z))
  | _ -> ()

let lemma_check number truth external a b =
  if expansion a = Some b then lemma_expansion number truth external a b
  else if expansion b = Some a then lemma_expansion number truth external b a
  else if predecessor a = Some b then lemma_predecessor number truth external a b
  else if predecessor b = Some a then lemma_predecessor number truth external b a
  else if zero_dividend a = Some b then lemma_zero_dividend number truth external a b
  else if zero_dividend b = Some a then lemma_zero_dividend number truth external b a
  else if absorb_choice a = Some b then lemma_absorb_choice number truth external a b
  else lemma_absorb_choice number truth external b a

let rec number (external:external0) (e:expr) : GTot word (decreases e) =
  match e with
  | App f [] ->
    (match B.numeral e with
     | Some (8, n) -> assert_norm (pow2 8 == 256); n
     | _ -> 0)
  | App f [a; b] ->
    (match binary e with
     | Some (op, _, _) -> primitive external op (number external a) (number external b)
     | None -> 0)
  | App f [a] ->
    (match unary e with
     | Some (op, _) -> external op (number external a)
     | None -> 0)
  | App f [c; a; b] ->
    if f = B.term_ite_decl sort8 then
      (if truth external c then number external a else number external b)
    else 0
  | _ -> 0
and truth (external:external0) (e:expr) : GTot bool (decreases e) =
  match e with
  | App f [a; b] ->
    if f = R.eq_decl sort8 then number external a = number external b else false
  | _ -> e = R.true_expr

let lemma_model external =
  let literal_case (e:expr) (n:int)
    : Lemma (B.numeral e == Some (8, n) ==> number external e == n) =
    if B.numeral e = Some (8, n) then
      (match e with App _ [] -> () | _ -> ()) in
  let binary_case (e:expr) (op:int) (a b:expr)
    : Lemma (binary e == Some (op, a, b) ==>
      number external e == primitive external op (number external a) (number external b)) =
    if binary e = Some (op, a, b) then
      (match e with App _ [_; _] -> () | _ -> ()) in
  let unary_case (e:expr) (op:int) (a:expr)
    : Lemma (unary e == Some (op, a) ==> number external e == external op (number external a)) =
    if unary e = Some (op, a) then
      (match e with App _ [_] -> () | _ -> ()) in
  let equality_case (a b:expr)
    : Lemma (get_sort a == sort8 /\ get_sort b == sort8 ==>
      truth external (R.mk_eq_expr a b) == (number external a = number external b)) =
    if get_sort a = sort8 && get_sort b = sort8 then () in
  let choice_case (c a b:expr)
    : Lemma (number external (choice c a b) ==
      (if truth external c then number external a else number external b)) = () in
  FStar.Classical.forall_intro_2 literal_case;
  FStar.Classical.forall_intro_4 binary_case;
  FStar.Classical.forall_intro_3 unary_case;
  FStar.Classical.forall_intro_2 equality_case;
  FStar.Classical.forall_intro_3 choice_case
