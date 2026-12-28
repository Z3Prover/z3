module Z3.Bv.SymbolicRotate

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module K = Z3.Bv.Bitwise
module L = Z3.Bv.Linear
module M = FStar.Math.Lemmas
module N = Z3.Bv.NumericBits

#push-options "--fuel 4 --ifuel 1"
private let lemma_shape (e:expr) (r:rotation)
  : Lemma (requires D.scoped [] e /\ parts e == Some r)
          (ensures get_sort e == B.bv_sort r.width /\ r.width <= 4096 /\
                   D.scoped [] r.word /\ D.scoped [] r.amount /\
                   get_sort r.word == B.bv_sort r.width /\
                   get_sort r.amount == B.bv_sort r.width) =
  match e with
  | App f [x; n] ->
    (match f.int_params with
     | [_] -> assert (r.word == x /\ r.amount == n)
     | _ -> ())
  | _ -> ()
#pop-options

#push-options "--fuel 0 --ifuel 0"
private let lemma_congruent (m:pos) (a b c:int)
  : Lemma (requires a % m == b % m)
          (ensures (a + c) % m == (b + c) % m /\
                   (c - a) % m == (c - b) % m) =
  M.euclidean_division_definition a m;
  M.euclidean_division_definition b m;
  M.lemma_mod_plus (a % m + c) (a / m) m;
  M.lemma_mod_plus (b % m + c) (b / m) m;
  M.lemma_mod_plus (c - a % m) (-(a / m)) m;
  M.lemma_mod_plus (c - b % m) (-(b / m)) m

private let lemma_nested_index (w:pos) (left inner:bool) (a b:int) (k:nat)
  : Lemma (index w inner a (index w left b k) ==
           (k + delta left b + delta inner a) % w) =
  M.lemma_mod_twice (k + delta left b) w;
  lemma_congruent w ((k + delta left b) % w) (k + delta left b) (delta inner a)

private let lemma_composed_index (w:pos) (left inner:bool)
                                 (outer_amount inner_amount target_amount:int) (k:nat)
  : Lemma (requires target_amount % w ==
              (if left = inner then outer_amount + inner_amount
               else outer_amount - inner_amount) % w)
          (ensures index w inner inner_amount (index w left outer_amount k) ==
                   index w left target_amount k) =
  lemma_nested_index w left inner inner_amount outer_amount k;
  let raw = if left = inner then outer_amount + inner_amount
            else outer_amount - inner_amount in
  lemma_congruent w target_amount raw k;
  if left then (if inner then () else ())
  else (if inner then () else ())

private let lemma_nested_mod (x:int) (a b:pos)
  : Lemma (requires a % b = 0)
          (ensures (x % a) % b == x % b) =
  M.euclidean_division_definition a b;
  M.nat_over_pos_is_nat a b;
  assert (a / b > 0);
  M.modulo_modulo_lemma x b (a / b)
#pop-options

private let lemma_amount (number:expr -> GTot int) (w:pos)
                         (outer inner target:rotation)
  : Lemma (requires L.model number /\ D.scoped [] target.amount /\
                    outer.width == w /\ pow2 w % w = 0 /\
                    (match target.amount with
                     | App f [x; y] ->
                       if outer.left = inner.left then
                         L.classify f [x; y] == Some (w, L.Add) /\
                         ((x == outer.amount /\ y == inner.amount) \/
                          (y == outer.amount /\ x == inner.amount))
                       else L.classify f [x; y] == Some (w, L.Sub) /\
                            x == outer.amount /\ y == inner.amount
                     | _ -> False))
          (ensures number target.amount % w ==
                   (if outer.left = inner.left
                    then number outer.amount + number inner.amount
                    else number outer.amount - number inner.amount) % w) =
  match target.amount with
  | App f [x; y] ->
    let op = if outer.left = inner.left then L.Add else L.Sub in
    L.lemma_application number f [x; y] w op;
    assert_norm (L.numbers [x; y] number == [number x; number y]);
    if outer.left = inner.left then (
      assert_norm (L.calculate L.Add [number x; number y] == number x + number y);
      lemma_nested_mod (number x + number y) (pow2 w) w)
    else (
      assert_norm (L.calculate L.Sub [number x; number y] == number x - number y);
      lemma_nested_mod (number x - number y) (pow2 w) w)
  | _ -> ()

private let lemma_composition (number:expr -> GTot int) (a b:expr)
  : Lemma (requires BV.range_model number /\ L.model number /\ model number /\
                    D.scoped [] a /\ D.scoped [] b /\ composition a b)
          (ensures get_sort a == get_sort b /\
                   (match get_sort a with
                    | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096
                    | _ -> False) /\ number a == number b) =
  let outer = Some?.v (parts a) in
  lemma_shape a outer;
  let inner = Some?.v (parts outer.word) in
  lemma_shape outer.word inner;
  let w = outer.width in
  assert (w == inner.width);
  if outer.left <> inner.left && outer.amount = inner.amount && b = inner.word then (
    let each (k:nat) : Lemma (k < w ==> K.bit (number a) k == K.bit (number b) k) =
      if k < w then (
        assert (K.bit (number a) k ==
                K.bit (number outer.word) (index w outer.left (number outer.amount) k));
        assert (K.bit (number outer.word) (index w outer.left (number outer.amount) k) ==
                K.bit (number inner.word)
                  (index w inner.left (number inner.amount)
                    (index w outer.left (number outer.amount) k)));
        lemma_nested_index w outer.left inner.left
          (number inner.amount) (number outer.amount) k;
        M.small_mod k w) in
    FStar.Classical.forall_intro each)
  else (
    let target = Some?.v (parts b) in
    lemma_shape b target;
    lemma_amount number w outer inner target;
    let each (k:nat) : Lemma (k < w ==> K.bit (number a) k == K.bit (number b) k) =
      if k < w then (
        assert (K.bit (number a) k ==
                K.bit (number outer.word) (index w outer.left (number outer.amount) k));
        assert (K.bit (number outer.word) (index w outer.left (number outer.amount) k) ==
                K.bit (number inner.word)
                  (index w inner.left (number inner.amount)
                    (index w outer.left (number outer.amount) k)));
        assert (K.bit (number b) k ==
                K.bit (number inner.word) (index w outer.left (number target.amount) k));
        lemma_composed_index w outer.left inner.left
          (number outer.amount) (number inner.amount) (number target.amount) k) in
    FStar.Classical.forall_intro each);
  assert (0 <= number a /\ number a < pow2 w /\ 0 <= number b /\ number b < pow2 w);
  N.lemma_equal_numbers w (number a) (number b)

let lemma_check number a b =
  if composition a b then lemma_composition number a b
  else lemma_composition number b a
