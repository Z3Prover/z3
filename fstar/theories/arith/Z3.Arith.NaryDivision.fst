module Z3.Arith.NaryDivision

open FStar.Real
module L = FStar.List.Tot

let rec lemma_left_fold_append (#a:Type0) (divide:a -> a -> GTot a)
    (first:a) (prefix suffix:list a)
  : Lemma (ensures left_fold divide first (L.append prefix suffix) ==
                   left_fold divide (left_fold divide first prefix) suffix)
          (decreases prefix) =
  match prefix with
  | [] -> ()
  | next :: tail -> lemma_left_fold_append divide (divide first next) tail suffix

let rec lemma_left_fold_extensional (#a:Type0) (left right:a -> a -> GTot a)
    (first:a) (rest:list a)
  : Lemma (requires forall (x y:a). left x y == right x y)
          (ensures left_fold left first rest == left_fold right first rest)
          (decreases rest) =
  match rest with
  | [] -> ()
  | next :: tail ->
    assert (left first next == right first next);
    lemma_left_fold_extensional left right (left first next) tail

let lemma_integer_lowering (on_zero:int -> GTot int) (x y:int) (tail:list int)
  : Lemma (integer_div on_zero (x :: y :: tail) ==
           left_fold (integer_step on_zero) (integer_step on_zero x y) tail) = ()

let lemma_real_lowering (on_zero:real -> GTot real) (x y:real) (tail:list real)
  : Lemma (real_div on_zero (x :: y :: tail) ==
           left_fold (real_step on_zero) (real_step on_zero x y) tail) = ()

let lemma_integer_binary (on_zero:int -> GTot int) (x y:int)
  : Lemma (integer_div on_zero [x; y] == integer_step on_zero x y) =
  lemma_integer_lowering on_zero x y []

let lemma_real_binary (on_zero:real -> GTot real) (x y:real)
  : Lemma (real_div on_zero [x; y] == real_step on_zero x y) =
  lemma_real_lowering on_zero x y []

let lemma_integer_interpretation (divide:int -> int -> GTot int)
    (x y:int) (tail:list int)
  : Lemma (requires forall (a b:int). b <> 0 ==> divide a b == a / b)
          (ensures integer_div (fun a -> divide a 0) (x :: y :: tail) ==
                   left_fold divide x (y :: tail)) =
  let step = integer_step (fun a -> divide a 0) in
  let pointwise (a b:int) : Lemma (step a b == divide a b) = () in
  FStar.Classical.forall_intro_2 pointwise;
  lemma_left_fold_extensional step divide x (y :: tail)

let lemma_real_interpretation (divide:real -> real -> GTot real)
    (x y:real) (tail:list real)
  : Lemma (requires forall (a b:real). ~(b == 0.0R) ==> divide a b == a /. b)
          (ensures real_div (fun a -> divide a 0.0R) (x :: y :: tail) ==
                   left_fold divide x (y :: tail)) =
  let step = real_step (fun a -> divide a 0.0R) in
  let pointwise (a b:real) : Lemma (step a b == divide a b) = () in
  FStar.Classical.forall_intro_2 pointwise;
  lemma_left_fold_extensional step divide x (y :: tail)
