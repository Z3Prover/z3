module Z3.Arith.NaryDivision

open FStar.Real
module L = FStar.List.Tot
module ID = FStar.IndefiniteDescription

let rec left_fold (#a:Type0) (divide:a -> a -> GTot a) (first:a) (rest:list a)
  : GTot a (decreases rest) =
  match rest with
  | [] -> first
  | next :: tail -> left_fold divide (divide first next) tail

let integer_step (on_zero:int -> GTot int) (x y:int)
  : GTot (v:int{(y = 0 ==> v == on_zero x) /\ (y <> 0 ==> v == x / y)}) =
  if y = 0 then on_zero x else x / y

let real_step (on_zero:real -> GTot real) (x y:real)
  : GTot (v:real{(y == 0.0R ==> v == on_zero x) /\
                 (~(y == 0.0R) ==> v == x /. y)}) =
  if ID.strong_excluded_middle (y == 0.0R) then on_zero x else x /. y

(* Zero divisors use the same argument-dependent choice at every fold step. *)
let integer_div (on_zero:int -> GTot int) (args:list int{L.length args >= 2})
  : GTot int =
  match args with
  | first :: rest -> left_fold (integer_step on_zero) first rest
  | [] -> FStar.Pervasives.false_elim ()

let real_div (on_zero:real -> GTot real) (args:list real{L.length args >= 2})
  : GTot real =
  match args with
  | first :: rest -> left_fold (real_step on_zero) first rest
  | [] -> FStar.Pervasives.false_elim ()

val lemma_left_fold_append (#a:Type0) (divide:a -> a -> GTot a)
    (first:a) (prefix suffix:list a)
  : Lemma (ensures left_fold divide first (L.append prefix suffix) ==
                   left_fold divide (left_fold divide first prefix) suffix)

val lemma_left_fold_extensional (#a:Type0) (left right:a -> a -> GTot a)
    (first:a) (rest:list a)
  : Lemma (requires forall (x y:a). left x y == right x y)
          (ensures left_fold left first rest == left_fold right first rest)

val lemma_integer_lowering (on_zero:int -> GTot int) (x y:int) (tail:list int)
  : Lemma (integer_div on_zero (x :: y :: tail) ==
           left_fold (integer_step on_zero) (integer_step on_zero x y) tail)

val lemma_real_lowering (on_zero:real -> GTot real) (x y:real) (tail:list real)
  : Lemma (real_div on_zero (x :: y :: tail) ==
           left_fold (real_step on_zero) (real_step on_zero x y) tail)

val lemma_integer_binary (on_zero:int -> GTot int) (x y:int)
  : Lemma (integer_div on_zero [x; y] == integer_step on_zero x y)

val lemma_real_binary (on_zero:real -> GTot real) (x y:real)
  : Lemma (real_div on_zero [x; y] == real_step on_zero x y)

val lemma_integer_interpretation (divide:int -> int -> GTot int)
    (x y:int) (tail:list int)
  : Lemma (requires forall (a b:int). b <> 0 ==> divide a b == a / b)
          (ensures integer_div (fun a -> divide a 0) (x :: y :: tail) ==
                   left_fold divide x (y :: tail))

val lemma_real_interpretation (divide:real -> real -> GTot real)
    (x y:real) (tail:list real)
  : Lemma (requires forall (a b:real). ~(b == 0.0R) ==> divide a b == a /. b)
          (ensures real_div (fun a -> divide a 0.0R) (x :: y :: tail) ==
                   left_fold divide x (y :: tail))
