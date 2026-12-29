module Z3.Arith.Integer.Indexed

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module U = FStar.UInt

type operation =
  | BitAnd
  | ShiftLeft
  | LogicalRight
  | ArithmeticRight

let tag (op:operation) : decl_kind =
  match op with BitAnd -> 41 | ShiftLeft -> 42 | LogicalRight -> 43 | ArithmeticRight -> 44

let name (op:operation) : string =
  match op with
  | BitAnd -> "int.band"
  | ShiftLeft -> "int.shl"
  | LogicalRight -> "int.lshr"
  | ArithmeticRight -> "int.ashr"

let declaration (width:nat) (op:operation) : func_decl = {
  decl_name = name op; domain = [A.int_s; A.int_s]; range = A.int_s;
  interp = Some (tag op); int_params = [width];
}

let classify (f:func_decl) : option (nat & operation) =
  match f.int_params, f.interp with
  | [width], Some t ->
    if width < 0 || width > 4096 then None
    else
      let op = if t = 41 then Some BitAnd else if t = 42 then Some ShiftLeft
               else if t = 43 then Some LogicalRight
               else if t = 44 then Some ArithmeticRight else None in
      (match op with
       | Some op -> if f = declaration width op then Some (width, op) else None
       | None -> None)
  | _, _ -> None

[@@"opaque_to_smt"]
let value (width:nat) (op:operation) (x y:int) : int =
  if width = 0 then 0
  else
    let a:U.uint_t width = U.to_uint_t width x in
    let b:U.uint_t width = U.to_uint_t width y in
    match op with
    | BitAnd -> U.logand a b
    | ShiftLeft -> if b >= width then 0 else U.shift_left a b
    | LogicalRight -> if b >= width then 0 else U.shift_right a b
    | ArithmeticRight ->
      if b >= width then (if a >= pow2 (width - 1) then pow2 width - 1 else 0)
      else if a >= pow2 (width - 1) then U.lognot (U.shift_right (U.lognot a) b)
      else U.shift_right a b

val lemma_zero_width (op:operation) (x y:int)
  : Lemma (value 0 op x y == 0)

val lemma_band_zero (width:nat) (x:int)
  : Lemma (value width BitAnd x 0 == 0)

val lemma_lshr_zero (width:nat) (x:int)
  : Lemma (value width LogicalRight x 0 == x % pow2 width)

val lemma_shl_zero (width:nat) (x:int)
  : Lemma (value width ShiftLeft x 0 == x % pow2 width)

val lemma_band_zero_left (width:nat) (x:int)
  : Lemma (value width BitAnd 0 x == 0)

val lemma_shl_zero_operand (width:nat) (amount:int)
  : Lemma (value width ShiftLeft 0 amount == 0)

val lemma_band_mask (width:pos) (bits:pos{bits < width}) (x:int)
  : Lemma (value width BitAnd x (pow2 bits - 1) == x % pow2 bits)

val lemma_shl_literal (width:pos) (x amount:int)
    (normalized:nat{normalized == amount % pow2 width /\ normalized < width})
  : Lemma (value width ShiftLeft x amount == (x * pow2 normalized) % pow2 width)
