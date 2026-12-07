module Z3ArenaPilot

#set-options "--smtencoding.nl_arith_repr native --fuel 2 --ifuel 1 --z3rlimit 50"

module U = FStar.UInt32
module I = FStar.Int32
module W = FStar.Int64
module C = FStar.Int.Cast
open FStar.Real
open FStar.Math.Lib

type node = {
  id: U.t;
  op: U.t;
  sort_tag: U.t;
  width: U.t;
  arity: U.t;
  parameters: U.t;
  arg0: U.t;
  arg1: U.t;
  arg2: U.t;
  high: U.t;
  low: U.t;
  number: I.t;
  number_valid: bool;
  value: U.t;
  value_valid: bool;
  constant: U.t;
  power: U.t;
}

type request = {
  source: node;
  target: node;
  left: node;
  right: node;
  atom: node;
  factor: node;
  bound: node;
  third: node;
  right0: node;
  right1: node;
  flat: bool;
  extract_prop: bool;
  elim_sign_ext: bool;
  not_simpl: bool;
  hi_div0: bool;
  bit2bool: bool;
  split_concat_eq: bool;
}

type plan = {
  rule: U.t;
  kind: U.t;
  result: U.t;
  operand: U.t;
  number: I.t;
  opcode: U.t;
  second: U.t;
  third: U.t;
  width: U.t;
  high: U.t;
  low: U.t;
}

let failed () : r:plan{r.rule = 0ul /\ r.kind = 0ul} =
  { rule = 0ul; kind = 0ul; result = 0ul; operand = 0ul; number = I.zero;
    opcode = 0ul; second = 0ul; third = 0ul; width = 0ul; high = 0ul; low = 0ul }

let existing (rule id:U.t) : r:plan{r.rule = rule /\ r.kind = 1ul /\ r.result = id} =
  let empty = failed () in
  { empty with rule = rule; kind = 1ul; result = id }

(* A ghost description of the term built by the C++ plan interpreter. *)
let realize (p:request) (r:plan) : GTot request =
  if r.kind = 1ul then
    { p with target = { p.source with id = r.result } }
  else
    let bound = { p.bound with id = 0ul; op = 6ul; sort_tag = 1ul; width = 0ul;
                               arity = 0ul; parameters = 2ul; number = r.number; number_valid = true } in
    { p with bound = bound;
             target = { p.target with id = 0ul; op = 7ul; sort_tag = 0ul; width = 0ul;
                                      arity = 2ul; parameters = 0ul; arg0 = r.operand; arg1 = 0ul } }

let unary (n:node) (op:U.t) = n.op = op && n.arity = 1ul && n.parameters = 0ul
let binary (n:node) (op:U.t) = n.op = op && n.arity = 2ul && n.parameters = 0ul
let valid_id (n:node) = U.lt n.id 3758096384ul
let literal (n:node) =
  ((n.op = 5ul && n.number = I.zero) || n.op = 6ul) && n.arity = 0ul && n.parameters = 2ul &&
  n.sort_tag = 1ul && n.number_valid
let zero (n:node) =
  n.op = 5ul && n.arity = 0ul && n.parameters = 2ul && n.number_valid && n.number = I.zero

(* Tags: Bool/Int/Real/BV = 0/1/2/3; not/add/mul/lt/zero/num/le/extract = 1..8. *)
let classify (p:request) : U.t =
  if not (valid_id p.source && valid_id p.left) then 0ul
  else if unary p.source 1ul && unary p.left 1ul && p.source.sort_tag = 0ul &&
     p.left.sort_tag = 0ul && p.source.arg0 = p.left.id && U.lt p.left.arg0 3758096384ul then 1ul
  else if binary p.source 2ul && (p.source.sort_tag = 1ul || p.source.sort_tag = 2ul) &&
          p.source.arg0 = p.left.id && p.source.arg1 = p.right.id &&
          valid_id p.right && p.left.sort_tag = p.source.sort_tag && p.right.sort_tag = p.source.sort_tag &&
          (zero p.left || zero p.right) then 2ul
  else if binary p.source 4ul && p.source.sort_tag = 0ul &&
          p.source.arg0 = p.left.id && p.source.arg1 = p.right.id &&
          binary p.left 3ul && p.left.sort_tag = 1ul &&
          p.left.arg0 = p.factor.id && p.left.arg1 = p.atom.id &&
          valid_id p.factor && valid_id p.atom && valid_id p.right &&
          literal p.factor && I.gt p.factor.number I.zero && literal p.right &&
          (p.factor.number <> I.one || p.right.number <> I.int_to_t (-2147483648)) &&
          p.atom.sort_tag = 1ul && p.atom.op <> 5ul && p.atom.op <> 6ul then 3ul
  else if p.source.op = 8ul && p.source.arity = 1ul && p.source.parameters = 2ul &&
          p.source.sort_tag = 3ul && p.left.sort_tag = 3ul &&
          p.source.arg0 = p.left.id && U.gt p.left.width 0ul &&
          p.source.width = p.left.width && p.source.low = 0ul &&
          p.source.high = U.sub p.left.width 1ul then 4ul
  else 0ul

let lemma_products_fit (a q:I.t)
  : Lemma (-9223372036854775808 <= I.v a * I.v q /\
           I.v a * I.v q <= 9223372036854775807 /\
           -9223372036854775808 <= I.v a * (I.v q + 1) /\
           I.v a * (I.v q + 1) <= 9223372036854775807) = ()

let boundaries (p:request) : bool =
  lemma_products_fit p.factor.number p.bound.number;
  let a = C.int32_to_int64 p.factor.number in
  let b = C.int32_to_int64 p.right.number in
  let q = C.int32_to_int64 p.bound.number in
  W.lt (W.mul a q) b && W.lte b (W.mul a (W.add q W.one))

let target_matches (p:request) (rule:U.t) : bool =
  valid_id p.target && p.target.sort_tag = p.source.sort_tag &&
  (if rule = 1ul then p.target.id = p.left.arg0
   else if rule = 2ul then
     (zero p.left && p.target.id = p.right.id) || (zero p.right && p.target.id = p.left.id)
   else if rule = 3ul then
     binary p.target 7ul && p.target.arg0 = p.atom.id && p.target.arg1 = p.bound.id &&
     valid_id p.bound && literal p.bound && boundaries p
   else if rule = 4ul then p.target.id = p.left.id && p.target.width = p.left.width
   else false)

let check (p:request) : U.t =
  let rule = classify p in
  if target_matches p rule then rule else 0ul

let lemma_round_identity (a b q x:int)
  : Lemma (requires a > 0 /\ a * q < b /\ b <= a * (q + 1))
          (ensures ((a * x < b) <==> (x <= q))) = ()

let lemma_not_not_sound (p:request) (x:bool)
  : Lemma (requires check p = 1ul)
          (ensures unary p.source 1ul /\ unary p.left 1ul /\
                   p.source.sort_tag = 0ul /\ p.left.sort_tag = 0ul /\ p.target.sort_tag = 0ul /\
                   p.source.arg0 = p.left.id /\ p.target.id = p.left.arg0 /\ not (not x) = x) = ()

let lemma_add_zero_sound (p:request) (x:int) (r:real)
  : Lemma (requires check p = 2ul)
          (ensures binary p.source 2ul /\
                   (p.source.sort_tag = 1ul \/ p.source.sort_tag = 2ul) /\
                   p.left.sort_tag = p.source.sort_tag /\ p.right.sort_tag = p.source.sort_tag /\
                   p.target.sort_tag = p.source.sort_tag /\
                   p.source.arg0 = p.left.id /\ p.source.arg1 = p.right.id /\
                   ((zero p.left /\ p.target.id = p.right.id) \/
                    (zero p.right /\ p.target.id = p.left.id)) /\
                   x + 0 = x /\ 0 + x = x /\ r +. FStar.Real.zero == r /\ FStar.Real.zero +. r == r) = ()

let lemma_round_sound (p:request) (x:int)
  : Lemma (requires check p = 3ul)
          (ensures binary p.source 4ul /\ binary p.left 3ul /\ binary p.target 7ul /\
                   p.source.sort_tag = 0ul /\ p.target.sort_tag = 0ul /\
                   p.left.sort_tag = 1ul /\ p.atom.sort_tag = 1ul /\
                   literal p.factor /\ literal p.right /\ literal p.bound /\
                   p.source.arg0 = p.left.id /\ p.source.arg1 = p.right.id /\
                   p.left.arg0 = p.factor.id /\ p.left.arg1 = p.atom.id /\
                   p.target.arg0 = p.atom.id /\ p.target.arg1 = p.bound.id /\
                   ((I.v p.factor.number * x < I.v p.right.number) <==> (x <= I.v p.bound.number))) =
  lemma_round_identity (I.v p.factor.number) (I.v p.right.number) (I.v p.bound.number) x

let lemma_extract_full_sound (p:request) (bits:nat)
  : Lemma (requires check p = 4ul /\ bits < pow2 (U.v p.left.width))
          (ensures p.source.op = 8ul /\ p.source.arity = 1ul /\ p.source.parameters = 2ul /\
                   p.source.sort_tag = 3ul /\ p.left.sort_tag = 3ul /\ p.target.sort_tag = 3ul /\
                   U.v p.left.width > 0 /\ p.source.width = p.left.width /\
                   p.target.width = p.left.width /\ p.source.arg0 = p.left.id /\
                   p.target.id = p.left.id /\ U.v p.source.low = 0 /\
                   U.v p.source.high + 1 = U.v p.left.width /\
                   (bits / pow2 (U.v p.source.low)) %
                     pow2 (U.v p.source.high - U.v p.source.low + 1) = bits) = ()

let lemma_checked_rule (p:request)
  : Lemma (requires check p <> 0ul)
          (ensures (check p = 1ul \/ check p = 2ul \/ check p = 3ul \/ check p = 4ul) /\
                   check p = classify p /\ p.target.sort_tag = p.source.sort_tag) = ()

let lemma_realize_classify (p:request) (r:plan)
  : Lemma (classify (realize p r) = classify p) = ()
