module Z3.Arith.Integer.Semantics

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module L = FStar.List.Tot
module Q = Z3.Ast.Operators
module IP = Z3.Arith.Integer.Power
module IX = Z3.Arith.Integer.Indexed

noeq
type carrier (base:sort -> Type0) = {
  encode: int -> base A.int_s;
  decode: base A.int_s -> int;
  integer_isomorphism: u:unit{
    (forall (n:int). decode (encode n) == n) /\
    (forall (v:base A.int_s). encode (decode v) == v)};
  (* Sequence operands must not be projected through the integer carrier. *)
  sequence_length: V.tree base -> GTot nat;
}

let rec integer_sorts (ss:list sort) : Tot bool (decreases ss) =
  match ss with [] -> true | s :: rest -> s = A.int_s && integer_sorts rest

type operation =
  | Numeral : int -> operation
  | Calculate : A.operation -> operation
  | Compare : A.relation -> operation
  | Other
  | Divisible : pos -> operation
  | Absolute
  | SequenceLength
  | Power
  | Indexed : nat -> IX.operation -> operation

let divisibility_parameter (f:func_decl) : option pos =
  if f.decl_name = "divisible" && f.interp = Some op_divisible &&
     f.domain = [A.int_s] && f.range = bool_sort then
    (match f.int_params with [k] -> if k > 0 && k <= 4294967295 then Some k else None | _ -> None)
  else None

let divisible_decl (k:pos) : func_decl = {
  decl_name = "divisible"; domain = [A.int_s]; range = bool_sort;
  interp = Some op_divisible; int_params = [k];
}

let operation_typed (f:func_decl) (op:operation) : bool =
  match op with
  | Numeral _ -> f.domain = [] && f.range = A.int_s
  | Calculate a ->
    f.range = A.int_s && integer_sorts f.domain &&
    (a = A.Add || a = A.Mul || a = A.Sub)
  | Compare r ->
    f.domain = [A.int_s; A.int_s] && f.range = bool_sort && r <> A.Eq
  | Divisible k -> f.domain = [A.int_s] && f.range = bool_sort && f.int_params = [k]
  | Absolute -> f.domain = [A.int_s] && f.range = A.int_s
  | Power -> f.domain = [A.int_s; A.int_s] && f.range = A.int_s
  | Indexed _ _ -> f.domain = [A.int_s; A.int_s] && f.range = A.int_s
  | SequenceLength ->
    f.range = A.int_s &&
    (match f.domain with [SortApp SeqSymbol [_]] -> true | _ -> false)
  | Other -> true

let classify (f:func_decl) : op:operation{operation_typed f op} =
  let numeral:option A.coefficient = if f.range = A.int_s then A.numeral (App f []) else None in
  match numeral with
  | Some (n, 1) -> Numeral n
  | _ ->
  if Q.canonical_length f then SequenceLength
  else if f.range = A.int_s && integer_sorts f.domain then
    (match A.operation_of f (S.dummy_fields f.domain) with
     | Some A.Add -> Calculate A.Add
     | Some A.Mul -> Calculate A.Mul
     | Some A.Sub -> Calculate A.Sub
     | _ -> if f = A.int_abs_decl then Absolute
            else if f = Q.int_power_decl then Power
            else (match IX.classify f with Some (w, op) -> Indexed w op | None -> Other))
  else if f.domain = [A.int_s; A.int_s] && f.range = bool_sort then
    (match A.comparison (App f [Var 0 A.int_s; Var 0 A.int_s]) with
     | Some (r, _, _) -> if r <> A.Eq then Compare r else Other
     | _ -> Other)
  else match divisibility_parameter f with Some k -> Divisible k | None -> Other

let rec sum (xs:list int) : Tot int (decreases xs) =
  match xs with [] -> 0 | x :: rest -> x + sum rest

let rec product (xs:list int) : Tot int (decreases xs) =
  match xs with [] -> 1 | x :: rest -> x * product rest

let subtract (xs:list int) : int =
  match xs with [] -> 0 | [x] -> -x | x :: rest -> x - sum rest

let calculate (op:A.operation{op = A.Add || op = A.Mul || op = A.Sub}) (xs:list int) : int =
  match op with
  | A.Add -> sum xs
  | A.Mul -> product xs
  | A.Sub -> subtract xs
  | _ -> FStar.Pervasives.false_elim ()

let compare (r:A.relation) (x y:int) : bool =
  match r with A.Le -> x <= y | A.Lt -> x < y | A.Ge -> y <= x | A.Gt -> y < x | A.Eq -> x = y

val lemma_registered_sort (sigma:V.signature) (f:func_decl)
  : Lemma (requires L.mem f sigma)
          (ensures V.datatype_sort sigma f.range)


let value (#base:sort -> Type0) (s:S.checked_schema) (integers:carrier base) (n:int)
  : V.value base (S.signature s) A.int_s =
  V.Scalar A.int_s (integers.encode n)

let number (#base:sort -> Type0) (s:S.checked_schema) (integers:carrier base)
           (v:V.value base (S.signature s) A.int_s) : int =
  match v with
  | V.Scalar _ n -> integers.decode n
  | V.Constructor f _ ->
    lemma_registered_sort (S.signature s) f;
    FStar.Pervasives.false_elim ()

val lemma_value (#base:sort -> Type0) (s:S.checked_schema) (integers:carrier base)
                (v:V.value base (S.signature s) A.int_s)
  : Lemma (value s integers (number s integers v) == v)

val lemma_number (#base:sort -> Type0) (s:S.checked_schema) (integers:carrier base) (n:int)
  : Lemma (number s integers (value s integers n) == n)

let rec numbers (#base:sort -> Type0) (s:S.checked_schema) (integers:carrier base)
                (ss:list sort{integer_sorts ss})
                (xs:V.arguments base (S.signature s) ss)
  : Tot (list int) (decreases ss) =
  match ss, xs with
  | [], [] -> []
  | _ :: rest, x :: tail -> number s integers x :: numbers s integers rest tail
  | _, _ -> FStar.Pervasives.false_elim ()

(* Typed-root G2 slice: the integer layer is a ghost specification, because
   `other` (and S.application) are ghost. `classify` above stays Tot and
   executable. *)
let application (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (integers:carrier base) (other:V.interpretation base (S.signature s))
                (f:func_decl) (xs:V.arguments base (S.signature s) f.domain)
  : GTot (V.value base (S.signature s) f.range) =
  match classify f with
  | Numeral n -> value s integers n
  | Calculate op -> value s integers (calculate op (numbers s integers f.domain xs))
  | Compare r ->
    (match xs with
     | [x; y] -> V.Scalar bool_sort
         (bc.encode_bool (compare r (number s integers x) (number s integers y)))
     | _ -> FStar.Pervasives.false_elim ())
  | Divisible k ->
    (match xs with
     | [x] -> V.Scalar bool_sort (bc.encode_bool (number s integers x % k = 0))
     | _ -> FStar.Pervasives.false_elim ())
  | Absolute ->
    (match xs with
     | [x] -> value s integers (abs (number s integers x))
     | _ -> FStar.Pervasives.false_elim ())
  | SequenceLength ->
    (match xs with
     | [x] -> value s integers (integers.sequence_length x)
     | _ -> FStar.Pervasives.false_elim ())
  | Power ->
    (match xs with
     | [x; y] -> value s integers (IP.exp (number s integers x) (number s integers y))
     | _ -> FStar.Pervasives.false_elim ())
  | Indexed w op ->
    (match xs with
     | [x; y] -> value s integers (IX.value w op (number s integers x) (number s integers y))
     | _ -> FStar.Pervasives.false_elim ())
  | Other -> S.application s bc other f xs

val lemma_argument_sorts (args:list expr) (ss:list sort)
  : Lemma (requires sorts_match args ss)
          (ensures L.map get_sort args == ss /\
                   L.length args == L.length ss /\
                   A.same_sort A.int_s args == integer_sorts ss)


val lemma_dummy_sorts (ss:list sort)
  : Lemma (L.map get_sort (S.dummy_fields ss) == ss /\
           L.length (S.dummy_fields ss) == L.length ss /\
           A.same_sort A.int_s (S.dummy_fields ss) == integer_sorts ss)


val lemma_calculate (f:func_decl) (args:list expr) (op:A.operation)
  : Lemma (requires f.range == A.int_s /\ sorts_match args f.domain /\
                    A.operation_of f args == Some op)
          (ensures (op == A.Add \/ op == A.Mul \/ op == A.Sub) /\
                   classify f == Calculate op /\ integer_sorts f.domain)
