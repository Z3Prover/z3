module Z3.Bv.Bitwise

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open FStar.List.Tot
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module M = FStar.Math.Lemmas
module Q = Z3.Bool.TruthTable
module X = Z3.Bv.Xnor

type operation =
  | Nary : Q.nary_op -> operation
  | Complement

type expansion =
  | OpaqueAtoms
  | UnaryXnor
  | NegatedBitwise

let bit (n:int) (k:nat) : bool = (n / pow2 k) % 2 <> 0

let valuation (number:expr -> GTot int) (k:nat) (e:expr) : GTot bool = bit (number e) k

let classify (f:func_decl) (args:list expr) : option (pos & operation) =
  match f.int_params, f.interp with
  | [w], Some tag ->
    if w <= 0 || w > 4096 || f.range <> B.bv_sort w ||
       f.domain <> L.map (fun _ -> B.bv_sort w) args || not (sorts_match args f.domain)
    then None
    else if Cons? args && tag = B.op_and then Some (w, Nary Q.And)
    else if Cons? args && tag = B.op_or then Some (w, Nary Q.Or)
    else if Cons? args && tag = B.op_xor then Some (w, Nary Q.Xor)
    else if tag = B.op_not && L.length args = 1 then Some (w, Complement)
    else None
  | _, _ -> None

let negated_tag (f:func_decl) : bool =
  f.interp = Some B.op_xnor || f.interp = Some B.op_nand || f.interp = Some B.op_nor

let negate_result (expand:expansion) (f:func_decl) (args:list expr) : bool =
  if expand <> NegatedBitwise then false
  else if f.interp = Some B.op_xnor then L.length args >= 2 && X.complemented (L.length args)
  else (f.interp = Some B.op_nand || f.interp = Some B.op_nor) && Cons? args

let classify_expanded (expand:expansion) (f:func_decl) (args:list expr) : option (pos & operation) =
  if expand = OpaqueAtoms then classify f args
  else if f.interp = Some B.op_xnor && L.length args = 1
  then classify { f with interp = Some B.op_not } args
  else if expand = NegatedBitwise && f.interp = Some B.op_xnor && L.length args >= 2
  then classify { f with interp = Some B.op_xor } args
  else if negate_result expand f args then
    classify { f with interp = Some (if f.interp = Some B.op_nand then B.op_and
                                    else if f.interp = Some B.op_nor then B.op_or else B.op_xor) } args
  else classify f args

let project_result (negate:bool) (p:Q.skeleton) : Q.skeleton = if negate then Q.Not p else p

let rec cut_expanded (expand:expansion) (fuel:nat) (w:pos) (k:nat) (e:expr)
  : Tot (option Q.skeleton) (decreases %[fuel; 0]) =
  if fuel = 0 || k >= w || get_sort e <> B.bv_sort w then None
  else match B.numeral e with
  | Some (q, n) -> if q = w then Some (Q.Bool (bit n k)) else None
  | None ->
    (match e with
     | App f args ->
       (match classify_expanded expand f args with
        | Some (q, Nary op) ->
          if q <> w then None
          else (match cut_args_expanded expand (fuel - 1) w k args with
                | Some ps -> Some (project_result (negate_result expand f args) (Q.Nary op ps))
                | None -> None)
        | Some (q, Complement) ->
          (match args with
           | [x] -> if q <> w then None
                    else (match cut_expanded expand (fuel - 1) w k x with
                          | Some p -> Some (project_result (negate_result expand f args) (Q.Not p))
                          | None -> None)
           | _ -> None)
        | None -> Some (Q.Atom e))
     | _ -> Some (Q.Atom e))

and cut_args_expanded (expand:expansion) (fuel:nat) (w:pos) (k:nat) (args:list expr)
  : Tot (option (list Q.skeleton)) (decreases %[fuel; 1; args]) =
  match args with
  | [] -> Some []
  | e :: rest ->
    (match cut_expanded expand fuel w k e, cut_args_expanded expand fuel w k rest with
     | Some p, Some ps -> Some (p :: ps)
     | _, _ -> None)

let cut (fuel:nat) (w:pos) (k:nat) (e:expr) : option Q.skeleton =
  cut_expanded OpaqueAtoms fuel w k e

let check_bit_expanded (expand:expansion) (w:pos) (k:nat) (a b:expr) : bool =
  match cut_expanded expand 64 w k a, cut_expanded expand 64 w k b with
  | Some p, Some q ->
    let atoms = Q.unique (Q.support p @ Q.support q) in
    if L.length atoms > 8 || w * pow2 (L.length atoms) > 65536 then false
    else Q.check_rows atoms (fun _ -> false) p q
  | _, _ -> false

let rec mentions_negated (fuel:nat) (e:expr) : Tot bool (decreases %[fuel; 0]) =
  if fuel = 0 then false
  else match e with
       | App f args -> negated_tag f || mentions_negated_args (fuel - 1) args
       | _ -> false

and mentions_negated_args (fuel:nat) (args:list expr) : Tot bool (decreases %[fuel; 1; args]) =
  match args with
  | [] -> false
  | e :: rest -> mentions_negated fuel e || mentions_negated_args fuel rest

let check_bit (w:pos) (k:nat) (a b:expr) : bool =
  check_bit_expanded OpaqueAtoms w k a b ||
  ((mentions_negated 64 a || mentions_negated 64 b) &&
   (check_bit_expanded NegatedBitwise w k a b || check_bit_expanded UnaryXnor w k a b))

let rec check_bits (w:pos) (start count:nat) (a b:expr)
  : Tot bool (decreases count) =
  if count = 0 then true
  else let previous : nat = count - 1 in
    check_bit w start a b && check_bits w (start + 1) previous a b

let check (a b:expr) : bool =
  if not (Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
          D.scoped [] a && D.scoped [] b) then false
  else match get_sort a with
       | SortApp (BvSymbol w) [] ->
         if w <= 0 || w > 4096 || get_sort b <> B.bv_sort w then false
         else check_bits w 0 w a b
       | _ -> false

let rec bits (number:expr -> GTot int) (k:nat) (args:list expr)
  : GTot (list bool) (decreases args) =
  match args with [] -> [] | e :: rest -> bit (number e) k :: bits number k rest

let rec calculate_nary (op:Q.nary_op) (xs:list bool) : Tot bool (decreases xs) =
  match xs with [] -> Q.neutral op | x :: rest -> Q.combine op x (calculate_nary op rest)

let calculate (op:operation) (xs:list bool) : bool =
  match op, xs with
  | Nary tag, _ -> calculate_nary tag xs
  | Complement, [x] -> not x
  | _, _ -> false

let calculate_expanded (expand:expansion) (f:func_decl) (args:list expr) (op:operation) (xs:list bool) : bool =
  if negate_result expand f args then not (calculate op xs) else calculate op xs

(* These are primitive pointwise operator meanings, not rewrite equations. *)
let model (number:expr -> GTot int) : prop =
  BV.add_model number /\
  (forall (f:func_decl) (args:list expr) (w:pos) (op:operation) (k:nat).
    D.scoped [] (App f args) /\ classify f args == Some (w, op) /\ k < w ==>
    bit (number (App f args)) k == calculate op (bits number k args))
  /\ (forall (f:func_decl) (args:list expr) (w:pos) (op:operation) (k:nat).
    D.scoped [] (App f args) /\ negated_tag f /\ f.interp <> Some B.op_xnor /\
    classify_expanded NegatedBitwise f args == Some (w, op) /\ k < w ==>
    bit (number (App f args)) k == calculate_expanded NegatedBitwise f args op (bits number k args))
  /\ (forall (f:func_decl) (args:list expr) (w:pos) (op:operation) (k:nat).
    D.scoped [] (App f args) /\ f.interp == Some B.op_xnor /\
    classify_expanded NegatedBitwise f args == Some (w, op) /\ k < w ==>
    X.evaluate (bits number k args) == Some (bit (number (App f args)) k))

val lemma_classified (number:expr -> GTot int) (expand:expansion)
                     (f:func_decl) (args:list expr) (w:pos) (op:operation) (k:nat)
  : Lemma (requires model number /\ D.scoped [] (App f args) /\
                    classify_expanded expand f args == Some (w, op) /\ k < w)
          (ensures bit (number (App f args)) k == calculate_expanded expand f args op (bits number k args))

val lemma_cut (number:expr -> GTot int) (expand:expansion) (fuel:nat) (w:pos) (k:nat) (e:expr) (p:Q.skeleton)
  : Lemma (requires model number /\ D.scoped [] e /\ cut_expanded expand fuel w k e == Some p)
          (ensures get_sort e == B.bv_sort w /\ k < w /\
                   Q.geval (valuation number k) p == bit (number e) k)


val lemma_cut_args (number:expr -> GTot int) (expand:expansion) (fuel:nat) (w:pos) (k:nat) (op:Q.nary_op)
                   (args:list expr) (ps:list Q.skeleton)
  : Lemma (requires model number /\ D.scoped_args [] args /\ cut_args_expanded expand fuel w k args == Some ps)
          (ensures Q.geval_args (valuation number k) op ps == calculate_nary op (bits number k args))


val lemma_check_bit (number:expr -> GTot int) (w:pos) (k:nat) (a b:expr)
  : Lemma (requires model number /\ D.scoped [] a /\ D.scoped [] b /\ check_bit w k a b)
          (ensures bit (number a) k == bit (number b) k)

val lemma_check_bits (number:expr -> GTot int) (w:pos) (start count:nat) (a b:expr)
  : Lemma (requires model number /\ D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w /\
                    start + count == w /\ check_bits w start count a b)
          (ensures number a / pow2 start == number b / pow2 start)


val lemma_check (number:expr -> GTot int) (a b:expr)
  : Lemma (requires model number /\ check a b)
          (ensures get_sort a == get_sort b /\ number a == number b)
