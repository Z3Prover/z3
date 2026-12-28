module Z3.Bv.Slice

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module K = Z3.Bv.Bitwise
module Q = Z3.Bool.TruthTable
module L = FStar.List.Tot
module M = FStar.Math.Lemmas
module R = Z3.Proof.Clause
module BS = Z3.Bool.Syntax

type cell =
  | Source : expr -> nat -> cell
  | Condition : expr -> cell

type shift_kind =
  | Left | LogicalRight | ArithmeticRight

type view =
  | Extract : pos -> nat -> expr -> view
  | Concat : list (pos & expr) -> view
  | Extend : bool -> pos -> expr -> view
  | Repeat : pos -> expr -> view
  | Rotate : bool -> pos -> nat -> expr -> view
  | Shift : shift_kind -> pos -> nat -> expr -> view
  | VariableShift : shift_kind -> pos -> expr -> expr -> view

type address = { width:pos; argument:expr; index:nat }

let bit_test (e:expr) : option address =
  match e with
  | App f [x] ->
    (match f.int_params with
     | [w; k] ->
       if w > 0 && w <= 4096 && k >= 0 && k < w &&
          f.interp = Some B.op_bit2bool && f.domain = [B.bv_sort w] &&
          f.range = bool_sort && get_sort x = B.bv_sort w
       then Some { width = w; argument = x; index = k } else None
     | _ -> None)
  | _ -> None

let rotation_index (left:bool) (w:pos) (amount k:nat) : nat =
  (if left then k + w - amount else k + amount) % w

let shift_index (op:shift_kind) (w:pos) (amount k:nat) : option nat =
  match op with
  | Left -> if k < amount then None else Some (k - amount)
  | LogicalRight -> if k + amount < w then Some (k + amount) else None
  | ArithmeticRight -> Some (if k + amount < w then k + amount else w - 1)

let rec widths (ps:list (pos & expr)) : Tot nat (decreases ps) =
  match ps with [] -> 0 | (w, _) :: rest -> w + widths rest

let rec operands (args:list expr) (ws:list int) (acc:list (pos & expr))
  : Tot (option (list (pos & expr))) (decreases args) =
  match args, ws with
  | [], [] -> Some acc
  | x :: rest, w :: tail ->
    if w <= 0 || w > 4096 || get_sort x <> B.bv_sort w then None
    else operands rest tail ((w, x) :: acc)
  | _, _ -> None

let rec select (k:nat) (ps:list (pos & expr)) : Tot (option address) (decreases ps) =
  match ps with
  | [] -> None
  | (w, x) :: rest ->
    if k < w then Some { width = w; argument = x; index = k }
    else select (k - w) rest

let classify (e:expr) : option (pos & view) =
  match e with
  | App f args ->
    if f.domain <> L.map get_sort args then None
    else if f.interp = Some B.op_concat then
      (match operands args f.int_params [] with
       | Some ps ->
         let w = widths ps in
         if w > 0 && w <= 4096 && f.range = B.bv_sort w then Some (w, Concat ps) else None
       | None -> None)
    else (match args, f.int_params with
          | [x], [w; h; l] ->
            if f.interp = Some B.op_extract && w > 0 && w <= 4096 &&
               l >= 0 && h >= l && h < w && get_sort x = B.bv_sort w &&
               f.range = B.bv_sort (h - l + 1)
            then Some (h - l + 1, Extract w l x) else None
          | [x], [w; extra] ->
            if (f.interp = Some B.op_rotate_left || f.interp = Some B.op_rotate_right) &&
               w > 0 && w <= 4096 && extra >= 0 && get_sort x = B.bv_sort w &&
               f.range = B.bv_sort w
            then Some (w, Rotate (f.interp = Some B.op_rotate_left) w (extra % w) x)
            else if f.interp = Some B.op_repeat && w > 0 && extra > 0 && w * extra <= 4096 &&
               get_sort x = B.bv_sort w && f.range = B.bv_sort (w * extra)
            then Some (w * extra, Repeat w x)
            else if (f.interp = Some B.op_zero_extend || f.interp = Some B.op_sign_extend) &&
               w > 0 && extra >= 0 && w + extra <= 4096 &&
               get_sort x = B.bv_sort w && f.range = B.bv_sort (w + extra)
            then Some (w + extra, Extend (f.interp = Some B.op_sign_extend) w x) else None
          | [x; amount], [w] ->
            if (f.interp = Some B.op_ext_rotate_left || f.interp = Some B.op_ext_rotate_right ||
                f.interp = Some B.op_shl || f.interp = Some B.op_lshr || f.interp = Some B.op_ashr) &&
               w > 0 && w <= 4096 && get_sort x = B.bv_sort w && f.range = B.bv_sort w
            then (match B.numeral amount with
                  | Some (q, n) ->
                    if q <> w || n < 0 then None
                    else if f.interp = Some B.op_shl then Some (w, Shift Left w n x)
                    else if f.interp = Some B.op_lshr then Some (w, Shift LogicalRight w n x)
                    else if f.interp = Some B.op_ashr then Some (w, Shift ArithmeticRight w n x)
                    else Some (w, Rotate (f.interp = Some B.op_ext_rotate_left) w (n % w) x)
                  | None ->
                    let malformed_literal =
                      match amount with App g _ -> g.interp = Some B.op_numeral | _ -> false in
                    if get_sort amount <> B.bv_sort w || malformed_literal then None
                    else if f.interp = Some B.op_shl then Some (w, VariableShift Left w amount x)
                    else if f.interp = Some B.op_lshr then Some (w, VariableShift LogicalRight w amount x)
                    else if f.interp = Some B.op_ashr then Some (w, VariableShift ArithmeticRight w amount x)
                    else None)
            else None
          | _, _ -> None)
  | _ -> None

type guard_projection =
  | OpaqueGuards | BooleanGuards | NaryGuards

let rec normalize_bit (project_guards:guard_projection) (fuel:nat) (w:pos) (k:nat) (e:expr)
  : Tot (option (Q.formula cell)) (decreases %[fuel; 1]) =
  if fuel = 0 || k >= w || get_sort e <> B.bv_sort w then None
  else match B.numeral e with
  | Some (q, n) -> if q = w then Some (Q.Bool (K.bit n k)) else None
  | None ->
    (match e with
     | App f args ->
       (match K.classify f args with
        | Some (q, K.Nary op) ->
          if q <> w then None
          else (match normalize_args project_guards (fuel - 1) w k args with
                | Some ps -> Some (Q.Nary op ps)
                | None -> None)
        | Some (q, K.Complement) ->
          (match args with
           | [x] -> if q <> w then None
                    else (match normalize_bit project_guards (fuel - 1) w k x with
                          | Some p -> Some (Q.Not p) | None -> None)
           | _ -> None)
        | None -> normalize_slice project_guards fuel w k e)
     | _ -> normalize_slice project_guards fuel w k e)

and normalize_slice (project_guards:guard_projection) (fuel:nat) (w:pos) (k:nat) (e:expr)
  : Tot (option (Q.formula cell)) (decreases %[fuel; 0]) =
  if fuel = 0 then None
  else match classify e with
     | None ->
       (match B.word_parts e with
        | Some (q, args) ->
          if project_guards <> OpaqueGuards && q = w && k < L.length args
          then Some (normalize_guard project_guards (fuel - 1) (L.index args k))
          else Some (Q.Atom (Source e k))
        | None -> (match B.ite_parts e with
        | Some (c, t, u) ->
          (match normalize_bit project_guards (fuel - 1) w k t, normalize_bit project_guards (fuel - 1) w k u with
           | Some p, Some q ->
             let guard = if project_guards <> OpaqueGuards then normalize_guard project_guards (fuel - 1) c
                         else Q.Atom (Condition c) in
             Some (Q.boolean_ite guard p q)
           | _, _ -> Some (Q.Atom (Source e k)))
        | None -> Some (Q.Atom (Source e k))))
     | Some (q, v) ->
       if q <> w then None
       else (match v with
             | Extract s low x -> normalize_bit project_guards (fuel - 1) s (low + k) x
             | Repeat s x -> normalize_bit project_guards (fuel - 1) s (k % s) x
             | Rotate left s amount x ->
               normalize_bit project_guards (fuel - 1) s (rotation_index left s amount k) x
             | Shift op s amount x ->
               (match shift_index op s amount k with
                | Some j -> normalize_bit project_guards (fuel - 1) s j x
                | None -> Some (Q.Bool false))
             | VariableShift _ s _ x ->
               if B.numeral x = Some (s, 0) then Some (Q.Bool false)
               else Some (Q.Atom (Source e k))
             | Concat ps ->
               (match select k ps with
                | Some a -> normalize_bit project_guards (fuel - 1) a.width a.index a.argument
                | None -> None)
             | Extend signed s x ->
               if k < s then normalize_bit project_guards (fuel - 1) s k x
               else if signed then normalize_bit project_guards (fuel - 1) s (s - 1) x
               else Some (Q.Bool false))

and normalize_args (project_guards:guard_projection) (fuel:nat) (w:pos) (k:nat) (args:list expr)
  : Tot (option (list (Q.formula cell))) (decreases %[fuel; 2; args]) =
  match args with
  | [] -> Some []
  | e :: rest ->
    (match normalize_bit project_guards fuel w k e, normalize_args project_guards fuel w k rest with
     | Some p, Some ps -> Some (p :: ps)
     | _, _ -> None)

and normalize_guard (project_guards:guard_projection) (fuel:nat) (e:expr)
  : Tot (Q.formula cell) (decreases %[fuel; 3]) =
  if fuel = 0 || get_sort e <> bool_sort then Q.Atom (Condition e)
  else if e = R.true_expr then Q.Bool true
  else if e = R.false_expr then Q.Bool false
  else match bit_test e with
  | Some a ->
    (match normalize_bit project_guards (fuel - 1) a.width a.index a.argument with
     | Some p -> p | None -> Q.Atom (Condition e))
  | None ->
    (match e with
     | App f args ->
       if (f = R.and_decl args || (project_guards = NaryGuards && f = R.or_decl args)) &&
          L.for_all (fun x -> get_sort x = bool_sort) args
       then Q.Nary (if f = R.and_decl args then Q.And else Q.Or) (normalize_guards project_guards (fuel - 1) args)
       else (match args with
     | [x] ->
       if f = R.not_decl && get_sort x = bool_sort
       then Q.Not (normalize_guard project_guards (fuel - 1) x) else Q.Atom (Condition e)
     | [x; y] ->
       if f = R.eq_decl bool_sort && get_sort x = bool_sort && get_sort y = bool_sort
       then Q.Eq (normalize_guard project_guards (fuel - 1) x) (normalize_guard project_guards (fuel - 1) y)
       else if (f = R.or_decl [x; y] || f = BS.boolean_xor_decl) &&
               get_sort x = bool_sort && get_sort y = bool_sort
       then Q.Nary (if f = BS.boolean_xor_decl then Q.Xor else Q.Or)
              [normalize_guard project_guards (fuel - 1) x; normalize_guard project_guards (fuel - 1) y]
       else if f = R.eq_decl (B.bv_sort 1) && get_sort x = B.bv_sort 1 && get_sort y = B.bv_sort 1
       then (match normalize_bit project_guards (fuel - 1) 1 0 x, normalize_bit project_guards (fuel - 1) 1 0 y with
             | Some p, Some q -> Q.Eq p q | _, _ -> Q.Atom (Condition e))
       else Q.Atom (Condition e)
     | [c; t; u] ->
       if f = BS.boolean_ite_decl && get_sort c = bool_sort &&
          get_sort t = bool_sort && get_sort u = bool_sort
       then Q.boolean_ite (normalize_guard project_guards (fuel - 1) c)
              (normalize_guard project_guards (fuel - 1) t) (normalize_guard project_guards (fuel - 1) u)
       else Q.Atom (Condition e)
     | _ -> Q.Atom (Condition e))
     | _ -> Q.Atom (Condition e))

and normalize_guards (project_guards:guard_projection) (fuel:nat) (args:list expr)
  : Tot (list (Q.formula cell)) (decreases %[fuel; 4; args]) =
  match args with
  | [] -> []
  | x :: rest -> normalize_guard project_guards fuel x :: normalize_guards project_guards fuel rest

val lemma_guard_not (projection:guard_projection) (fuel:pos) (x:expr)
  : Lemma (requires get_sort x == bool_sort)
          (ensures normalize_guard projection fuel (App R.not_decl [x]) ==
            Q.Not (normalize_guard projection (fuel - 1) x))

val lemma_guard_boolean_equality (projection:guard_projection) (fuel:pos) (x y:expr)
  : Lemma (requires get_sort x == bool_sort /\ get_sort y == bool_sort)
          (ensures normalize_guard projection fuel (App (R.eq_decl bool_sort) [x; y]) ==
            Q.Eq (normalize_guard projection (fuel - 1) x)
                 (normalize_guard projection (fuel - 1) y))

let equivalent (w:pos) (p q:Q.formula cell) : bool =
  if p = q then true
  else let atoms = Q.unique (L.append (Q.support p) (Q.support q)) in
       if L.length atoms > 8 || w * pow2 (L.length atoms) > 65536 then false
       else Q.check_rows atoms (fun _ -> false) p q

let check_bit_mode (project_guards:guard_projection) (w:pos) (k:nat) (a b:expr) : bool =
  match normalize_bit project_guards 64 w k a, normalize_bit project_guards 64 w k b with
  | Some p, Some q ->
    equivalent w p q
  | _, _ -> false

let check_bit (w:pos) (k:nat) (a b:expr) : bool =
  check_bit_mode OpaqueGuards w k a b || check_bit_mode BooleanGuards w k a b ||
  check_bit_mode NaryGuards w k a b

let rec check_bits (w:pos) (start count:nat) (a b:expr)
  : Tot bool (decreases count) =
  if count = 0 then true
  else
    let remaining : nat = count - 1 in
    check_bit w start a b && check_bits w (start + 1) remaining a b

let check (a b:expr) : bool =
  if not (Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
          D.scoped [] a && D.scoped [] b) then false
  else match get_sort a with
       | SortApp (BvSymbol w) [] ->
         if w <= 0 || w > 4096 || get_sort b <> B.bv_sort w then false
         else check_bits w 0 w a b
       | _ -> false

let check_boolean (a b:expr) : bool =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b && get_sort a = bool_sort && get_sort b = bool_sort &&
  (equivalent 1 (normalize_guard BooleanGuards 64 a) (normalize_guard BooleanGuards 64 b) ||
   equivalent 1 (normalize_guard NaryGuards 64 a) (normalize_guard NaryGuards 64 b))

let value (number:expr -> GTot int) (truth:expr -> GTot bool) (c:cell) : GTot bool =
  match c with Source e k -> K.bit (number e) k | Condition e -> truth e

let primitive (number:expr -> GTot int) (k:nat) (v:view) : GTot bool =
  match v with
  | Extract _ low x -> K.bit (number x) (low + k)
  | Repeat s x -> K.bit (number x) (k % s)
  | Rotate left s amount x -> K.bit (number x) (rotation_index left s amount k)
  | Shift op s amount x ->
    (match shift_index op s amount k with Some j -> K.bit (number x) j | None -> false)
  | VariableShift op s amount x ->
    (match shift_index op s (FStar.UInt.to_uint_t s (number amount)) k with
     | Some j -> K.bit (number x) j | None -> false)
  | Concat ps ->
    (match select k ps with Some a -> K.bit (number a.argument) a.index | None -> false)
  | Extend signed s x ->
    if k < s then K.bit (number x) k
    else signed && K.bit (number x) (s - 1)

(* Primitive bit-address meanings, including symbolic-count shifts. *)
let model (number:expr -> GTot int) : prop =
  K.model number /\
  (forall (e:expr) (w:pos) (v:view) (k:nat).
    D.scoped [] e /\ classify e == Some (w, v) /\ k < w ==>
    K.bit (number e) k == primitive number k v)

let guard_model (number:expr -> GTot int) (truth:expr -> GTot bool) : prop =
  BV.order_model number truth /\
  (forall (e:expr) (a:address).
    D.scoped [] e /\ bit_test e == Some a ==>
    truth e == K.bit (number a.argument) a.index)

let valid_operands (ps:list (pos & expr)) : bool =
  L.for_all (fun (p:pos & expr) -> let w, x = p in D.scoped [] x && get_sort x = B.bv_sort w) ps

val lemma_operands (args:list expr) (ws:list int) (acc ps:list (pos & expr))
  : Lemma (requires D.scoped_args [] args /\ valid_operands acc /\ operands args ws acc == Some ps)
          (ensures valid_operands ps)


val lemma_select (k:nat) (ps:list (pos & expr)) (a:address)
  : Lemma (requires valid_operands ps /\ select k ps == Some a)
          (ensures D.scoped [] a.argument /\ get_sort a.argument == B.bv_sort a.width /\ a.index < a.width)


let valid_view (v:view) : bool =
  match v with
  | Extract w _ x | Extend _ w x | Repeat w x | Rotate _ w _ x | Shift _ w _ x ->
    D.scoped [] x && get_sort x = B.bv_sort w
  | Concat ps -> valid_operands ps
  | VariableShift _ w amount x ->
    D.scoped [] x && get_sort x = B.bv_sort w &&
    D.scoped [] amount && get_sort amount = B.bv_sort w

val lemma_classify (e:expr) (w:pos) (v:view)
  : Lemma (requires D.scoped [] e /\ classify e == Some (w, v))
          (ensures get_sort e == B.bv_sort w /\ valid_view v)

val lemma_bit_test (e:expr) (a:address)
  : Lemma (requires D.scoped [] e /\ bit_test e == Some a)
          (ensures D.scoped [] a.argument /\ get_sort a.argument == B.bv_sort a.width /\
                   a.index < a.width /\ get_sort e == bool_sort)

val lemma_one_bit_equal (a b:int)
  : Lemma (requires 0 <= a /\ a < 2 /\ 0 <= b /\ b < 2)
          (ensures (K.bit a 0 = K.bit b 0) == (a = b))

val lemma_guard_equality (number:expr -> GTot int) (truth:expr -> GTot bool) (x y:expr)
  : Lemma (requires BV.order_model number truth /\ D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == B.bv_sort 1 /\ get_sort y == B.bv_sort 1)
          (ensures truth (R.mk_eq_expr x y) == (K.bit (number x) 0 = K.bit (number y) 0))

val lemma_packed_bit (truth:expr -> GTot bool) (args:list expr) (k:nat)
  : Lemma (requires D.scoped_args [] args /\ L.for_all (fun e -> get_sort e = bool_sort) args /\
                    k < L.length args)
          (ensures D.scoped [] (L.index args k) /\ get_sort (L.index args k) == bool_sort /\
                   K.bit (B.bits_number (BV.bit_values truth args)) k == truth (L.index args k))


val lemma_packed_word (number:expr -> GTot int) (truth:expr -> GTot bool)
                      (e:expr) (w:pos) (args:list expr) (k:nat)
  : Lemma (requires BV.word_model number truth /\ D.scoped [] e /\
                    B.word_parts e == Some (w, args) /\ k < w)
          (ensures k < L.length args /\ D.scoped [] (L.index args k) /\
                   get_sort (L.index args k) == bool_sort /\
                   K.bit (number e) k == truth (L.index args k))

#push-options "--fuel 6"
val lemma_binary_guard (rho:cell -> GTot bool) (op:Q.nary_op) (p q:Q.formula cell)
  : Lemma (Q.geval rho (Q.Nary op [p; q]) == Q.combine op (Q.geval rho p) (Q.geval rho q))

val lemma_guard_junction (project_guards:guard_projection) (fuel:pos) (args:list expr) (conjunction:bool)
  : Lemma (requires L.for_all (fun x -> get_sort x = bool_sort) args /\
                    (conjunction \/ project_guards = NaryGuards))
          (ensures normalize_guard project_guards fuel (App (if conjunction then R.and_decl args else R.or_decl args) args) ==
                   Q.Nary (if conjunction then Q.And else Q.Or) (normalize_guards project_guards (fuel - 1) args))

#pop-options

val lemma_normalize_bit (number:expr -> GTot int) (truth:expr -> GTot bool)
                           (project_guards:guard_projection) (fuel:nat) (w:pos) (k:nat) (e:expr) (c:Q.formula cell)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    D.scoped [] e /\ normalize_bit project_guards fuel w k e == Some c)
          (ensures get_sort e == B.bv_sort w /\ k < w /\ Q.geval (value number truth) c == K.bit (number e) k)


val lemma_normalize_slice (number:expr -> GTot int) (truth:expr -> GTot bool)
                          (project_guards:guard_projection) (fuel:nat) (w:pos) (k:nat) (e:expr)
                          (c:Q.formula cell)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    D.scoped [] e /\ get_sort e == B.bv_sort w /\ k < w /\
                    normalize_slice project_guards fuel w k e == Some c)
          (ensures Q.geval (value number truth) c == K.bit (number e) k)


val lemma_normalize_args (number:expr -> GTot int) (truth:expr -> GTot bool)
                         (project_guards:guard_projection) (fuel:nat) (w:pos) (k:nat) (op:Q.nary_op)
                         (args:list expr) (ps:list (Q.formula cell))
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    D.scoped_args [] args /\ normalize_args project_guards fuel w k args == Some ps)
          (ensures Q.geval_args (value number truth) op ps == K.calculate_nary op (K.bits number k args))


val lemma_normalize_guard (number:expr -> GTot int) (truth:expr -> GTot bool)
                          (project_guards:guard_projection) (fuel:nat) (e:expr)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    D.scoped [] e /\ get_sort e == bool_sort)
          (ensures Q.geval (value number truth) (normalize_guard project_guards fuel e) == truth e)


val lemma_normalize_guards (number:expr -> GTot int) (truth:expr -> GTot bool)
                           (project_guards:guard_projection) (fuel:nat) (args:list expr)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    D.scoped_args [] args /\ L.for_all (fun e -> get_sort e = bool_sort) args)
          (ensures Q.geval_args (value number truth) Q.And
                     (normalize_guards project_guards fuel args) == BV.truth_all truth args /\
                   Q.geval_args (value number truth) Q.Or
                     (normalize_guards project_guards fuel args) == BV.truth_any truth args)


val lemma_equivalent (rho:cell -> GTot bool) (w:pos) (p q:Q.formula cell)
  : Lemma (requires equivalent w p q) (ensures Q.geval rho p == Q.geval rho q)

val lemma_check_boolean (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    check_boolean a b)
          (ensures D.scoped [] a /\ D.scoped [] b /\ get_sort a == bool_sort /\
                   get_sort b == bool_sort /\ truth a == truth b)

val lemma_check_bit_mode (number:expr -> GTot int) (truth:expr -> GTot bool)
                         (project_guards:guard_projection) (w:pos) (k:nat) (a b:expr)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    D.scoped [] a /\ D.scoped [] b /\ check_bit_mode project_guards w k a b)
          (ensures K.bit (number a) k == K.bit (number b) k)

val lemma_check_bit (number:expr -> GTot int) (truth:expr -> GTot bool) (w:pos) (k:nat) (a b:expr)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    D.scoped [] a /\ D.scoped [] b /\ check_bit w k a b)
          (ensures K.bit (number a) k == K.bit (number b) k)

val lemma_check_bits (number:expr -> GTot int) (truth:expr -> GTot bool)
                        (w:pos) (start count:nat) (a b:expr)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w /\
                    start + count == w /\ check_bits w start count a b)
          (ensures number a / pow2 start == number b / pow2 start)


val lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\ check a b)
          (ensures get_sort a == get_sort b /\ number a == number b)
