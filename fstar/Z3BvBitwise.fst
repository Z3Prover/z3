module Z3BvBitwise

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3AstTheory
open FStar.List.Tot
module B = Z3BvSyntax
module BV = Z3SortedBv
module D = Z3ExprScope
module L = FStar.List.Tot
module M = FStar.Math.Lemmas
module Q = Z3BoundedBoolEquiv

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
  if expand = NegatedBitwise then negated_tag f && L.length args = 2 else false

let classify_expanded (expand:expansion) (f:func_decl) (args:list expr) : option (pos & operation) =
  if expand = OpaqueAtoms then classify f args
  else if f.interp = Some B.op_xnor && L.length args = 1
  then classify { f with interp = Some B.op_not } args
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
  else check_bit w start a b && check_bits w (start + 1) (count - 1) a b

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
    D.scoped [] (App f args) /\ negated_tag f /\
    classify_expanded NegatedBitwise f args == Some (w, op) /\ k < w ==>
    bit (number (App f args)) k == calculate_expanded NegatedBitwise f args op (bits number k args))

let lemma_classified (number:expr -> GTot int) (expand:expansion)
                     (f:func_decl) (args:list expr) (w:pos) (op:operation) (k:nat)
  : Lemma (requires model number /\ D.scoped [] (App f args) /\
                    classify_expanded expand f args == Some (w, op) /\ k < w)
          (ensures bit (number (App f args)) k == calculate_expanded expand f args op (bits number k args)) =
  if expand = UnaryXnor && f.interp = Some B.op_xnor then (
    assert (L.length args == 1);
    assert (classify_expanded NegatedBitwise f args == Some (w, op));
    assert (negated_tag f);
    assert (bit (number (App f args)) k == calculate_expanded NegatedBitwise f args op (bits number k args));
    assert (calculate_expanded NegatedBitwise f args op (bits number k args) == calculate op (bits number k args));
    assert (calculate_expanded expand f args op (bits number k args) == calculate op (bits number k args));
    assert (bit (number (App f args)) k == calculate_expanded expand f args op (bits number k args))
      by (FStar.Tactics.V2.smt_sync' 0 0))
  else if expand = NegatedBitwise && negated_tag f then ()
  else assert (classify f args == Some (w, op))

let rec lemma_cut (number:expr -> GTot int) (expand:expansion) (fuel:nat) (w:pos) (k:nat) (e:expr) (p:Q.skeleton)
  : Lemma (requires model number /\ D.scoped [] e /\ cut_expanded expand fuel w k e == Some p)
          (ensures get_sort e == B.bv_sort w /\ k < w /\
                   Q.geval (valuation number k) p == bit (number e) k)
          (decreases %[fuel; 0]) =
  match B.numeral e with
  | Some _ -> ()
  | None ->
    (match e with
     | App f args ->
       (match classify_expanded expand f args with
        | Some (q, Nary op) ->
          assert (q == w);
          let ps = Some?.v (cut_args_expanded expand (fuel - 1) w k args) in
          lemma_cut_args number expand (fuel - 1) w k op args ps;
          lemma_classified number expand f args q (Nary op) k;
          if negate_result expand f args then () else ()
        | Some (q, Complement) ->
          assert (q == w);
          lemma_classified number expand f args q Complement k;
          (match args with
           | [x] ->
             lemma_cut number expand (fuel - 1) w k x (Some?.v (cut_expanded expand (fuel - 1) w k x));
             if negate_result expand f args then () else ()
           | _ -> ())
        | None -> ())
     | _ -> ())

and lemma_cut_args (number:expr -> GTot int) (expand:expansion) (fuel:nat) (w:pos) (k:nat) (op:Q.nary_op)
                   (args:list expr) (ps:list Q.skeleton)
  : Lemma (requires model number /\ D.scoped_args [] args /\ cut_args_expanded expand fuel w k args == Some ps)
          (ensures Q.geval_args (valuation number k) op ps == calculate_nary op (bits number k args))
          (decreases %[fuel; 1; args]) =
  match args with
  | [] -> ()
  | e :: rest ->
    let p = Some?.v (cut_expanded expand fuel w k e) in
    let tail = Some?.v (cut_args_expanded expand fuel w k rest) in
    lemma_cut number expand fuel w k e p;
    lemma_cut_args number expand fuel w k op rest tail

let lemma_check_bit (number:expr -> GTot int) (w:pos) (k:nat) (a b:expr)
  : Lemma (requires model number /\ D.scoped [] a /\ D.scoped [] b /\ check_bit w k a b)
          (ensures bit (number a) k == bit (number b) k) =
  let expand = if check_bit_expanded OpaqueAtoms w k a b then OpaqueAtoms
               else if check_bit_expanded NegatedBitwise w k a b then NegatedBitwise else UnaryXnor in
  assert (check_bit_expanded expand w k a b);
  let p = Some?.v (cut_expanded expand 64 w k a) in
  let q = Some?.v (cut_expanded expand 64 w k b) in
  let atoms = Q.unique (Q.support p @ Q.support q) in
  Q.lemma_mem_append (Q.support p) (Q.support q);
  Q.lemma_unique_mem (Q.support p @ Q.support q);
  lemma_cut number expand 64 w k a p;
  lemma_cut number expand 64 w k b q;
  Q.lemma_check_rows_sound_ghost atoms (fun _ -> false) (valuation number k) p q;
  assert (bit (number a) k == bit (number b) k) by (FStar.Tactics.V2.smt_sync' 0 0)

let rec lemma_check_bits (number:expr -> GTot int) (w:pos) (start count:nat) (a b:expr)
  : Lemma (requires model number /\ D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w /\
                    start + count == w /\ check_bits w start count a b)
          (ensures number a / pow2 start == number b / pow2 start)
          (decreases count) =
  if count = 0 then (
    M.small_div (number a) (pow2 w);
    M.small_div (number b) (pow2 w))
  else (
    lemma_check_bit number w start a b;
    lemma_check_bits number w (start + 1) (count - 1) a b;
    BV.lemma_projection_step (number a) start (bit (number a) start) (number a / pow2 (start + 1));
    BV.lemma_projection_step (number b) start (bit (number b) start) (number b / pow2 (start + 1)))

let lemma_check (number:expr -> GTot int) (a b:expr)
  : Lemma (requires model number /\ check a b)
          (ensures get_sort a == get_sort b /\ number a == number b) =
  match get_sort a with
  | SortApp (BvSymbol w) [] ->
    lemma_check_bits number w 0 w a b;
    assert_norm (pow2 0 == 1);
    BV.lemma_div_one (number a);
    BV.lemma_div_one (number b)
  | _ -> ()
