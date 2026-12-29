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

let rec lemma_bits_length (number:expr -> GTot int) (k:nat) (args:list expr)
  : Lemma (L.length (bits number k args) == L.length args) (decreases args) =
  match args with
  | [] -> ()
  | _ :: rest -> lemma_bits_length number k rest

let rec lemma_xor (xs:list bool)
  : Lemma (calculate_nary Q.Xor xs == X.xor xs) (decreases xs) =
  match xs with
  | [] -> ()
  | _ :: rest -> lemma_xor rest

let lemma_classified (number:expr -> GTot int) (expand:expansion)
                     (f:func_decl) (args:list expr) (w:pos) (op:operation) (k:nat)
  : Lemma (requires model number /\ D.scoped [] (App f args) /\
                    classify_expanded expand f args == Some (w, op) /\ k < w)
          (ensures bit (number (App f args)) k == calculate_expanded expand f args op (bits number k args)) =
  if expand <> OpaqueAtoms && f.interp = Some B.op_xnor then (
    assert (classify_expanded NegatedBitwise f args == Some (w, op));
    assert (Cons? args);
    lemma_bits_length number k args;
    lemma_xor (bits number k args);
    X.lemma_evaluate (bits number k args);
    assert (X.evaluate (bits number k args) == Some (bit (number (App f args)) k));
    match args with
    | [] -> ()
    | [_] -> assert (op == Complement)
    | _ -> assert (op == Nary Q.Xor))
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
  assert (0 <= number a /\ number a < pow2 w /\ 0 <= number b /\ number b < pow2 w);
  if count = 0 then (
    M.small_div (number a) (pow2 w);
    M.small_div (number b) (pow2 w))
  else (
    lemma_check_bit number w start a b;
    lemma_check_bits number w (start + 1) (count - 1) a b;
    assert (number a / pow2 (start + 1) >= 0 /\ number b / pow2 (start + 1) >= 0)
      by (FStar.Tactics.V2.smt_sync' 0 0);
    BV.lemma_projection_step (number a) start (bit (number a) start) (number a / pow2 (start + 1));
    BV.lemma_projection_step (number b) start (bit (number b) start) (number b / pow2 (start + 1));
    assert (number a / pow2 start == number b / pow2 start)
      by (FStar.Tactics.V2.smt_sync' 0 0))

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
