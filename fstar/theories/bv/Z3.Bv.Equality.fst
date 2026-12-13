module Z3.Bv.Equality

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module C = Z3.Bool.Conjunction
module D = Z3.Ast.Scope
module K = Z3.Bv.Bitwise
module L = FStar.List.Tot
module M = FStar.Math.Lemmas
module Q = Z3.Bool.TruthTable
module R = Z3.Proof.Clause
module S = Z3.Bv.Slice

let lemma_step (x y:nat) (k:nat)
  : Lemma (((K.bit x k = K.bit y k) &&
            x / pow2 (k + 1) = y / pow2 (k + 1)) ==
           (x / pow2 k = y / pow2 k))
  =
  M.small_div 0 (pow2 (k + 1));
  M.lemma_div_le 0 x (pow2 (k + 1));
  M.lemma_div_le 0 y (pow2 (k + 1));
  BV.lemma_projection_step x k (K.bit x k) (x / pow2 (k + 1));
  BV.lemma_projection_step y k (K.bit y k) (y / pow2 (k + 1));
  if K.bit x k = K.bit y k then () else ()

let rec lemma_equal_bits (number:expr -> GTot int) (truth:expr -> GTot bool)
                         (w:pos) (start count:nat) (a b:expr) (ps:list (Q.formula S.cell))
  : Lemma (requires S.model number /\ BV.choice_model number truth /\ S.guard_model number truth /\
                    D.scoped [] a /\ D.scoped [] b /\ get_sort a == B.bv_sort w /\
                    get_sort b == B.bv_sort w /\ start + count == w /\
                    equal_bits w start count a b == Some ps)
          (ensures Q.geval_args (S.value number truth) Q.And ps ==
                   (number a / pow2 start = number b / pow2 start))
          (decreases count) =
  assert (BV.range_model number);
  assert (0 <= number a /\ number a < pow2 w);
  assert (0 <= number b /\ number b < pow2 w);
  if count = 0 then (
    M.small_div (number a) (pow2 w);
    M.small_div (number b) (pow2 w))
  else (
    match S.normalize_bit S.NaryGuards 64 w start a,
          S.normalize_bit S.NaryGuards 64 w start b,
          equal_bits w (start + 1) (count - 1) a b with
    | Some p, Some q, Some rest ->
      S.lemma_normalize_bit number truth S.NaryGuards 64 w start a p;
      S.lemma_normalize_bit number truth S.NaryGuards 64 w start b q;
      lemma_equal_bits number truth w (start + 1) (count - 1) a b rest;
      lemma_step (number a) (number b) start
    | _, _, _ -> ())

let lemma_parts (e:expr) (p:word_equality)
  : Lemma (requires D.scoped [] e /\ equality_parts e == Some p)
          (ensures e == R.mk_eq_expr p.left p.right /\
                   D.scoped [] p.left /\ D.scoped [] p.right /\
                   get_sort p.left == B.bv_sort p.width /\ get_sort p.right == B.bv_sort p.width)
  =
  match e with
  | App f [a; b] -> (match get_sort a with SortApp (BvSymbol _) [] -> () | _ -> ())
  | _ -> ()

let lemma_normalize_equality number truth e
  : Lemma (requires S.model number /\ BV.choice_model number truth /\ S.guard_model number truth /\
                    D.scoped [] e /\ get_sort e == bool_sort)
          (ensures Q.geval (S.value number truth) (normalize_equality e) == truth e)
  =
  match equality_parts e with
  | Some p ->
    (match equal_bits p.width 0 p.width p.left p.right with
     | Some ps ->
       lemma_parts e p;
       lemma_equal_bits number truth p.width 0 p.width p.left p.right ps;
       BV.lemma_div_one (number p.left);
       BV.lemma_div_one (number p.right);
       assert (truth e == (number p.left = number p.right))
     | None -> S.lemma_normalize_guard number truth S.NaryGuards 64 e)
  | None -> S.lemma_normalize_guard number truth S.NaryGuards 64 e

let rec lemma_normalize number truth e =
  match e with
  | App f args ->
    if f = R.and_decl args && L.for_all (fun x -> get_sort x = bool_sort) args
    then (
      lemma_normalize_args number truth args;
      assert (truth e == BV.truth_all truth args))
    else lemma_normalize_equality number truth e
  | _ -> lemma_normalize_equality number truth e

and lemma_normalize_args (number:expr -> GTot int) (truth:expr -> GTot bool) (args:list expr)
  : Lemma (requires S.model number /\ BV.choice_model number truth /\ S.guard_model number truth /\
                    D.scoped_args [] args /\ L.for_all (fun x -> get_sort x = bool_sort) args)
          (ensures Q.geval_args (S.value number truth) Q.And (normalize_args args) == BV.truth_all truth args)
          (decreases args)
  =
  match args with
  | [] -> ()
  | e :: rest -> lemma_normalize number truth e; lemma_normalize_args number truth rest

let lemma_check number truth a b =
  lemma_normalize number truth a;
  lemma_normalize number truth b;
  C.lemma_equivalent (S.value number truth) (normalize a) (normalize b)
