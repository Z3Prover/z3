module Z3.Bv.UnsignedSplit

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module M = FStar.Math.Lemmas
module R = Z3.Proof.Clause

let lemma_numeric width m x y =
  M.pow2_plus m (width - m);
  M.lemma_div_mod x (pow2 m);
  assert (0 <= x / pow2 m /\ x / pow2 m < pow2 (width - m));
  M.small_mod (x / pow2 m) (pow2 (width - m));
  if x / pow2 m = 0 then ()
  else M.lemma_mult_le_right (pow2 m) 1 (x / pow2 m)

let lemma_zero_prefix (number:expr -> GTot int) (truth:expr -> GTot bool) (e:expr) (m:pos)
  : Lemma (requires BV.word_model number truth /\ D.scoped [] e /\ zero_prefix_width e == Some m)
          (ensures 0 <= number e /\ number e < pow2 m)
  =
  match B.concat_parts e with
  | Some c ->
    BV.lemma_concat_parts number truth e c;
    BV.lemma_numeral_parts number truth c.left c.left_width 0;
    assert (get_sort c.right == B.bv_sort c.right_width);
    assert (0 <= number c.right /\ number c.right < pow2 c.right_width)
  | None -> ()

let lemma_classify (number:expr -> GTot int) (truth:expr -> GTot bool) (e:expr) (p:partition)
  : Lemma (requires BV.order_model number truth /\ D.scoped [] e /\ classify e == Some p)
          (ensures p.width <= 4096 /\ D.scoped [] p.left /\ D.scoped [] p.right /\
                   get_sort p.left == B.bv_sort p.width /\ get_sort p.right == B.bv_sort p.width /\
                   get_sort e == bool_sort /\ truth e == (number p.left <= number p.right) /\
                   0 <= number p.left /\ number p.left < pow2 p.width /\
                   0 <= number p.right /\ number p.right < pow2 p.width /\
                   (if p.bounded_left then number p.left else number p.right) < pow2 p.low_width)
  =
  match B.unsigned_parts e with
  | Some c ->
    BV.lemma_unsigned_parts number truth e c;
    assert (BV.range_model number);
    (match zero_prefix_width c.rhs with
    | Some m -> lemma_zero_prefix number truth c.rhs m
    | None ->
      (match zero_prefix_width c.lhs with
       | Some m -> lemma_zero_prefix number truth c.lhs m
       | None ->
         (match B.numeral c.lhs with
          | Some (w, n) ->
            BV.lemma_numeral_parts number truth c.lhs w n;
            let m = B.needed_width w n in
            assert (n < pow2 m)
          | None -> ())))
  | None -> ()

private let lemma_boolean_pair (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires BV.boolean_model truth /\ D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == bool_sort /\ get_sort b == bool_sort)
          (ensures D.scoped_args [] [a; b] /\
                   L.for_all (fun e -> get_sort e = bool_sort) [a; b] /\
                   L.map (fun _ -> bool_sort) [a; b] == [bool_sort; bool_sort] /\
                   D.scoped [] (App (R.and_decl [a; b]) [a; b]) /\
                   get_sort (App (R.and_decl [a; b]) [a; b]) == bool_sort /\
                   truth (App (R.and_decl [a; b]) [a; b]) == (truth a && truth b))
  =
  assert (D.scoped_args [] [b]);
  assert (L.for_all (fun e -> get_sort e = bool_sort) [b]);
  assert (L.for_all (fun e -> get_sort e = bool_sort) [a; b]);
  assert (L.map (fun (_:expr) -> bool_sort) [] == []);
  assert (L.map (fun _ -> bool_sort) [b] == [bool_sort]);
  assert (L.map (fun _ -> bool_sort) [a; b] == [bool_sort; bool_sort]);
  BV.lemma_boolean_junction truth [a; b];
  assert (BV.truth_all truth [] == true);
  assert (BV.truth_all truth [b] == truth b);
  assert (BV.truth_all truth [a; b] == (truth a && truth b))

let lemma_formula (number:expr -> GTot int) (truth:expr -> GTot bool) (p:partition)
  : Lemma (requires model number truth /\ p.width <= 4096 /\
                    D.scoped [] p.left /\ D.scoped [] p.right /\
                    get_sort p.left == B.bv_sort p.width /\ get_sort p.right == B.bv_sort p.width /\
                    (if p.bounded_left then number p.left else number p.right) < pow2 p.low_width)
          (ensures D.scoped [] (formula p) /\ get_sort (formula p) == bool_sort /\
                   truth (formula p) == (number p.left <= number p.right))
  =
  let w = p.width in
  let m = p.low_width in
  let x = if p.bounded_left then p.right else p.left in
  let y = if p.bounded_left then p.left else p.right in
  let upper = B.order_slice w (w - 1) m x in
  let zero = B.literal (w - m) 0 in
  let guard = R.mk_eq_expr upper zero in
  let low_left = B.order_slice w (m - 1) 0 p.left in
  let low_right = B.order_slice w (m - 1) 0 p.right in
  let lower = B.unsigned m B.op_ule low_left low_right in
  assert (BV.range_model number);
  assert (0 <= number x /\ number x < pow2 w /\ 0 <= number y);
  BV.lemma_slice_shape w (w - 1) m x;
  BV.lemma_extract_parts number truth upper
    { B.source_width = w; B.high = w - 1; B.low = m; B.operand = x };
  BV.lemma_literal number truth (w - m) 0;
  BV.lemma_slice_shape w (m - 1) 0 p.left;
  BV.lemma_slice_shape w (m - 1) 0 p.right;
  BV.lemma_low_slice number truth w m p.left;
  BV.lemma_low_slice number truth w m p.right;
  BV.lemma_unsigned_shape m B.op_ule low_left low_right;
  BV.lemma_unsigned_parts number truth lower
    { B.width = m; B.relation = B.op_ule; B.lhs = low_left; B.rhs = low_right };
  BV.lemma_equality_shape upper zero;
  assert (truth guard == (number upper = 0));
  M.small_mod (number y) (pow2 m);
  lemma_numeric w m (number x) (number y);
  lemma_boolean_pair truth guard lower;
  if p.bounded_left then (
    BV.lemma_boolean_app implies_decl [guard; lower];
    assert (formula p == App implies_decl [guard; lower]);
    assert (truth (formula p) == (not (truth guard) || truth lower)))
  else (
    assert (formula p == App (R.and_decl [guard; lower]) [guard; lower]);
    assert (truth (formula p) == (truth guard && truth lower)))

let lemma_rewrite number truth e result =
  match classify e with
  | Some p ->
    lemma_classify number truth e p;
    lemma_formula number truth p
  | None -> ()

let lemma_check number truth a b =
  if rewrite a = Some b then lemma_rewrite number truth a b
  else lemma_rewrite number truth b a
