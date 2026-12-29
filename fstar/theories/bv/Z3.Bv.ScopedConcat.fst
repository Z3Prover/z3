module Z3.Bv.ScopedConcat

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module M = FStar.Math.Lemmas
module R = Z3.Proof.Clause

#push-options "--fuel 5"
private let lemma_shape (scope:list sort) (word v:expr) (c:B.concatenation)
  : Lemma (requires D.scoped scope word /\ D.scoped scope v /\ B.concat_parts word == Some c /\
                    get_sort v == get_sort word)
          (ensures c.left_width + c.right_width <= 4096 /\
                   get_sort v == B.bv_sort (c.left_width + c.right_width) /\
                   D.scoped scope c.left /\ D.scoped scope c.right /\
                   get_sort c.left == B.bv_sort c.left_width /\
                   get_sort c.right == B.bv_sort c.right_width /\
                   D.scoped scope (projection c v true) /\ D.scoped scope (projection c v false) /\
                   get_sort (projection c v true) == B.bv_sort c.left_width /\
                   get_sort (projection c v false) == B.bv_sort c.right_width /\
                   B.extract_parts (projection c v true) ==
                     Some { B.source_width = c.left_width + c.right_width;
                            B.high = c.left_width + c.right_width - 1;
                            B.low = c.right_width; B.operand = v } /\
                   B.extract_parts (projection c v false) ==
                     Some { B.source_width = c.left_width + c.right_width;
                            B.high = c.right_width - 1; B.low = 0; B.operand = v }) =
  match word with App f [_; _] -> (match f.int_params with [_; _] -> () | _ -> ()) | _ -> ()
#pop-options

#push-options "--fuel 1 --ifuel 0"
private let lemma_concat_value (scope:list sort) (number:expr -> GTot int) (truth:expr -> GTot bool)
                               (e:expr) (c:B.concatenation)
  : Lemma (requires model scope number truth /\ D.scoped scope e /\ B.concat_parts e == Some c)
          (ensures number e == number c.left * pow2 c.right_width + number c.right) =
  ()

private let lemma_extract_value (scope:list sort) (number:expr -> GTot int) (truth:expr -> GTot bool)
                                (e:expr) (s:B.extraction)
  : Lemma (requires model scope number truth /\ D.scoped scope e /\ B.extract_parts e == Some s)
          (ensures number e == (number s.operand / pow2 s.low) % pow2 (s.high - s.low + 1)) =
  ()

private let lemma_equality (scope:list sort) (number:expr -> GTot int) (truth:expr -> GTot bool)
                           (w:pos) (x y:expr)
  : Lemma (requires model scope number truth /\ D.scoped scope x /\ D.scoped scope y /\
                    get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w)
          (ensures truth (R.mk_eq_expr x y) == (number x = number y)) =
  ()

private let lemma_conjunction (scope:list sort) (number:expr -> GTot int) (truth:expr -> GTot bool)
                              (args:list expr)
  : Lemma (requires model scope number truth /\ D.scoped_args scope args /\
                    FStar.List.Tot.for_all (fun e -> get_sort e = bool_sort) args)
          (ensures truth (App (R.and_decl args) args) == BV.truth_all truth args) =
  ()
#pop-options

#push-options "--fuel 4 --ifuel 2"
private let lemma_equality_shape (scope:list sort) (w:pos) (x y:expr)
  : Lemma (requires D.scoped scope x /\ D.scoped scope y /\
                    get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w)
          (ensures D.scoped scope (R.mk_eq_expr x y) /\ get_sort (R.mk_eq_expr x y) == bool_sort) =
  ()
#pop-options

private let lemma_rewrite (scope:list sort) (number:expr -> GTot int) (truth:expr -> GTot bool)
                          (a b:expr)
  : Lemma (requires model scope number truth /\ D.scoped scope a /\ rewrite a == Some b)
          (ensures get_sort a == bool_sort /\ get_sort b == bool_sort /\ truth a == truth b) =
  match a with
  | App _ [word; v] ->
    let c = Some?.v (B.concat_parts word) in
    lemma_shape scope word v c;
    let high = projection c v true in
    let low = projection c v false in
    assert (a == R.mk_eq_expr word v) by (FStar.Tactics.V2.smt_sync' 1 0);
    lemma_concat_value scope number truth word c;
    lemma_extract_value scope number truth high
      { B.source_width = c.left_width + c.right_width;
        B.high = c.left_width + c.right_width - 1; B.low = c.right_width; B.operand = v };
    lemma_extract_value scope number truth low
      { B.source_width = c.left_width + c.right_width;
        B.high = c.right_width - 1; B.low = 0; B.operand = v };
    assert (0 <= number c.right /\ number c.right < pow2 c.right_width);
    assert (0 <= number v /\ number v < pow2 (c.left_width + c.right_width));
    BV.lemma_div_bound c.left_width c.right_width (number v);
    assert (number high == (number v / pow2 c.right_width) % pow2 c.left_width);
    M.small_mod (number v / pow2 c.right_width) (pow2 c.left_width);
    assert (number low == (number v / pow2 0) % pow2 c.right_width);
    assert_norm (pow2 0 == 1);
    BV.lemma_div_one (number v);
    BV.lemma_split_numeral (number c.left) (number c.right) (number v) (pow2 c.right_width);
    lemma_equality scope number truth (c.left_width + c.right_width) word v;
    lemma_equality scope number truth c.left_width c.left high;
    lemma_equality scope number truth c.right_width c.right low;
    let first = R.mk_eq_expr c.left high in
    let second = R.mk_eq_expr c.right low in
    lemma_equality_shape scope c.left_width c.left high;
    lemma_equality_shape scope c.right_width c.right low;
    assert (truth first == (number c.left = number high));
    assert (truth second == (number c.right = number low));
    assert (D.scoped_args scope [first; second] /\
            FStar.List.Tot.for_all (fun e -> get_sort e = bool_sort) [first; second]);
    assert (b == App (R.and_decl [first; second]) [first; second])
      by (FStar.Tactics.V2.norm [delta_only [`%rewrite]];
          FStar.Tactics.V2.smt_sync' 0 0);
    lemma_conjunction scope number truth [first; second];
    assert_norm (BV.truth_all truth [first; second] == (truth first && truth second))
  | _ -> ()

let lemma_check scope number truth a b =
  if rewrite a = Some b then lemma_rewrite scope number truth a b
  else lemma_rewrite scope number truth b a
