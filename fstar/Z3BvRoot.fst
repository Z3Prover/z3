module Z3BvRoot

(* Instantiate the local numeric contracts in the shared interpretation;
   datatype trees and other theories stay outside the pure BV proof library. *)

open Z3AstTheory
module B = Z3BvSyntax
module BV = Z3BvInterpretation
module P = Z3BvSemantics
module V = Z3DatatypeValue
module S = Z3DatatypeSignature
module TR = Z3TypedRoot
module D = Z3ExprScope
module L = FStar.List.Tot
module U = FStar.UInt

let empty_environment (u:TR.uninterpreted) (sch:S.checked_schema)
  : V.environment (TR.carrier u) (S.signature sch) [] =
  fun _ -> FStar.Pervasives.false_elim ()

let rec lemma_primitive (sigma:V.signature) (w:pos)
  : Lemma (requires TR.base_owned sigma)
          (ensures not (V.contains_datatype sigma (B.bv_sort w))) (decreases sigma) =
  match sigma with [] -> () | _ :: rest -> lemma_primitive rest w

let rec lemma_word_sorts (sigma:V.signature) (w:pos) (ss:list sort)
  : Lemma (requires TR.base_owned sigma /\ BV.same_sort (B.bv_sort w) ss)
          (ensures not (V.contains_datatype_args sigma ss)) (decreases ss) =
  match ss with [] -> () | _ :: rest -> lemma_primitive sigma w; lemma_word_sorts sigma w rest

let project (#u:TR.uninterpreted) (sch:TR.supported_schema) (s:sort) (v:TR.tvalue u sch s)
  : int =
  match s with
  | SortApp (BvSymbol w) [] ->
    if w > 0 then (
      lemma_primitive (S.signature sch) w;
      TR.scalar #u #(S.signature sch) s v)
    else 0
  | _ -> 0

let number (u:TR.uninterpreted) (sch:TR.supported_schema) (i:TR.interp u sch) (e:expr)
  : GTot int =
  if D.scoped [] e then
    project #u sch (get_sort e) (V.evaluate (S.signature sch) i [] (empty_environment u sch) e)
  else 0

let truth (u:TR.uninterpreted) (sch:TR.supported_schema) (i:TR.interp u sch) (e:expr)
  : GTot bool =
  D.scoped [] e && get_sort e = bool_sort &&
  TR.truth sch (V.evaluate (S.signature sch) i [] (empty_environment u sch) e)

let lemma_range (u:TR.uninterpreted) (sch:TR.supported_schema) (i:TR.interp u sch)
  : Lemma (P.range_model (number u sch i)) =
  introduce forall (w:pos) (e:expr).
    D.scoped [] e /\ get_sort e == B.bv_sort w ==>
    0 <= number u sch i e /\ number u sch i e < pow2 w
  with lemma_primitive (S.signature sch) w

let lemma_reflection (u:TR.uninterpreted) (sch:TR.supported_schema) (i:TR.interp u sch)
                     (w:pos) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w /\
                    number u sch i a == number u sch i b)
          (ensures V.evaluate (S.signature sch) i [] (empty_environment u sch) a ==
                   V.evaluate (S.signature sch) i [] (empty_environment u sch) b) =
  lemma_primitive (S.signature sch) w;
  TR.lemma_make_scalar #u #(S.signature sch) (B.bv_sort w)
    (V.evaluate (S.signature sch) i [] (empty_environment u sch) a);
  TR.lemma_make_scalar #u #(S.signature sch) (B.bv_sort w)
    (V.evaluate (S.signature sch) i [] (empty_environment u sch) b)

let lemma_application (u:TR.uninterpreted) (sch:TR.supported_schema) (i:TR.interp u sch)
                      (f:func_decl) (args:list expr)
  : Lemma (requires TR.root_model u sch i /\ D.scoped [] (App f args) /\
                    not (TR.datatype_kind f) /\ TR.classify (S.signature sch) f == TR.Other /\
                    Some? (TR.bv_interpreted u sch f
                      (V.evaluate_args (S.signature sch) i [] (empty_environment u sch) args f.domain)))
          (ensures V.evaluate (S.signature sch) i [] (empty_environment u sch) (App f args) ==
                   Some?.v (TR.bv_interpreted u sch f
                     (V.evaluate_args (S.signature sch) i [] (empty_environment u sch) args f.domain))) =
  TR.lemma_not_constructor sch f;
  TR.lemma_eval_application i [] (empty_environment u sch) f args

let rec lemma_words (u:TR.uninterpreted) (sch:TR.supported_schema) (i:TR.interp u sch)
                   (w:pos) (args:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args [] args /\ sorts_match args ss /\ BV.same_sort (B.bv_sort w) ss)
          (ensures not (V.contains_datatype_args (S.signature sch) ss) /\
            BV.words (TR.bitvectors u) w ss
              (TR.base_arguments #u #(S.signature sch) ss
                (V.evaluate_args (S.signature sch) i [] (empty_environment u sch) args ss)) ==
            P.expression_words (number u sch i) w args)
          (decreases args) =
  lemma_word_sorts (S.signature sch) w ss;
  match args, ss with
  | [], [] -> ()
  | e :: rest, s :: tail ->
    V.lemma_sort_eq (get_sort e) s;
    lemma_words u sch i w rest tail;
    let values = V.evaluate_args (S.signature sch) i [] (empty_environment u sch) args ss in
    let newer = BV.tail #(TR.carrier u) #s #tail (TR.base_arguments #u #(S.signature sch) ss values) in
    let older = TR.base_arguments #u #(S.signature sch) tail
      (V.evaluate_args (S.signature sch) i [] (empty_environment u sch) rest tail) in
    BV.lemma_words_equal (TR.bitvectors u) w tail newer older;
    FStar.Math.Lemmas.small_mod (number u sch i e) (pow2 w);
    let head = V.evaluate (S.signature sch) i [] (empty_environment u sch) e in
    assert (values == head :: V.evaluate_args (S.signature sch) i [] (empty_environment u sch) rest tail);
    assert (s == B.bv_sort w);
    assert (TR.base_arguments #u #(S.signature sch) ss values 0 == TR.scalar #u #(S.signature sch) s head);
    assert (number u sch i e == project #u sch (get_sort e) head);
    assert (project #u sch s head == TR.scalar #u #(S.signature sch) s head);
    assert (number u sch i e == TR.scalar #u #(S.signature sch) s head);
    assert (BV.words (TR.bitvectors u) w ss (TR.base_arguments #u #(S.signature sch) ss values) ==
      number u sch i e :: BV.words (TR.bitvectors u) w tail newer);
    assert (BV.words (TR.bitvectors u) w ss (TR.base_arguments #u #(S.signature sch) ss values) ==
      number u sch i e :: P.expression_words (number u sch i) w rest)
  | _, _ -> ()

let lemma_numeral (u:TR.uninterpreted) (sch:TR.supported_schema) (i:TR.interp u sch)
                  (e:expr) (w:pos) (n:int)
  : Lemma (requires TR.root_model u sch i /\ D.scoped [] e /\ B.numeral e == Some (w, n))
          (ensures number u sch i e == n) =
  lemma_primitive (S.signature sch) w;
  match e with
  | App f [] -> lemma_application u sch i f []
  | _ -> ()

let rec lemma_uniform (w:pos) (args:list expr)
  : Lemma (requires sorts_match args (B.domain w args))
          (ensures BV.same_sort (B.bv_sort w) (B.domain w args) /\
                   L.length (B.domain w args) == L.length args /\
                   L.for_all (fun e -> get_sort e = B.bv_sort w) args) (decreases args) =
  match args with
  | [] -> ()
  | e :: rest -> V.lemma_sort_eq (get_sort e) (B.bv_sort w); lemma_uniform w rest

let lemma_add_signature (f:func_decl) (args:list expr) (w:pos)
  : Lemma (requires B.add_width f args == Some w)
          (ensures f.range == B.bv_sort w /\ f.domain == B.domain w args /\
                   f.int_params == [w] /\ f.interp == Some B.op_add /\ L.length args >= 2) =
  match B.operation f args with Some _ -> () | None -> ()

let lemma_operation_signature (f:func_decl) (args:list expr) (w:pos) (op:decl_kind)
  : Lemma (requires B.operation f args == Some (w, op))
          (ensures f.range == B.bv_sort w /\ f.domain == B.domain w args /\
                   f.int_params == [w] /\ f.interp == Some op) = ()

let lemma_operation (u:TR.uninterpreted) (sch:TR.supported_schema) (i:TR.interp u sch)
                    (f:func_decl) (args:list expr) (w:pos) (op:decl_kind)
  : Lemma (requires TR.root_model u sch i /\ D.scoped [] (App f args) /\
                    B.operation f args == Some (w, op))
          (ensures number u sch i (App f args) ==
                   B.calculate w op (P.expression_words (number u sch i) w args)) =
  lemma_operation_signature f args w op;
  lemma_uniform w args;
  lemma_primitive (S.signature sch) w;
  lemma_words u sch i w args f.domain;
  assert (w <= 4096);
  assert (((op = B.op_not || op = B.op_neg) && L.length args = 1) ||
          ((op = B.op_and || op = B.op_or || op = B.op_xor || op = B.op_add ||
            op = B.op_mul || op = B.op_sub || op = B.op_udiv || op = B.op_urem ||
            op = B.op_shl || op = B.op_lshr) && L.length args = 2));
  assert (TR.bv_interpreted u sch f
    (V.evaluate_args (S.signature sch) i [] (empty_environment u sch) args f.domain) ==
    Some (TR.make #u #(S.signature sch) (B.bv_sort w)
      (B.calculate w op (P.expression_words (number u sch i) w args))));
  lemma_application u sch i f args

let lemma_arith_signature (f:func_decl) (args:list expr) (w:pos) (op:decl_kind)
  : Lemma (requires B.arith f args == Some (w, op))
          (ensures f.range == B.bv_sort w /\ f.domain == B.domain w args /\
                   f.int_params == [w] /\ f.interp == Some op /\
                   (op == B.op_add \/ op == B.op_mul) /\ L.length args >= 2) =
  match B.operation f args with Some _ -> () | None -> ()

let lemma_arith (u:TR.uninterpreted) (sch:TR.supported_schema) (i:TR.interp u sch)
                (f:func_decl) (args:list expr) (w:pos) (op:decl_kind)
  : Lemma (requires TR.root_model u sch i /\ D.scoped [] (App f args) /\
                    B.arith f args == Some (w, op))
          (ensures number u sch i (App f args) ==
                   B.calculate_nary w op (P.expression_words (number u sch i) w args)) =
  lemma_arith_signature f args w op;
  lemma_uniform w args;
  lemma_primitive (S.signature sch) w;
  lemma_words u sch i w args f.domain;
  lemma_application u sch i f args;
  assert (w <= 4096);
  match args with
  | [] | [_] -> ()
  | [x; y] -> ()
  | _ :: _ :: _ :: _ ->
    assert (L.length f.domain >= 3);
    assert (TR.bv_interpreted u sch f
      (V.evaluate_args (S.signature sch) i [] (empty_environment u sch) args f.domain) ==
      Some (TR.make #u #(S.signature sch) (B.bv_sort w)
        (B.calculate_nary w op (P.expression_words (number u sch i) w args))))

let lemma_arith_model (u:TR.uninterpreted) (sch:TR.supported_schema) (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i) (ensures P.arith_model (number u sch i)) =
  let arithmetic (f:func_decl) (args:list expr) (w:pos) (op:decl_kind)
    : Lemma (D.scoped [] (App f args) /\ B.arith f args == Some (w, op) ==>
             number u sch i (App f args) ==
             B.calculate_nary w op (P.expression_words (number u sch i) w args)) =
    if D.scoped [] (App f args) && B.arith f args = Some (w, op) then lemma_arith u sch i f args w op in
  FStar.Classical.forall_intro_4 arithmetic

let lemma_add (u:TR.uninterpreted) (sch:TR.supported_schema) (i:TR.interp u sch)
              (f:func_decl) (args:list expr) (w:pos)
  : Lemma (requires TR.root_model u sch i /\ D.scoped [] (App f args) /\ B.add_width f args == Some w)
          (ensures number u sch i (App f args) == P.value_sum (number u sch i) args % pow2 w) =
  lemma_add_signature f args w;
  lemma_arith u sch i f args w B.op_add;
  lemma_uniform w args;
  lemma_range u sch i;
  P.lemma_expression_words (number u sch i) w args;
  P.lemma_calculate_nary_add w (P.expression_words (number u sch i) w args)

let lemma_add_model (u:TR.uninterpreted) (sch:TR.supported_schema) (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i) (ensures P.add_model (number u sch i)) =
  lemma_range u sch i;
  let numeral (e:expr) (w:pos) (n:int)
    : Lemma (D.scoped [] e /\ B.numeral e == Some (w, n) ==> number u sch i e == n) =
    if D.scoped [] e && B.numeral e = Some (w, n) then lemma_numeral u sch i e w n in
  let addition (f:func_decl) (args:list expr) (w:pos)
    : Lemma (D.scoped [] (App f args) /\ B.add_width f args == Some w ==>
             number u sch i (App f args) == P.value_sum (number u sch i) args % pow2 w) =
    if D.scoped [] (App f args) && B.add_width f args = Some w then lemma_add u sch i f args w in
  FStar.Classical.forall_intro_3 numeral;
  FStar.Classical.forall_intro_3 addition

let lemma_equivalent (u:TR.uninterpreted) (sch:TR.supported_schema) (i:TR.interp u sch) (a b:expr)
  : Lemma (requires TR.root_model u sch i /\ B.equivalent a b)
          (ensures V.evaluate (S.signature sch) i [] (empty_environment u sch) a ==
                   V.evaluate (S.signature sch) i [] (empty_environment u sch) b) =
  lemma_add_model u sch i;
  P.lemma_equivalent (number u sch i) a b;
  let w = Some?.v (B.common_width a b) in
  let n, xs = Some?.v (B.summands w a) in
  let m, ys = Some?.v (B.summands w b) in
  P.lemma_summands (number u sch i) w a n xs;
  P.lemma_summands (number u sch i) w b m ys;
  lemma_reflection u sch i w a b
