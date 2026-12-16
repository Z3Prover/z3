module Z3.Seq.FoldSummaryDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module H = Z3.Seq.HigherOrderDispatch
module Q = Z3.Seq.Semantics
module F = Z3.Seq.FoldSummaryLaws
module D = Z3.Ast.Scope
module W = Z3.Seq.Rewrites
module V = Z3.Datatype.Value

let lemma_models (v:valuation) (e:expr)
  : Lemma (requires model v)
      (ensures H.model v.sequence v.integer v.boolean v.unary v.binary /\
        v.sequence e == S.meaning (S.view e) v.sequence v.integer v.integer /\
        v.sequence e == H.sequence_meaning v.sequence v.integer v.unary v.binary e /\
        v.integer e == C.integer_meaning v.sequence v.integer e /\
        v.integer e == H.integer_meaning v.sequence v.integer v.unary v.binary e /\
        v.boolean e == C.boolean_meaning v.sequence v.boolean e /\
        v.sequence e == sequence_meaning v e /\
        v.integer e == integer_meaning v e /\
        v.boolean e == boolean_meaning v e) = ()

let lemma_integer_binding (v:valuation) (env:list int) (e:expr)
  : Lemma (requires model v)
          (ensures v.integer_bound env e == integer_binding v env e) = ()
let lemma_sequence_binding (v:valuation) (acc:list int) (x:int) (e:expr)
  : Lemma (requires model v)
          (ensures v.sequence_bound acc x e == sequence_binding v acc x e) = ()
let lemma_boolean_binding (v:valuation) (acc:bool) (x:int) (e:expr)
  : Lemma (requires model v)
          (ensures v.boolean_bound acc x e == boolean_binding v acc x e) = ()

let unary_lambda (t:expr) = Quantifier Lambda_k [S.int_sort] H.unary_sort t
let lemma_append_step (v:valuation) (t:expr) (acc:list int) (x:int)
  : Lemma (requires model v /\ get_sort t == S.int_sort)
      (ensures v.sequence_function (binary_lambda H.sequence_sort (append_body t)) acc x ==
        Q.concat acc [v.unary (unary_lambda t) x]) =
  lemma_sequence_binding v acc x (append_body t);
  lemma_sequence_binding v acc x (accumulator H.sequence_sort);
  lemma_sequence_binding v acc x (unit t);
  lemma_integer_binding v [x] t;
  lemma_models v (unit t);
  W.lemma_concat_empty_r [v.integer_bound [x] t]

let lemma_identity (v:valuation) (x:int)
  : Lemma (requires model v) (ensures v.unary (unary_lambda element) x == x) =
  lemma_integer_binding v [x] element

let lemma_add_step (v:valuation) (c:expr) (flipped:bool) (acc x:int)
  : Lemma (requires model v /\ get_sort c == S.int_sort /\ D.scoped [] c)
      (ensures v.binary (binary_lambda S.int_sort (add_body c flipped)) acc x == acc + v.integer c) =
  lemma_integer_binding v [x; acc] (add_body c flipped);
  lemma_integer_binding v [x; acc] (accumulator S.int_sort);
  lemma_integer_binding v [x; acc] c

let lemma_index_step (v:valuation) (flipped:bool) (k acc x:int)
  : Lemma (requires model v)
      (ensures v.ternary (ternary_lambda (indexed_body flipped)) k acc x == acc + k) =
  lemma_integer_binding v [x; acc; k] (indexed_body flipped);
  lemma_integer_binding v [x; acc; k] (accumulator S.int_sort);
  lemma_integer_binding v [x; acc; k] (Var 2 S.int_sort)

let lemma_and_step (v:valuation) (p:expr) (flipped:bool) (acc:bool) (x:int)
  : Lemma (requires model v /\ get_sort p == bool_sort /\ D.scoped [] p)
      (ensures v.boolean_function (binary_lambda bool_sort (and_body p flipped)) acc x ==
        (acc && v.boolean p)) =
  lemma_boolean_binding v acc x (and_body p flipped);
  lemma_boolean_binding v acc x (accumulator bool_sort);
  lemma_boolean_binding v acc x p

let lemma_shape (e out:expr)
  : Lemma (requires rewrite e == Some out)
      (ensures get_sort out == get_sort e /\
        (match inspect e with
         | AppendMap t init x ->
           e == folding H.sequence_sort (binary_lambda H.sequence_sort (append_body t)) init x /\
           get_sort init == H.sequence_sort /\ get_sort x == H.sequence_sort /\
           get_sort t == S.int_sort /\ D.scoped [S.int_sort] t
         | AddConstant c flipped init x ->
           e == folding S.int_sort (binary_lambda S.int_sort (add_body c flipped)) init x /\
           get_sort init == S.int_sort /\ get_sort x == H.sequence_sort /\
           get_sort c == S.int_sort /\ D.scoped [] c
         | AndConstant p flipped init x ->
           e == folding bool_sort (binary_lambda bool_sort (and_body p flipped)) init x /\
           get_sort init == bool_sort /\ get_sort x == H.sequence_sort /\
           get_sort p == bool_sort /\ D.scoped [] p
         | AddIndices flipped k init x ->
           e == indexed (ternary_lambda (indexed_body flipped)) k init x /\
           get_sort init == S.int_sort /\ get_sort k == S.int_sort /\ get_sort x == H.sequence_sort
         | NoStep -> False)) =
  match fold_view e with
  | Some (s, f, _, _) ->
    (match f with
     | Quantifier Lambda_k _ _ body ->
       if s = H.sequence_sort then
         (match S.view body with
          | S.Concat [_; u] -> (match S.view u with S.Unit _ -> () | _ -> ())
          | _ -> ())
       else if s = S.int_sort then
         (match C.integer_view body with
          | C.Sum [a; _] ->
            (match body with App _ _ -> if a = accumulator s then () else () | _ -> ())
          | _ -> ())
       else if s = bool_sort then
         (match body with
          | App _ [a; _] -> if a = accumulator s then () else ()
          | _ -> ())
     | _ -> ())
  | None -> (match e with App _ [_; _; _; _] -> () | _ -> ())

let lemma_concat (v:valuation) (a b:expr)
  : Lemma (requires model v /\ get_sort a == H.sequence_sort /\ get_sort b == H.sequence_sort)
      (ensures v.sequence (S.concat_expr H.sequence_sort [a; b]) ==
        Q.concat (v.sequence a) (v.sequence b)) =
  lemma_models v a;
  S.lemma_concat v.sequence v.integer v.integer H.sequence_sort [a; b];
  W.lemma_concat_empty_r (v.sequence b)

let lemma_map_value (v:valuation) (f x:expr)
  : Lemma (requires model v /\ get_sort f == H.unary_sort /\
                   get_sort x == H.sequence_sort)
      (ensures v.sequence (H.mapping f x) == Q.map (v.unary f) (v.sequence x)) =
  assert (H.view (H.mapping f x) == H.Map f x);
  lemma_models v (H.mapping f x)

let lemma_empty_value (v:valuation)
  : Lemma (requires model v)
      (ensures v.sequence (S.empty_expr H.sequence_sort) == []) =
  assert_norm (S.view (S.empty_expr H.sequence_sort) == S.Empty);
  lemma_models v (S.empty_expr H.sequence_sort)

let lemma_equal_value (v:valuation) (a b:expr)
  : Lemma (requires model v /\ get_sort a == H.sequence_sort /\
                   get_sort b == H.sequence_sort)
      (ensures v.boolean (C.equal a b) == (v.sequence a = v.sequence b)) =
  assert_norm (S.sequence_sort H.sequence_sort);
  assert (C.boolean_view (C.equal a b) == C.Equal a b);
  lemma_models v (C.equal a b)

let lemma_numeral (v:valuation) (n:int)
  : Lemma (requires model v) (ensures v.integer (C.numeral n) == n) =
  lemma_models v (C.numeral n)

let lemma_length (v:valuation) (x:expr)
  : Lemma (requires model v /\ get_sort x == H.sequence_sort)
          (ensures v.integer (C.length x) == Q.len (v.sequence x)) =
  lemma_models v (C.length x)

let lemma_sum (v:valuation) (a b:expr)
  : Lemma (requires model v /\ get_sort a == S.int_sort /\ get_sort b == S.int_sort)
          (ensures v.integer (C.sum [a; b]) == v.integer a + v.integer b) =
  assert (C.integer_view (C.sum [a; b]) == C.Sum [a; b]);
  lemma_models v (C.sum [a; b])

let lemma_product (v:valuation) (a b:expr)
  : Lemma (requires model v /\ get_sort a == S.int_sort /\ get_sort b == S.int_sort)
          (ensures v.integer (S.multiply_expr a b) == v.integer a * v.integer b) =
  assert (C.integer_view (S.multiply_expr a b) == C.Product a b);
  lemma_models v (S.multiply_expr a b)

let lemma_difference (v:valuation) (a b:expr)
  : Lemma (requires model v /\ get_sort a == S.int_sort /\ get_sort b == S.int_sort)
          (ensures v.integer (C.subtract a b) == v.integer a - v.integer b) =
  assert (C.integer_view (C.subtract a b) == C.Difference a b);
  lemma_models v (C.subtract a b)

let lemma_division (v:valuation) (a b:expr)
  : Lemma (requires model v /\ get_sort a == S.int_sort /\ get_sort b == S.int_sort /\
                   v.integer b > 0)
          (ensures v.integer (divide a b) == v.integer a / v.integer b) =
  lemma_models v (divide a b)

let lemma_indexed_result (v:valuation) (k init x:expr)
  : Lemma (requires model v /\ get_sort x == H.sequence_sort /\
                   get_sort k == S.int_sort /\ get_sort init == S.int_sort)
      (ensures v.integer (indexed_result k init x) ==
        v.integer init + Q.len (v.sequence x) * v.integer k +
        (Q.len (v.sequence x) * (Q.len (v.sequence x) - 1)) / 2) =
  let n = C.length x in
  let minus = C.subtract n (C.numeral 1) in
  let triangle = divide (S.multiply_expr n minus) (C.numeral 2) in
  let linear = S.multiply_expr n k in
  let sum = C.sum [linear; triangle] in
  let scaled = S.multiply_expr (C.numeral 1) sum in
  let zero = S.multiply_expr n (C.numeral 0) in
  lemma_length v x;
  lemma_numeral v 0;
  lemma_numeral v 1;
  lemma_numeral v 2;
  lemma_difference v n (C.numeral 1);
  lemma_product v n minus;
  lemma_division v (S.multiply_expr n minus) (C.numeral 2);
  lemma_product v n k;
  lemma_sum v linear triangle;
  lemma_product v (C.numeral 1) sum;
  lemma_product v n (C.numeral 0);
  lemma_sum v zero scaled;
  lemma_sum v init (C.sum [zero; scaled])

#push-options "--fuel 0 --ifuel 0"
let lemma_append_value (v:valuation) (t init x:expr)
  : Lemma (requires model v /\ get_sort t == S.int_sort /\ D.scoped [S.int_sort] t /\
                   get_sort init == H.sequence_sort /\ get_sort x == H.sequence_sort)
      (ensures v.sequence (folding H.sequence_sort
          (binary_lambda H.sequence_sort (append_body t)) init x) ==
        v.sequence (S.concat_expr H.sequence_sort
          [init; if t = element then x else H.mapping (unary_lambda t) x])) =
  let f = binary_lambda H.sequence_sort (append_body t) in
  lemma_models v (folding H.sequence_sort f init x);
  assert (v.sequence (folding H.sequence_sort f init x) ==
    Q.fold_left (v.sequence_function f) (v.sequence init) (v.sequence x));
  F.lemma_append_map
    (v.sequence_function (binary_lambda H.sequence_sort (append_body t)))
    (v.unary (unary_lambda t)) (v.sequence init) (v.sequence x)
    (fun acc el -> lemma_append_step v t acc el);
  if t = element then (
    F.lemma_map_identity (v.unary (unary_lambda t)) (v.sequence x)
      (fun el -> lemma_identity v el);
    lemma_concat v init x)
  else (
    let mapped = H.mapping (unary_lambda t) x in
    lemma_map_value v (unary_lambda t) x;
    lemma_concat v init mapped)

let lemma_add_value (v:valuation) (c:expr) (flipped:bool) (init x:expr)
  : Lemma (requires model v /\ get_sort c == S.int_sort /\ D.scoped [] c /\
                   get_sort init == S.int_sort /\ get_sort x == H.sequence_sort)
      (ensures v.integer (folding S.int_sort
          (binary_lambda S.int_sort (add_body c flipped)) init x) ==
        v.integer (C.sum [init; S.multiply_expr (C.length x) c])) =
  let f = binary_lambda S.int_sort (add_body c flipped) in
  lemma_models v (folding S.int_sort f init x);
  assert (v.integer (folding S.int_sort f init x) ==
    Q.fold_left (v.binary f) (v.integer init) (v.sequence x));
  F.lemma_add_constant (v.binary (binary_lambda S.int_sort (add_body c flipped)))
    (v.integer c) (v.integer init) (v.sequence x)
    (fun acc el -> lemma_add_step v c flipped acc el);
  lemma_length v x;
  lemma_product v (C.length x) c;
  lemma_sum v init (S.multiply_expr (C.length x) c)

let lemma_indexed_value (v:valuation) (flipped:bool) (k init x:expr)
  : Lemma (requires model v /\ get_sort k == S.int_sort /\
                   get_sort init == S.int_sort /\ get_sort x == H.sequence_sort)
      (ensures v.integer (indexed (ternary_lambda (indexed_body flipped)) k init x) ==
        v.integer (indexed_result k init x)) =
  let f = ternary_lambda (indexed_body flipped) in
  lemma_models v (indexed f k init x);
  assert (v.integer (indexed f k init x) ==
    Q.fold_lefti (v.ternary f) (v.integer k) (v.integer init) (v.sequence x));
  F.lemma_add_indices (v.ternary (ternary_lambda (indexed_body flipped)))
    (v.integer k) (v.integer init) (v.sequence x)
    (fun i acc el -> lemma_index_step v flipped i acc el);
  lemma_indexed_result v k init x

let lemma_boolean_value (v:valuation) (p:expr) (flipped:bool) (init x:expr)
  : Lemma (requires model v /\ get_sort p == bool_sort /\ D.scoped [] p /\
                   get_sort init == bool_sort /\ get_sort x == H.sequence_sort)
      (ensures v.boolean (folding bool_sort
          (binary_lambda bool_sort (and_body p flipped)) init x) ==
        v.boolean (if init = C.truth false then init else
          choose (C.equal x (S.empty_expr H.sequence_sort)) init (conjunction init p))) =
  let f = binary_lambda bool_sort (and_body p flipped) in
  lemma_models v (folding bool_sort f init x);
  assert (v.boolean (folding bool_sort f init x) ==
    Q.fold_left (v.boolean_function f) (v.boolean init) (v.sequence x));
  F.lemma_conjunction (v.boolean_function (binary_lambda bool_sort (and_body p flipped)))
    (v.boolean p) (v.boolean init) (v.sequence x)
    (fun acc el -> lemma_and_step v p flipped acc el);
  lemma_models v init;
  if init = C.truth false then ()
  else (
    let empty = S.empty_expr H.sequence_sort in
    let test = C.equal x empty in
    let joined = conjunction init p in
    lemma_empty_value v;
    lemma_equal_value v x empty;
    lemma_models v joined;
    assert (v.boolean joined == (v.boolean init && v.boolean p));
    lemma_models v (choose test init joined))

let lemma_rewrite (v:valuation) (e out:expr) =
  lemma_shape e out;
  match inspect e with
  | AppendMap t init x -> lemma_append_value v t init x
  | AddConstant c flipped init x -> lemma_add_value v c flipped init x
  | AddIndices flipped k init x -> lemma_indexed_value v flipped k init x
  | AndConstant p flipped init x -> lemma_boolean_value v p flipped init x
  | NoStep -> ()
#pop-options

let lemma_check_values (v:valuation) (x y:expr) =
  if rewrite x = Some y then lemma_rewrite v x y else lemma_rewrite v y x

let lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (list int)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (v:valuation) (x y:expr) =
  lemma_check_values v x y
