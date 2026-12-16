module Z3.Seq.FoldDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module H = Z3.Seq.HigherOrderDispatch
module N = Z3.Seq.HigherOrderAlgebra
module B = Z3.Seq.BoundaryDispatch
module I = Z3.Seq.ConditionalDispatch
module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module Classical = FStar.Classical

#push-options "--z3rlimit 10"
let rec lemma_append (f:list int -> int -> list int) (g:int -> int)
    (seed xs:list int)
  : Lemma (requires forall acc x. f acc x == Q.concat acc [g x])
    (ensures Q.fold_left f seed xs == Q.concat seed (Q.map g xs)) (decreases xs) =
  match xs with
  | [] -> W.lemma_concat_empty_r seed
  | x::rest ->
    lemma_append f g (f seed x) rest;
    W.lemma_concat_assoc seed [g x] (Q.map g rest)
let rec lemma_identity (f:int -> int) (xs:list int)
  : Lemma (requires forall x. f x == x)
    (ensures Q.map f xs == xs) (decreases xs) =
  match xs with [] -> () | _::rest -> lemma_identity f rest
let rec lemma_add (f:int -> int -> int) (k seed:int) (xs:list int)
  : Lemma (requires forall acc x. f acc x == acc+k)
    (ensures Q.fold_left f seed xs == seed + Q.len xs*k) (decreases xs) =
  match xs with [] -> () | x::rest -> lemma_add f k (f seed x) rest
let rec lemma_meet (f:bool -> int -> bool) (p seed:bool) (xs:list int)
  : Lemma (requires forall acc x. f acc x == (acc && p))
    (ensures Q.fold_left f seed xs == (if xs=[] then seed else seed && p)) (decreases xs) =
  match xs with [] -> () | x::rest -> lemma_meet f p (f seed x) rest
#pop-options

let lemma_bound_sequence (v:valuation) (e:expr) (acc:list int) (x:int)
  : Lemma (requires model v)
    (ensures v.bound_sequence e acc x == sequence_binding v e acc x) = ()
let lemma_bound_boolean (v:valuation) (e:expr) (acc:bool) (x:int)
  : Lemma (requires model v)
    (ensures v.bound_boolean e acc x == boolean_binding v e acc x) = ()
let lemma_bound_integer (v:valuation) (env:list int) (e:expr)
  : Lemma (requires model v)
    (ensures v.core.bound env e == N.binding_meaning v.core env e) = ()
let lemma_bound_unit (v:valuation) (g:expr) (acc:list int) (x:int)
  : Lemma (requires model v /\ get_sort g == S.int_sort /\ D.scoped [S.int_sort] g)
    (ensures v.bound_sequence (H.unit g) acc x == [v.core.unary (N.lambda1 g) x]) =
  lemma_bound_sequence v (H.unit g) acc x;
  lemma_bound_integer v [x] g;
  assert (v.core.sequence (H.unit g) ==
    S.meaning (S.view (H.unit g)) v.core.sequence v.core.integer v.core.integer);
  if D.scoped [] (H.unit g) then assert (D.scoped [] g) else ()
let lemma_append_shape (g:expr)
  : Lemma (requires get_sort g == S.int_sort)
    (ensures not (D.scoped [] (append_body g)) /\
      S.view (append_body g) == S.Concat [Var 1 H.sequence_sort;H.unit g] /\
      not (D.scoped [] (Var 1 H.sequence_sort))) = ()
let lemma_append_binding (v:valuation) (g:expr) (acc:list int) (x:int)
  : Lemma (requires model v /\ get_sort g == S.int_sort)
    (ensures v.bound_sequence (append_body g) acc x ==
      Q.concat acc (v.bound_sequence (H.unit g) acc x)) =
  lemma_append_shape g;
  lemma_bound_sequence v (append_body g) acc x;
  lemma_bound_sequence v (Var 1 H.sequence_sort) acc x
let lemma_sequence_lambda (v:valuation) (b:expr) (acc:list int) (x:int)
  : Lemma (requires model v)
    (ensures v.sequence_function (lambda H.sequence_sort b) acc x ==
      v.bound_sequence b acc x) = ()
#push-options "--fuel 0 --ifuel 0"
let lemma_append_function (v:valuation) (g:expr) (acc:list int) (x:int)
  : Lemma (requires model v /\ get_sort g == S.int_sort /\ D.scoped [S.int_sort] g)
    (ensures v.sequence_function (lambda H.sequence_sort (append_body g)) acc x ==
      Q.concat acc [v.core.unary (N.lambda1 g) x]) =
  lemma_sequence_lambda v (append_body g) acc x;
  lemma_append_binding v g acc x;
  lemma_bound_unit v g acc x
#pop-options
let lemma_identity_function (v:valuation) (x:int)
  : Lemma (requires model v) (ensures v.core.unary (N.lambda1 N.element) x == x) =
  lemma_bound_integer v [x] N.element
let lemma_open_sum (a b:expr)
  : Lemma (requires not (D.scoped [] a) \/ not (D.scoped [] b))
    (ensures not (D.scoped [] (C.sum [a;b]))) =
  assert (D.scoped_args [] [a;b] == (D.scoped [] a && D.scoped [] b))
let lemma_add_shape (b k:expr)
  : Lemma (requires get_sort k == S.int_sort /\ D.scoped [] k /\
      (b == add_body k \/ b == C.sum [k; N.first]))
    (ensures not (D.scoped [] b) /\ H.application_view b == H.ApplicationOther /\
      (C.integer_view b == C.Sum [N.first;k] \/ C.integer_view b == C.Sum [k;N.first])) =
  if b = add_body k then lemma_open_sum N.first k else lemma_open_sum k N.first
let lemma_core_add (v:N.valuation) (b k:expr) (acc x:int)
  : Lemma (requires N.model v /\ get_sort k == S.int_sort /\ D.scoped [] k /\
      (b == add_body k \/ b == C.sum [k; N.first]))
    (ensures v.binary (N.lambda2 b) acc x == acc + v.integer k) =
  lemma_add_shape b k;
  assert (v.bound [x;acc] b == N.binding_meaning v [x;acc] b);
  assert (v.bound [x;acc] N.first == acc);
  assert (v.bound [x;acc] k == v.integer k)
let lemma_add_function (v:valuation) (b k:expr) (acc x:int)
  : Lemma (requires model v /\ get_sort k == S.int_sort /\ D.scoped [] k /\
      (b == add_body k \/ b == C.sum [k; N.first]))
    (ensures v.core.binary (N.lambda2 b) acc x == acc + v.core.integer k) =
  lemma_core_add v.core b k acc x
let lemma_meet_function (v:valuation) (p:expr) (acc:bool) (x:int)
  : Lemma (requires model v /\ get_sort p == bool_sort /\ D.scoped [] p)
    (ensures v.boolean_function (lambda bool_sort (and_body p)) acc x ==
      (acc && v.core.boolean p)) =
  lemma_bound_boolean v (and_body p) acc x;
  lemma_bound_boolean v (Var 1 bool_sort) acc x;
  lemma_bound_boolean v p acc x

let lemma_models (v:valuation) (e:expr)
  : Lemma (requires model v)
    (ensures v.core.sequence e == sequence_meaning v e /\
      v.core.boolean e == boolean_meaning v e /\
      v.core.sequence e == H.sequence_meaning v.core.sequence v.core.integer v.core.unary v.core.binary e /\
      v.core.integer e == H.integer_meaning v.core.sequence v.core.integer v.core.unary v.core.binary e /\
      v.core.sequence e == S.meaning (S.view e) v.core.sequence v.core.integer v.core.integer /\
      v.core.integer e == C.integer_meaning v.core.sequence v.core.integer e /\
      v.core.boolean e == C.boolean_meaning v.core.sequence v.core.boolean e) = ()
let lemma_concat (v:valuation) (a b:expr)
  : Lemma (requires model v /\ get_sort a == H.sequence_sort /\ get_sort b == H.sequence_sort)
    (ensures v.core.sequence (S.concat_expr H.sequence_sort [a;b]) ==
      Q.concat (v.core.sequence a) (v.core.sequence b)) =
  S.lemma_concat v.core.sequence v.core.integer v.core.integer H.sequence_sort [a;b];
  W.lemma_concat_empty_r (v.core.sequence b)

let lemma_shape (e out:expr)
  : Lemma (requires rewrite e == Some out)
    (ensures (match inspect e with
      | Append g seed xs ->
        get_sort e == H.sequence_sort /\ get_sort out == H.sequence_sort /\
        out == S.concat_expr H.sequence_sort
          [seed; if g = N.element then xs else H.mapping (N.lambda1 g) xs] /\
        get_sort g == S.int_sort /\ get_sort seed == H.sequence_sort /\
        get_sort xs == H.sequence_sort /\ D.scoped [S.int_sort] g /\
        view e == Some (H.sequence_sort, lambda H.sequence_sort (append_body g), seed, xs)
      | Add k seed xs ->
        get_sort e == S.int_sort /\ get_sort out == S.int_sort /\ D.scoped [] k /\
        out == C.sum [seed;S.multiply_expr (C.length xs) k] /\
        get_sort k == S.int_sort /\ get_sort xs == H.sequence_sort /\
        (H.view e == H.Fold (N.lambda2 (add_body k)) seed xs \/
         H.view e == H.Fold (N.lambda2 (C.sum [k; N.first])) seed xs)
      | Meet p seed xs ->
        get_sort e == bool_sort /\ get_sort out == bool_sort /\
        get_sort seed == bool_sort /\
        out == (if seed = C.truth false then seed else
          I.choose (C.equal xs (S.empty_expr H.sequence_sort)) seed (B.junction true [seed;p])) /\
        get_sort p == bool_sort /\ D.scoped [] p /\ get_sort xs == H.sequence_sort /\
        view e == Some (bool_sort, lambda bool_sort (and_body p), seed, xs)
      | NoStep -> False)) =
  match view e with
  | Some (s,f,_,_) ->
    (match body s f with
     | Some b ->
       if s = H.sequence_sort then
         (match S.view b with
          | S.Concat [_;u] -> (match S.view u with S.Unit _ -> () | _ -> ())
          | _ -> ())
       else (match B.boolean_view b with B.Junction true [_;_] -> () | _ -> ())
     | _ -> ())
  | _ ->
    (match H.view e with
     | H.Fold f _ _ ->
       (match body S.int_sort f with
        | Some b -> (match C.integer_view b with C.Sum [_;_] -> () | _ -> ())
        | _ -> ())
     | _ -> ())

let lemma_sequence_fold (v:valuation) (e f seed xs:expr)
  : Lemma (requires model v /\ view e == Some (H.sequence_sort,f,seed,xs))
    (ensures v.core.sequence e ==
      Q.fold_left (v.sequence_function f) (v.core.sequence seed) (v.core.sequence xs)) =
  assert (v.core.sequence e == sequence_meaning v e)
let lemma_core (v:valuation)
  : Lemma (requires model v) (ensures N.model v.core) = ()
let lemma_map_value (v:N.valuation) (g xs:expr)
  : Lemma (requires N.model v /\ get_sort g == S.int_sort /\ get_sort xs == H.sequence_sort)
    (ensures get_sort (H.mapping (N.lambda1 g) xs) == H.sequence_sort /\
      v.sequence (H.mapping (N.lambda1 g) xs) ==
        Q.map (v.unary (N.lambda1 g)) (v.sequence xs)) =
  let e = H.mapping (N.lambda1 g) xs in
  assert (H.view e == H.Map (N.lambda1 g) xs);
  assert (v.sequence e == H.sequence_meaning v.sequence v.integer v.unary v.binary e)

#push-options "--fuel 0 --ifuel 0"
let lemma_append_values (v:valuation) (e out g seed xs:expr)
  : Lemma (requires model v /\ inspect e == Append g seed xs /\ rewrite e == Some out)
    (ensures v.core.sequence e == v.core.sequence out) =
  lemma_core v;
  lemma_shape e out;
  lemma_sequence_fold v e (lambda H.sequence_sort (append_body g)) seed xs;
  Classical.forall_intro (fun acc -> Classical.forall_intro (lemma_append_function v g acc));
  lemma_append (v.sequence_function (lambda H.sequence_sort (append_body g)))
    (v.core.unary (N.lambda1 g)) (v.core.sequence seed) (v.core.sequence xs);
  if g = N.element then (
    Classical.forall_intro (lemma_identity_function v);
    lemma_identity (v.core.unary (N.lambda1 N.element)) (v.core.sequence xs);
    lemma_concat v seed xs)
  else (
    lemma_map_value v.core g xs;
    lemma_concat v seed (H.mapping (N.lambda1 g) xs))
#pop-options
let lemma_integer_fold (v:N.valuation) (e f seed xs:expr)
  : Lemma (requires N.model v /\ H.view e == H.Fold f seed xs)
    (ensures v.integer e == Q.fold_left (v.binary f) (v.integer seed) (v.sequence xs)) =
  assert (v.integer e == H.integer_meaning v.sequence v.integer v.unary v.binary e)
let lemma_add_result_shape (seed xs k:expr)
  : Lemma (requires get_sort seed == S.int_sort /\
      get_sort xs == H.sequence_sort /\ get_sort k == S.int_sort)
    (ensures
      S.number (C.length xs) == None /\ C.integer_view (C.length xs) == C.Length xs /\
      S.number (S.multiply_expr (C.length xs) k) == None /\
      C.integer_view (S.multiply_expr (C.length xs) k) == C.Product (C.length xs) k /\
      S.number (C.sum [seed;S.multiply_expr (C.length xs) k]) == None /\
      C.integer_view (C.sum [seed;S.multiply_expr (C.length xs) k]) ==
        C.Sum [seed;S.multiply_expr (C.length xs) k]) = ()
let lemma_add_result (v:N.valuation) (seed xs k:expr)
  : Lemma (requires N.model v /\ get_sort seed == S.int_sort /\
      get_sort xs == H.sequence_sort /\ get_sort k == S.int_sort)
    (ensures v.integer (C.sum [seed;S.multiply_expr (C.length xs) k]) ==
      v.integer seed + Q.len (v.sequence xs) * v.integer k) =
  let length = C.length xs in
  let product = S.multiply_expr length k in
  let out = C.sum [seed;product] in
  lemma_add_result_shape seed xs k;
  assert (v.integer length == C.integer_meaning v.sequence v.integer length);
  assert (v.integer product == C.integer_meaning v.sequence v.integer product);
  assert (v.integer out == C.integer_meaning v.sequence v.integer out)
let lemma_add_fold_shape (e k seed xs:expr)
  : Lemma (requires inspect e == Add k seed xs)
    (ensures (match H.view e with
      | H.Fold f init source ->
        init == seed /\ source == xs /\ get_sort seed == S.int_sort /\
        (match body S.int_sort f with
         | Some b -> f == N.lambda2 b /\
           (b == add_body k \/ b == C.sum [k;N.first])
         | _ -> False)
      | _ -> False)) =
  match view e with
  | Some _ -> ()
  | _ -> (match H.view e with
    | H.Fold f _ _ ->
      (match body S.int_sort f with
       | Some b -> (match C.integer_view b with C.Sum [_;_] -> () | _ -> ())
       | _ -> ())
    | _ -> ())
#push-options "--fuel 0 --ifuel 0"
let lemma_add_values (v:valuation) (e out k seed xs:expr)
  : Lemma (requires model v /\ inspect e == Add k seed xs /\ rewrite e == Some out)
    (ensures v.core.integer e == v.core.integer out) =
  lemma_core v;
  lemma_shape e out;
  lemma_add_fold_shape e k seed xs;
  lemma_add_result v.core seed xs k;
  match H.view e with
  | H.Fold f _ _ ->
    lemma_integer_fold v.core e f seed xs;
    (match body S.int_sort f with
     | Some b ->
       Classical.forall_intro (fun acc -> Classical.forall_intro (lemma_add_function v b k acc));
       lemma_add (v.core.binary (N.lambda2 b)) (v.core.integer k)
         (v.core.integer seed) (v.core.sequence xs)
     | _ -> ())
  | _ -> ()
#pop-options
let lemma_boolean_fold (v:valuation) (e f seed xs:expr)
  : Lemma (requires model v /\ view e == Some (bool_sort,f,seed,xs))
    (ensures v.core.boolean e ==
      Q.fold_left (v.boolean_function f) (v.core.boolean seed) (v.core.sequence xs)) =
  assert (v.core.boolean e == boolean_meaning v e)
let lemma_boolean_and (v:valuation) (x y:expr)
  : Lemma (requires model v /\ get_sort x == bool_sort /\ get_sort y == bool_sort)
    (ensures v.core.boolean (B.junction true [x;y]) ==
      (v.core.boolean x && v.core.boolean y)) =
  let e = B.junction true [x;y] in
  assert (B.boolean_view e == B.Junction true [x;y]);
  assert (v.core.boolean e == boolean_meaning v e)
let lemma_empty_condition (v:N.valuation) (xs:expr)
  : Lemma (requires N.model v /\ get_sort xs == H.sequence_sort)
    (ensures v.boolean (C.equal xs (S.empty_expr H.sequence_sort)) == (v.sequence xs = [])) =
  let empty = S.empty_expr H.sequence_sort in
  let condition = C.equal xs empty in
  assert (C.boolean_view condition == C.Equal xs empty);
  assert (v.sequence empty == S.meaning (S.view empty) v.sequence v.integer v.integer);
  assert (v.boolean condition == C.boolean_meaning v.sequence v.boolean condition)
let lemma_boolean_choice_shape (c x y:expr)
  : Lemma (requires get_sort c == bool_sort /\ get_sort x == bool_sort /\ get_sort y == bool_sort)
    (ensures view (I.choose c x y) == None /\
      I.conditional (I.choose c x y) == Some (c,x,y)) = ()
let lemma_boolean_choice (v:valuation) (c x y:expr)
  : Lemma (requires model v /\ get_sort c == bool_sort /\
      get_sort x == bool_sort /\ get_sort y == bool_sort)
    (ensures v.core.boolean (I.choose c x y) ==
      (if v.core.boolean c then v.core.boolean x else v.core.boolean y)) =
  lemma_boolean_choice_shape c x y;
  assert (v.core.boolean (I.choose c x y) == boolean_meaning v (I.choose c x y))
let lemma_false (v:N.valuation)
  : Lemma (requires N.model v) (ensures v.boolean (C.truth false) == false) =
  assert_norm (C.boolean_view (C.truth false) == C.Constant false);
  assert (v.boolean (C.truth false) == C.boolean_meaning v.sequence v.boolean (C.truth false))
let lemma_meet_result_shape (p seed xs:expr)
  : Lemma (requires get_sort p == bool_sort /\ get_sort seed == bool_sort /\
      get_sort xs == H.sequence_sort)
    (ensures get_sort (C.equal xs (S.empty_expr H.sequence_sort)) == bool_sort /\
      get_sort (B.junction true [seed;p]) == bool_sort) = ()
#push-options "--fuel 0 --ifuel 0"
let lemma_meet_values (v:valuation) (e out p seed xs:expr)
  : Lemma (requires model v /\ inspect e == Meet p seed xs /\ rewrite e == Some out)
    (ensures v.core.boolean e == v.core.boolean out) =
  lemma_core v;
  lemma_shape e out;
  lemma_boolean_fold v e (lambda bool_sort (and_body p)) seed xs;
  Classical.forall_intro (fun acc -> Classical.forall_intro (lemma_meet_function v p acc));
  lemma_meet (v.boolean_function (lambda bool_sort (and_body p)))
    (v.core.boolean p) (v.core.boolean seed) (v.core.sequence xs);
  if seed = C.truth false then lemma_false v.core
  else (
    lemma_meet_result_shape p seed xs;
    let empty = S.empty_expr H.sequence_sort in
    let condition = C.equal xs empty in
    let first = B.junction true [seed;p] in
    lemma_empty_condition v.core xs;
    lemma_boolean_and v seed p;
    lemma_boolean_choice v condition seed first)
#pop-options

let lemma_rewrite (v:valuation) (e out:expr) =
  lemma_shape e out;
  match inspect e with
  | Append g seed xs -> lemma_append_values v e out g seed xs
  | Add k seed xs -> lemma_add_values v e out k seed xs
  | Meet p seed xs -> lemma_meet_values v e out p seed xs
  | NoStep -> ()
let lemma_check_values (v:valuation) (x y:expr) =
  if rewrite x = Some y then lemma_rewrite v x y else lemma_rewrite v y x
let lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (list int)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (v:valuation) (x y:expr) =
  lemma_check_values v x y

#push-options "--fuel 3 --ifuel 1 --z3rlimit 10"
private let lemma_half_shift (a n:int)
  : Lemma ((a+2*n)/2==a/2+n) = ()
private let lemma_triangle_next (n:nat)
  : Lemma (((n+1)*n)/2==(n*(n-1))/2+n) =
  assert ((n+1)*n=n*(n-1)+2*n);
  lemma_half_shift (n*(n-1)) n
private let rec lemma_index_fold (f:int -> int -> int -> int) (idx acc:int) (xs:list int)
  : Lemma (requires forall i a x. f i a x==a+i)
    (ensures Q.fold_lefti f idx acc xs==
      acc+Q.len xs*idx+(Q.len xs*(Q.len xs-1))/2)
    (decreases xs) =
  match xs with
  | [] -> ()
  | x::rest ->
    lemma_index_fold f (idx+1) (acc+idx) rest;
    lemma_triangle_next (Q.len rest)

private let lemma_index_binding_shape ()
  : Lemma (C.integer_view indexed_body==C.Sum [N.first;index_variable] /\
      not (D.scoped [] indexed_body) /\ not (D.scoped [] N.first) /\
      not (D.scoped [] index_variable)) = ()
private let lemma_index_function (v:indexed_valuation) (idx acc el:int)
  : Lemma (requires indexed_model v)
    (ensures v.indexed_core.ternary (lambda3 indexed_body) idx acc el==acc+idx) =
  lemma_index_binding_shape ();
  assert (v.indexed_bound [el;acc;idx] N.first=acc);
  assert (v.indexed_bound [el;acc;idx] index_variable=idx);
  assert (v.indexed_bound [el;acc;idx] indexed_body=
    indexed_binding v [el;acc;idx] indexed_body)
private let lemma_index_functions (v:indexed_valuation)
  : Lemma (requires indexed_model v)
    (ensures forall (idx acc el:int).
      v.indexed_core.ternary (lambda3 indexed_body) idx acc el==acc+idx) =
  Classical.forall_intro (fun (idx:int) ->
    Classical.forall_intro (fun (acc:int) ->
      Classical.forall_intro (fun (el:int) -> lemma_index_function v idx acc el)))

private let lemma_index_arithmetic_shape (a b:expr)
  : Lemma (requires get_sort a=S.int_sort /\ get_sort b=S.int_sort)
    (ensures S.number (C.sum [a;b])==None /\
      C.integer_view (C.sum [a;b])==C.Sum [a;b] /\
      S.number (S.multiply_expr a b)==None /\
      C.integer_view (S.multiply_expr a b)==C.Product a b /\
      S.number (C.subtract a b)==None /\
      C.integer_view (C.subtract a b)==C.Difference a b) = ()
private let lemma_index_arithmetic (v:N.valuation) (a b:expr)
  : Lemma (requires N.model v /\ get_sort a=S.int_sort /\ get_sort b=S.int_sort)
    (ensures v.integer (C.sum [a;b])==v.integer a+v.integer b /\
      v.integer (S.multiply_expr a b)==v.integer a*v.integer b /\
      v.integer (C.subtract a b)==v.integer a-v.integer b) =
  lemma_index_arithmetic_shape a b;
  assert (v.integer (C.sum [a;b])=C.integer_meaning v.sequence v.integer (C.sum [a;b]));
  assert (v.integer (S.multiply_expr a b)=C.integer_meaning v.sequence v.integer (S.multiply_expr a b));
  assert (v.integer (C.subtract a b)=C.integer_meaning v.sequence v.integer (C.subtract a b))
private let lemma_index_sum (v:N.valuation) (a b:expr)
  : Lemma (requires N.model v /\ get_sort a=S.int_sort /\ get_sort b=S.int_sort)
    (ensures v.integer (C.sum [a;b])==v.integer a+v.integer b) =
  lemma_index_arithmetic v a b
private let lemma_index_product (v:N.valuation) (a b:expr)
  : Lemma (requires N.model v /\ get_sort a=S.int_sort /\ get_sort b=S.int_sort)
    (ensures v.integer (S.multiply_expr a b)==v.integer a*v.integer b) =
  lemma_index_arithmetic v a b
private let lemma_index_difference (v:N.valuation) (a b:expr)
  : Lemma (requires N.model v /\ get_sort a=S.int_sort /\ get_sort b=S.int_sort)
    (ensures v.integer (C.subtract a b)==v.integer a-v.integer b) =
  lemma_index_arithmetic v a b
private let lemma_index_numeral_shape (n:int)
  : Lemma (S.number (C.numeral n)==Some n) = ()
private let lemma_index_numeral (v:N.valuation) (n:int)
  : Lemma (requires N.model v) (ensures v.integer (C.numeral n)==n) =
  lemma_index_numeral_shape n;
  assert (v.integer (C.numeral n)=C.integer_meaning v.sequence v.integer (C.numeral n))
private let lemma_index_length_shape (xs:expr)
  : Lemma (requires get_sort xs=H.sequence_sort)
    (ensures S.number (C.length xs)==None /\ C.integer_view (C.length xs)==C.Length xs) = ()
private let lemma_index_length (v:N.valuation) (xs:expr)
  : Lemma (requires N.model v /\ get_sort xs=H.sequence_sort)
    (ensures v.integer (C.length xs)==Q.len (v.sequence xs)) =
  lemma_index_length_shape xs;
  assert (v.integer (C.length xs)=C.integer_meaning v.sequence v.integer (C.length xs))
private let lemma_index_division (v:indexed_valuation) (a b:expr)
  : Lemma (requires indexed_model v /\ get_sort a=S.int_sort /\ get_sort b=S.int_sort /\
      v.indexed_core.integer b>0)
    (ensures v.indexed_core.integer (divide a b)==v.indexed_core.integer a/v.indexed_core.integer b) =
  assert (v.indexed_core.integer (divide a b)=division_meaning v.indexed_core.integer (divide a b))
private let lemma_index_triangle (v:indexed_valuation) (n:expr)
  : Lemma (requires indexed_model v /\ get_sort n=S.int_sort)
    (ensures v.indexed_core.integer (triangular n)==
      (v.indexed_core.integer n*(v.indexed_core.integer n-1))/2) =
  lemma_index_numeral v.indexed_core 1;
  lemma_index_numeral v.indexed_core 2;
  lemma_index_difference v.indexed_core n (C.numeral 1);
  lemma_index_product v.indexed_core n (C.subtract n (C.numeral 1));
  lemma_index_division v (S.multiply_expr n (C.subtract n (C.numeral 1))) (C.numeral 2)
private let lemma_index_subtotal (v:indexed_valuation) (start n:expr)
  : Lemma (requires indexed_model v /\ get_sort start=S.int_sort /\ get_sort n=S.int_sort)
    (ensures v.indexed_core.integer (C.sum [S.multiply_expr n start;triangular n])==
      v.indexed_core.integer n*v.indexed_core.integer start+
      (v.indexed_core.integer n*(v.indexed_core.integer n-1))/2) =
  let c=v.indexed_core in
  lemma_index_triangle v n;
  lemma_index_product c n start;
  lemma_index_sum c (S.multiply_expr n start) (triangular n)
private let lemma_index_scale_shape (n subtotal:expr)
  : Lemma (get_sort (C.numeral 0)==S.int_sort /\ get_sort (C.numeral 1)==S.int_sort /\
      get_sort (S.multiply_expr n (C.numeral 0))==S.int_sort /\
      get_sort (S.multiply_expr (C.numeral 1) subtotal)==S.int_sort /\
      get_sort (C.sum [S.multiply_expr n (C.numeral 0);
        S.multiply_expr (C.numeral 1) subtotal])==S.int_sort) = ()
#push-options "--fuel 0 --ifuel 0"
private let lemma_index_scale (v:N.valuation) (seed n subtotal:expr)
  : Lemma (requires N.model v /\ get_sort seed=S.int_sort /\
      get_sort n=S.int_sort /\ get_sort subtotal=S.int_sort)
    (ensures v.integer (C.sum [seed;C.sum [S.multiply_expr n (C.numeral 0);
      S.multiply_expr (C.numeral 1) subtotal]])==v.integer seed+v.integer subtotal) =
  let product=S.multiply_expr (C.numeral 1) subtotal in
  let rest=C.sum [S.multiply_expr n (C.numeral 0);product] in
  lemma_index_scale_shape n subtotal;
  lemma_index_numeral v 0;
  lemma_index_numeral v 1;
  lemma_index_product v (C.numeral 1) subtotal;
  lemma_index_product v n (C.numeral 0);
  lemma_index_sum v (S.multiply_expr n (C.numeral 0)) product;
  lemma_index_sum v seed rest
#pop-options
private let lemma_index_result_shape (start seed xs:expr)
  : Lemma (get_sort (C.length xs)==S.int_sort /\
      get_sort (C.sum [S.multiply_expr (C.length xs) start;triangular (C.length xs)])==S.int_sort /\
      indexed_result start seed xs==
        C.sum [seed;C.sum [S.multiply_expr (C.length xs) (C.numeral 0);
          S.multiply_expr (C.numeral 1)
            (C.sum [S.multiply_expr (C.length xs) start;triangular (C.length xs)])]]) = ()
private let lemma_index_core (v:indexed_valuation)
  : Lemma (requires indexed_model v) (ensures N.model v.indexed_core) = ()
private let lemma_index_formula (integer:expr -> GTot int) (sequence:expr -> GTot (list int))
    (start seed xs:expr)
  : Lemma (requires
      integer (C.length xs)==Q.len (sequence xs) /\
      integer (C.sum [S.multiply_expr (C.length xs) start;triangular (C.length xs)])==
        integer (C.length xs)*integer start+
        (integer (C.length xs)*(integer (C.length xs)-1))/2 /\
      integer (indexed_result start seed xs)==integer seed+
        integer (C.sum [S.multiply_expr (C.length xs) start;triangular (C.length xs)]))
    (ensures integer (indexed_result start seed xs)==
      integer seed+Q.len (sequence xs)*integer start+
      (Q.len (sequence xs)*(Q.len (sequence xs)-1))/2) = ()
#push-options "--fuel 0 --ifuel 0"
private let lemma_index_result (v:indexed_valuation) (start seed xs:expr)
  : Lemma (requires indexed_model v /\ get_sort start=S.int_sort /\
      get_sort seed=S.int_sort /\ get_sort xs=H.sequence_sort)
    (ensures v.indexed_core.integer (indexed_result start seed xs)==
      v.indexed_core.integer seed+Q.len (v.indexed_core.sequence xs)*v.indexed_core.integer start+
      (Q.len (v.indexed_core.sequence xs)*(Q.len (v.indexed_core.sequence xs)-1))/2) =
  let n=C.length xs in
  let subtotal=C.sum [S.multiply_expr n start;triangular n] in
  lemma_index_result_shape start seed xs;
  lemma_index_core v;
  lemma_index_length v.indexed_core xs;
  lemma_index_subtotal v start n;
  lemma_index_scale v.indexed_core seed n subtotal;
  lemma_index_formula v.indexed_core.integer v.indexed_core.sequence start seed xs
#pop-options
private let lemma_index_source (e start seed xs:expr)
  : Lemma (requires indexed_view e=Some (start,seed,xs))
    (ensures e=N.folding_indexed (lambda3 indexed_body) start seed xs /\
      get_sort start=S.int_sort /\ get_sort seed=S.int_sort /\ get_sort xs=H.sequence_sort /\
      get_sort (lambda3 indexed_body)=N.ternary_sort) =
  match e with App _ [_;_;_;_] -> () | _ -> ()
private let lemma_index_value (v:indexed_valuation) (e start seed xs:expr)
  : Lemma (requires indexed_model v /\ indexed_view e=Some (start,seed,xs))
    (ensures v.indexed_core.integer e==
      Q.fold_lefti (v.indexed_core.ternary (lambda3 indexed_body))
        (v.indexed_core.integer start) (v.indexed_core.integer seed) (v.indexed_core.sequence xs)) =
  lemma_index_source e start seed xs;
  assert (v.indexed_core.integer e=N.foldi_meaning v.indexed_core e)
private let lemma_index_rewrite_shape (e out:expr)
  : Lemma (requires indexed_rewrite e=Some out)
    (ensures (match indexed_view e with
      | Some (start,seed,xs) -> out==indexed_result start seed xs
      | _ -> False)) =
  match indexed_view e with Some _ -> () | _ -> ()
#push-options "--fuel 0 --ifuel 0"
private let lemma_index_rewrite (v:indexed_valuation) (e out:expr)
  : Lemma (requires indexed_model v /\ indexed_rewrite e=Some out)
    (ensures v.indexed_core.integer e==v.indexed_core.integer out) =
  lemma_index_rewrite_shape e out;
  lemma_index_functions v;
  match indexed_view e with
  | Some (start,seed,xs) ->
    lemma_index_source e start seed xs;
    lemma_index_value v e start seed xs;
    lemma_index_result v start seed xs;
    lemma_index_fold (v.indexed_core.ternary (lambda3 indexed_body))
      (v.indexed_core.integer start) (v.indexed_core.integer seed) (v.indexed_core.sequence xs)
  | _ -> ()
#pop-options
let lemma_check_indexed_values (v:indexed_valuation) x y =
  if indexed_rewrite x=Some y then lemma_index_rewrite v x y
  else lemma_index_rewrite v y x
#pop-options
