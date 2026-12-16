module Z3.Seq.HigherOrderDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module T = Z3.Seq.TraversalDispatch
module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites
module H = Z3.Seq.HigherOrderLaws
module V = Z3.Datatype.Value

#push-options "--z3rlimit 10"
let rec lemma_extract_nat_mapi (#a #b:eqtype) (f:int -> a -> b)
    (k:int) (s:list a) (i n:nat)
  : Lemma (Q.extract_nat (Q.mapi f k s) i n ==
           Q.mapi f (k + i) (Q.extract_nat s i n)) (decreases s) =
  match s with
  | [] -> ()
  | _ :: rest ->
    if i > 0 then lemma_extract_nat_mapi f (k + 1) rest (i - 1) n
    else if n > 0 then lemma_extract_nat_mapi f (k + 1) rest 0 (n - 1)

let lemma_extract_mapi (#a #b:eqtype) (f:int -> a -> b)
    (k:int) (s:list a) (i n:int)
  : Lemma (Q.extract (Q.mapi f k s) i n ==
           Q.mapi f (k + i) (Q.extract s i n)) =
  if i >= 0 && n > 0 then lemma_extract_nat_mapi f k s i n
#pop-options

let lemma_models (v:expr -> GTot (Q.seq int)) (integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (unary:expr -> int -> int) (binary:expr -> int -> int -> int)
    (e:expr)
  : Lemma (requires model v integer boolean unary binary)
    (ensures C.model v integer integer boolean /\
      v e == S.meaning (S.view e) v integer integer /\
      integer e == C.integer_meaning v integer e /\
      v e == sequence_meaning v integer unary binary e /\
      integer e == integer_meaning v integer unary binary e) = ()

let lemma_map_value (v:expr -> GTot (Q.seq int)) (integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (unary:expr -> int -> int) (binary:expr -> int -> int -> int)
    (f x:expr)
  : Lemma (requires model v integer boolean unary binary /\
      get_sort f == unary_sort /\ get_sort x == sequence_sort)
    (ensures v (mapping f x) == Q.map (unary f) (v x)) =
  lemma_models v integer boolean unary binary (mapping f x)

let lemma_selection (v:expr -> GTot (Q.seq int)) (integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (unary:expr -> int -> int) (binary:expr -> int -> int -> int)
    (f:expr) (xs:list expr)
  : Lemma (requires model v integer boolean unary binary /\
      (match xs with
       | [x] -> get_sort f == unary_sort /\ get_sort x == S.int_sort
       | [x; y] -> get_sort f == binary_sort /\ get_sort x == S.int_sort /\ get_sort y == S.int_sort
       | _ -> False))
    (ensures (match xs with
      | [x] -> integer (selection f xs) == unary f (integer x)
      | [x; y] -> integer (selection f xs) == binary f (integer x) (integer y)
      | _ -> False)) =
  lemma_models v integer boolean unary binary (selection f xs);
  match xs with [_] -> () | [_; _] -> () | _ -> ()

let lemma_unit (v:expr -> GTot (Q.seq int)) (integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (unary:expr -> int -> int) (binary:expr -> int -> int -> int)
    (x:expr)
  : Lemma (requires model v integer boolean unary binary /\ get_sort x == S.int_sort)
    (ensures v (unit x) == [integer x]) =
  lemma_models v integer boolean unary binary (unit x)

let lemma_concat (v:expr -> GTot (Q.seq int)) (integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (unary:expr -> int -> int) (binary:expr -> int -> int -> int)
    (x y:expr)
  : Lemma (requires model v integer boolean unary binary /\
      get_sort x == sequence_sort /\ get_sort y == sequence_sort)
    (ensures v (S.concat_expr sequence_sort [x; y]) == Q.concat (v x) (v y)) =
  lemma_models v integer boolean unary binary x;
  S.lemma_concat v integer integer sequence_sort [x; y];
  W.lemma_concat_empty_r (v y)

let lemma_rewrite (v:expr -> GTot (Q.seq int)) (integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (unary:expr -> int -> int) (binary:expr -> int -> int -> int)
    (e out:expr) =
  lemma_models v integer boolean unary binary e;
  lemma_models v integer boolean unary binary out;
  match view e with
  | Map f x ->
    lemma_models v integer boolean unary binary x;
    (match S.view x with
     | S.Empty -> ()
     | S.Unit y ->
       lemma_selection v integer boolean unary binary f [y];
       lemma_unit v integer boolean unary binary (selection f [y])
     | S.Concat [a; b] ->
       lemma_map_value v integer boolean unary binary f a;
       lemma_map_value v integer boolean unary binary f b;
       lemma_concat v integer boolean unary binary (mapping f a) (mapping f b);
       W.lemma_concat_empty_r (v b);
       W.lemma_map_concat (unary f) (v a) (v b)
     | _ -> ())
  | Mapi f k x ->
    lemma_models v integer boolean unary binary x;
    (match S.view x with
     | S.Empty -> ()
     | S.Unit y ->
       lemma_selection v integer boolean unary binary f [k; y];
       lemma_unit v integer boolean unary binary (selection f [k; y])
     | _ -> ())
  | Fold f init x ->
    lemma_models v integer boolean unary binary x;
    (match S.view x with
     | S.Empty -> ()
     | S.Unit y -> lemma_selection v integer boolean unary binary f [init; y]
     | _ -> ())
  | Other ->
    (match C.integer_view e with
     | C.Length x ->
       lemma_models v integer boolean unary binary x;
       (match view x with
        | Map f a -> W.lemma_len_map (unary f) (v a)
        | Mapi f k a -> H.lemma_len_mapi (binary f) (integer k) (v a)
        | _ -> ())
     | _ ->
       (match S.view e with
        | S.Extract x i n ->
          T.lemma_source_shape e;
          lemma_models v integer boolean unary binary x;
          (match view x with
           | Map f a ->
             T.lemma_extract_value v integer integer boolean a i n;
             lemma_map_value v integer boolean unary binary f (T.extract a i n);
             H.lemma_extract_map (unary f) (v a) (integer i) (integer n)
           | Mapi f k a ->
             T.lemma_extract_value v integer integer boolean a i n;
             lemma_models v integer boolean unary binary
               (indexed f (C.sum [k; i]) (T.extract a i n));
             lemma_models v integer boolean unary binary (C.sum [k; i]);
             H.lemma_extract_mapi (binary f) (integer k) (v a) (integer i) (integer n)
           | _ -> ())
        | _ -> ()))

let lemma_check_values (v:expr -> GTot (Q.seq int)) (integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (unary:expr -> int -> int) (binary:expr -> int -> int -> int)
    (x y:expr) =
  if rewrite x = Some y then lemma_rewrite v integer boolean unary binary x y
  else lemma_rewrite v integer boolean unary binary y x

let lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (Q.seq int)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (boolean:expr -> GTot bool) (unary:expr -> int -> int) (binary:expr -> int -> int -> int)
    (x y:expr) =
  lemma_check_values (S.typed_sequence sigma i rho sequence_project)
    (C.typed_integer sigma i rho integer_project) boolean unary binary x y
