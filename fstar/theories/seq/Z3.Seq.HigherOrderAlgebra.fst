module Z3.Seq.HigherOrderAlgebra

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module H = Z3.Seq.HigherOrderDispatch
module Q = Z3.Seq.Semantics
module D = Z3.Ast.Scope
module W = Z3.Seq.Rewrites
module V = Z3.Datatype.Value

let rec lemma_map_identity (f:int -> int) (s:list int)
  : Lemma (requires forall x. f x == x) (ensures Q.map f s == s) (decreases s) =
  match s with [] -> () | _::tail -> lemma_map_identity f tail
let rec lemma_map_compose (g f h:int -> int) (s:list int)
  : Lemma (requires forall x. h x == g (f x))
          (ensures Q.map g (Q.map f s) == Q.map h s) (decreases s) =
  match s with [] -> () | _::tail -> lemma_map_compose g f h tail
let rec lemma_mapi_identity (f:int -> int -> int) (k:int) (s:list int)
  : Lemma (requires forall i x. f i x == x) (ensures Q.mapi f k s == s) (decreases s) =
  match s with [] -> () | _::tail -> lemma_mapi_identity f (k+1) tail
let rec lemma_mapi_concat (f:int -> int -> int) (k:int) (a b:list int)
  : Lemma (Q.mapi f k (Q.concat a b) ==
           Q.concat (Q.mapi f k a) (Q.mapi f (k + Q.len a) b)) (decreases a) =
  match a with [] -> () | _::tail -> lemma_mapi_concat f (k+1) tail b
let rec lemma_mapi_shift (f g:int -> int -> int) (offset k:int) (s:list int)
  : Lemma (requires forall i x. g i x == f (i+offset) x)
          (ensures Q.mapi g k s == Q.mapi f (k+offset) s) (decreases s) =
  match s with [] -> () | _::tail -> lemma_mapi_shift f g offset (k+1) tail
let rec lemma_mapi_compose (g f h:int -> int -> int) (k:int) (s:list int)
  : Lemma (requires forall i x. h i x == g i (f i x))
          (ensures Q.mapi g k (Q.mapi f k s) == Q.mapi h k s) (decreases s) =
  match s with [] -> () | _::tail -> lemma_mapi_compose g f h (k+1) tail
let rec lemma_fold_identity (f:int -> int -> int) (init:int) (s:list int)
  : Lemma (requires forall acc x. f acc x == acc)
          (ensures Q.fold_left f init s == init) (decreases s) =
  match s with [] -> () | _::tail -> lemma_fold_identity f init tail
let rec lemma_fold_concat (f:int -> int -> int) (init:int) (a b:list int)
  : Lemma (Q.fold_left f init (Q.concat a b) ==
           Q.fold_left f (Q.fold_left f init a) b) (decreases a) =
  match a with [] -> () | x::tail -> lemma_fold_concat f (f init x) tail b
let rec lemma_foldi_concat (f:int -> int -> int -> int) (k init:int) (a b:list int)
  : Lemma (Q.fold_lefti f k init (Q.concat a b) ==
           Q.fold_lefti f (k + Q.len a) (Q.fold_lefti f k init a) b) (decreases a) =
  match a with [] -> () | x::tail -> lemma_foldi_concat f (k+1) (f k init x) tail b
let rec lemma_fold_map (f:int -> int -> int) (g:int -> int)
    (h:int -> int -> int) (init:int) (s:list int)
  : Lemma (requires forall acc x. h acc x == f acc (g x))
          (ensures Q.fold_left f init (Q.map g s) == Q.fold_left h init s) (decreases s) =
  match s with [] -> () | x::tail -> lemma_fold_map f g h (h init x) tail

let lemma_models (v:valuation) (e:expr)
  : Lemma (requires model v)
    (ensures H.model v.sequence v.integer v.boolean v.unary v.binary /\
      v.sequence e == H.sequence_meaning v.sequence v.integer v.unary v.binary e /\
      v.sequence e == S.meaning (S.view e) v.sequence v.integer v.integer /\
      v.integer e == H.integer_meaning v.sequence v.integer v.unary v.binary e /\
      v.integer e == C.integer_meaning v.sequence v.integer e /\
      v.integer e == foldi_meaning v e) = ()
let lemma_bound (v:valuation) (env:list int) (e:expr)
  : Lemma (requires model v)
          (ensures v.bound env e == binding_meaning v env e) = ()
let lemma_unary_identity (v:valuation) (x:int)
  : Lemma (requires model v) (ensures v.unary identity x == x) =
  lemma_bound v [x] element
let lemma_binary_identities (v:valuation) (x y:int)
  : Lemma (requires model v)
          (ensures v.binary indexed_identity x y == y /\ v.binary accumulator x y == x) =
  lemma_bound v [y; x] element;
  lemma_bound v [y; x] first
let lemma_composition (v:valuation) (g f:expr) (x:int)
  : Lemma (requires model v /\ get_sort g == H.unary_sort /\ get_sort f == H.unary_sort /\
                    D.scoped [] g /\ D.scoped [] f)
          (ensures v.unary (compose g f) x == v.unary g (v.unary f x)) =
  lemma_bound v [x] (H.selection g [H.selection f [element]]);
  lemma_bound v [x] (H.selection f [element]);
  lemma_bound v [x] element
let lemma_indexed_composition (v:valuation) (g f:expr) (k x:int)
  : Lemma (requires model v /\ get_sort g == H.binary_sort /\ get_sort f == H.binary_sort /\
                    D.scoped [] g /\ D.scoped [] f)
          (ensures v.binary (indexed_compose g f) k x == v.binary g k (v.binary f k x)) =
  lemma_bound v [x; k] (H.selection g [first; H.selection f [first; element]]);
  lemma_bound v [x; k] (H.selection f [first; element]);
  lemma_bound v [x; k] first;
  lemma_bound v [x; k] element
let lemma_shift (v:valuation) (f offset:expr) (k x:int)
  : Lemma (requires model v /\ get_sort f == H.binary_sort /\ get_sort offset == S.int_sort /\
                    D.scoped [] f /\ D.scoped [] offset)
          (ensures v.binary (shift f offset) k x == v.binary f (k + v.integer offset) x) =
  lemma_bound v [x; k] (H.selection f [C.sum [first; offset]; element]);
  lemma_bound v [x; k] (C.sum [first; offset]);
  lemma_bound v [x; k] first;
  lemma_bound v [x; k] element;
  lemma_bound v [x; k] offset
let lemma_fold_composition (v:valuation) (f g:expr) (acc x:int)
  : Lemma (requires model v /\ get_sort f == H.binary_sort /\ get_sort g == H.unary_sort /\
                    D.scoped [] f /\ D.scoped [] g)
          (ensures v.binary (fold_map f g) acc x == v.binary f acc (v.unary g x)) =
  lemma_bound v [x; acc] (H.selection f [first; H.selection g [element]]);
  lemma_bound v [x; acc] (H.selection g [element]);
  lemma_bound v [x; acc] first;
  lemma_bound v [x; acc] element

let lemma_concat (v:valuation) (a b:expr)
  : Lemma (requires model v /\ get_sort a == H.sequence_sort /\ get_sort b == H.sequence_sort)
          (ensures v.sequence (S.concat_expr H.sequence_sort [a; b]) ==
                   Q.concat (v.sequence a) (v.sequence b)) =
  lemma_models v a;
  S.lemma_concat v.sequence v.integer v.integer H.sequence_sort [a; b];
  W.lemma_concat_empty_r (v.sequence b)
let lemma_offset (v:valuation) (k a:expr)
  : Lemma (requires model v /\ get_sort k == S.int_sort /\ get_sort a == H.sequence_sort)
          (ensures v.integer (C.sum [k; C.length a]) == v.integer k + Q.len (v.sequence a)) =
  lemma_models v (C.sum [k; C.length a]);
  lemma_models v (C.length a)

let lemma_mapi_value (v:valuation) (e f k x:expr)
  : Lemma (requires model v /\ H.view e == H.Mapi f k x)
    (ensures v.sequence e == Q.mapi (v.binary f) (v.integer k) (v.sequence x)) =
  lemma_models v e
let lemma_zero (v:valuation)
  : Lemma (requires model v) (ensures v.integer (C.numeral 0) == 0) =
  lemma_models v (C.numeral 0)

#push-options "--fuel 0 --ifuel 0"
let lemma_shift_join (left right:list int) (f g:int -> int -> int)
    (offset start:int) (s:list int)
  : Lemma (requires left == Q.mapi f offset s /\ right == Q.mapi g start s /\
      start == 0 /\ Q.mapi g 0 s == Q.mapi f (0 + offset) s)
    (ensures left == right) = ()
let lemma_shift_values (v:valuation) (e out f k x:expr)
  : Lemma (requires model v /\ H.view e == H.Mapi f k x /\
      H.view out == H.Mapi (shift f k) (C.numeral 0) x /\
      get_sort f == H.binary_sort /\ get_sort k == S.int_sort /\
      D.scoped [] f /\ D.scoped [] k)
    (ensures v.sequence e == v.sequence out) =
  lemma_mapi_value v e f k x;
  lemma_mapi_value v out (shift f k) (C.numeral 0) x;
  lemma_zero v;
  FStar.Classical.forall_intro (fun i ->
    FStar.Classical.forall_intro (lemma_shift v f k i));
  lemma_mapi_shift (v.binary f) (v.binary (shift f k)) (v.integer k) 0 (v.sequence x);
  lemma_shift_join (v.sequence e) (v.sequence out) (v.binary f) (v.binary (shift f k))
    (v.integer k) (v.integer (C.numeral 0)) (v.sequence x)
#pop-options

let composition_shape (e out:expr) =
  match H.view e with
  | H.Mapi f k x ->
    (match S.view x with
     | S.Concat [_; _] -> True
     | _ ->
       if f = indexed_identity then True
       else if k <> C.numeral 0 && D.scoped [] f && D.scoped [] k
       then out == H.indexed (shift f k) (C.numeral 0) x /\
         H.view out == H.Mapi (shift f k) (C.numeral 0) x /\
         get_sort e == H.sequence_sort /\ get_sort out == H.sequence_sort
       else (match H.view x with
         | H.Mapi g _ a ->
           out == H.indexed (indexed_compose f g) (C.numeral 0) a /\
           H.view out == H.Mapi (indexed_compose f g) (C.numeral 0) a /\
           get_sort e == H.sequence_sort /\ get_sort out == H.sequence_sort
         | _ -> True))
  | H.Fold f init x ->
    if f = accumulator then True
    else (match S.view x with
      | S.Concat [_; _] -> True
      | _ ->
        (match H.view x with
         | H.Map g a ->
           out == H.folding (fold_map f g) init a /\
           H.view out == H.Fold (fold_map f g) init a /\
           get_sort e == S.int_sort /\ get_sort out == S.int_sort
         | _ -> True))
  | _ -> True
let lemma_composition_shape (e out:expr)
  : Lemma (requires rewrite e == Some out) (ensures composition_shape e out) =
  match H.view e with
  | H.Mapi f k x ->
    if f = indexed_identity then ()
    else (match S.view x with
      | S.Concat [_; _] -> ()
      | _ ->
        if k <> C.numeral 0 && D.scoped [] f && D.scoped [] k then ()
        else (match H.view x with H.Mapi _ _ _ -> () | _ -> ()))
  | H.Fold f _ x ->
    if f = accumulator then ()
    else (match S.view x with
      | S.Concat [_; _] -> ()
      | _ -> (match H.view x with H.Map _ _ -> () | _ -> ()))
  | _ -> ()

let lemma_shift_shape (e out f k x:expr)
  : Lemma (requires rewrite e == Some out /\ H.view e == H.Mapi f k x /\
      f <> indexed_identity /\ (match S.view x with S.Concat [_; _] -> False | _ -> True) /\
      k <> C.numeral 0 /\ D.scoped [] f /\ D.scoped [] k)
    (ensures H.view out == H.Mapi (shift f k) (C.numeral 0) x /\
      get_sort e == H.sequence_sort /\ get_sort out == H.sequence_sort) =
  lemma_composition_shape e out
let lemma_indexed_shape (e out f k x g j a:expr)
  : Lemma (requires rewrite e == Some out /\ H.view e == H.Mapi f k x /\
      f <> indexed_identity /\ (match S.view x with S.Concat [_; _] -> False | _ -> True) /\
      not (k <> C.numeral 0 && D.scoped [] f && D.scoped [] k) /\
      H.view x == H.Mapi g j a)
    (ensures H.view out == H.Mapi (indexed_compose f g) (C.numeral 0) a /\
      get_sort e == H.sequence_sort /\ get_sort out == H.sequence_sort /\
      k == C.numeral 0 /\ j == C.numeral 0) =
  lemma_composition_shape e out
let lemma_fold_map_shape (e out f init x g a:expr)
  : Lemma (requires rewrite e == Some out /\ H.view e == H.Fold f init x /\
      f <> accumulator /\ (match S.view x with S.Concat [_; _] -> False | _ -> True) /\
      H.view x == H.Map g a)
    (ensures H.view out == H.Fold (fold_map f g) init a /\
      get_sort e == S.int_sort /\ get_sort out == S.int_sort) =
  lemma_composition_shape e out

let lemma_rewrite (v:valuation) (e out:expr) =
  lemma_models v e;
  lemma_models v out;
  match H.view e with
  | H.Map g x ->
    if g = identity then (
      FStar.Classical.forall_intro (lemma_unary_identity v);
      lemma_map_identity (v.unary identity) (v.sequence x))
    else (match H.view x with
      | H.Map f a ->
        lemma_models v x;
        FStar.Classical.forall_intro (lemma_composition v g f);
        lemma_map_compose (v.unary g) (v.unary f) (v.unary (compose g f)) (v.sequence a)
      | _ -> ())
  | H.Mapi f k x ->
    if f = indexed_identity then (
      FStar.Classical.forall_intro (fun i ->
        FStar.Classical.forall_intro (lemma_binary_identities v i));
      lemma_mapi_identity (v.binary indexed_identity) (v.integer k) (v.sequence x))
    else (match S.view x with
      | S.Concat [a; b] ->
        lemma_models v x;
        W.lemma_concat_empty_r (v.sequence b);
        lemma_models v (H.indexed f k a);
        lemma_models v (H.indexed f (C.sum [k; C.length a]) b);
        lemma_concat v (H.indexed f k a) (H.indexed f (C.sum [k; C.length a]) b);
        lemma_offset v k a;
        lemma_mapi_concat (v.binary f) (v.integer k) (v.sequence a) (v.sequence b)
      | _ ->
        if k <> C.numeral 0 && D.scoped [] f && D.scoped [] k then (
          lemma_shift_shape e out f k x;
          lemma_shift_values v e out f k x)
        else (match H.view x with
          | H.Mapi g j a ->
            lemma_indexed_shape e out f k x g j a;
            lemma_mapi_value v e f k x;
            lemma_mapi_value v x g j a;
            lemma_mapi_value v out (indexed_compose f g) (C.numeral 0) a;
            lemma_zero v;
            FStar.Classical.forall_intro (fun i ->
              FStar.Classical.forall_intro (lemma_indexed_composition v f g i));
            lemma_mapi_compose (v.binary f) (v.binary g) (v.binary (indexed_compose f g)) 0 (v.sequence a)
          | _ -> ()))
  | H.Fold f init x ->
    if f = accumulator then (
      FStar.Classical.forall_intro (fun i ->
        FStar.Classical.forall_intro (lemma_binary_identities v i));
      lemma_fold_identity (v.binary accumulator) (v.integer init) (v.sequence x))
    else (match S.view x with
      | S.Concat [a; b] ->
        lemma_models v x;
        W.lemma_concat_empty_r (v.sequence b);
        lemma_models v (H.folding f init a);
        lemma_fold_concat (v.binary f) (v.integer init) (v.sequence a) (v.sequence b)
      | _ ->
        (match H.view x with
         | H.Map g a ->
           lemma_fold_map_shape e out f init x g a;
           lemma_models v x;
           FStar.Classical.forall_intro (fun i ->
             FStar.Classical.forall_intro (lemma_fold_composition v f g i));
           lemma_fold_map (v.binary f) (v.unary g) (v.binary (fold_map f g))
             (v.integer init) (v.sequence a)
         | _ -> ()))
  | _ ->
    (match e with
     | App _ [f; k; init; x] ->
       (match S.view x with
        | S.Concat [a; b] ->
          lemma_models v x;
          W.lemma_concat_empty_r (v.sequence b);
          lemma_offset v k a;
          lemma_models v (folding_indexed f k init a);
          lemma_foldi_concat (v.ternary f) (v.integer k) (v.integer init)
            (v.sequence a) (v.sequence b)
        | _ -> ())
     | _ -> ())

let lemma_check_values (v:valuation) (x y:expr) =
  if rewrite x = Some y then lemma_rewrite v x y else lemma_rewrite v y x
let lemma_check (#base:sort -> Type0) sigma i rho sequence_project integer_project v x y =
  lemma_check_values v x y
