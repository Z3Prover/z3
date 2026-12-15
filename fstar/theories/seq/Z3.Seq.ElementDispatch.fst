module Z3.Seq.ElementDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module H = Z3.Seq.ConditionalDispatch
module Q = Z3.Seq.Semantics
module V = Z3.Datatype.Value

let lemma_models (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown)
          (ensures H.model v element integer boolean /\ G.model v element integer boolean /\
                   C.model v element integer boolean /\ S.model v element integer) =
  assert (H.model v element integer boolean);
  assert (G.model v element integer boolean);
  assert (C.model v element integer boolean);
  assert (S.model v element integer)

let lemma_choose_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
    (condition x y:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown /\
                     get_sort condition == bool_sort /\ get_sort x == get_sort y)
          (ensures element (H.choose condition x y) ==
                     (if boolean condition then element x else element y)) =
  assert (H.conditional (H.choose condition x y) == Some (condition, x, y));
  assert (element (H.choose condition x y) ==
    element_meaning v element integer boolean internal_unknown external_unknown (H.choose condition x y))

let lemma_access_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
    (kind:accessor) (x i:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown /\
                     S.sequence_sort (get_sort x) /\ get_sort i == S.int_sort)
          (ensures element (nth kind x i) ==
            access_value internal_unknown external_unknown kind (get_sort x) (v x) (integer i)) =
  assert (H.conditional (nth kind x i) == None);
  assert (element (nth kind x i) ==
    element_meaning v element integer boolean internal_unknown external_unknown (nth kind x i));
  match kind with
  | Public -> assert (view (nth Public x i) == Some (Public, x, i))
  | Interpreted -> assert (view (nth Interpreted x i) == Some (Interpreted, x, i))
  | Uninterpreted -> assert (view (nth Uninterpreted x i) == Some (Uninterpreted, x, i))

let lemma_lookup_cons (#a:Type) (x:a) (xs:Q.seq a) (index:nat)
  : Lemma (lookup (x :: xs) (index + 1) == lookup xs index) =
  ()

let rec lemma_lookup_concat (#a:Type) (xs ys:Q.seq a) (index:nat)
  : Lemma (lookup (Q.concat xs ys) index ==
             (if index < Q.len xs then lookup xs index else lookup ys (index - Q.len xs)))
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    if index > 0 then (
      lemma_lookup_cons x (Q.concat rest ys) (index - 1);
      lemma_lookup_cons x rest (index - 1);
      lemma_lookup_concat rest ys (index - 1)
    )

let rec lemma_lookup_denote (#a:Type) (element:expr -> GTot a) (xs:list expr) (index:nat)
  : Lemma (requires index < Q.len xs)
          (ensures lookup (G.denote element xs) index == Some (element (Q.nth xs index)))
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    if index > 0 then (
      lemma_lookup_denote element rest (index - 1);
      lemma_lookup_cons (element x) (G.denote element rest) (index - 1)
    )

let rec lemma_select (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
    (fuel:nat) (x:expr) (index:nat) (out:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown /\
                     select fuel x index == Some out)
          (ensures lookup (v x) index == Some (element out) /\
                   get_sort out == S.element_sort (get_sort x))
          (decreases %[fuel; 0]) =
  lemma_models v element integer boolean internal_unknown external_unknown;
  assert (fuel > 0 /\ S.sequence_sort (get_sort x));
  match G.evaluate 16 x with
  | Some xs ->
    G.lemma_evaluate v element integer boolean 16 x xs;
    lemma_lookup_denote element xs index
  | None ->
    (match H.conditional x with
     | Some (condition, a, b) ->
       H.lemma_conditional v element integer boolean x condition a b;
       (match select (fuel - 1) a index, select (fuel - 1) b index with
        | Some y, Some z ->
          lemma_select v element integer boolean internal_unknown external_unknown (fuel - 1) a index y;
          lemma_select v element integer boolean internal_unknown external_unknown (fuel - 1) b index z;
          lemma_choose_value v element integer boolean internal_unknown external_unknown condition y z
        | _ -> ())
     | _ ->
       assert (v x == S.meaning (S.view x) v element integer);
       (match S.view x with
        | S.Concat xs ->
          lemma_select_many v element integer boolean internal_unknown external_unknown (fuel - 1) xs index out
        | _ -> ()))
and lemma_select_many (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
    (fuel:nat) (xs:list expr) (index:nat) (out:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown /\
                     select_many fuel xs index == Some out)
          (ensures lookup (S.concat_values v xs) index == Some (element out))
          (decreases %[fuel; 1; xs]) =
  match xs with
  | [] -> ()
  | x :: rest ->
    (match select fuel x index with
     | Some selected ->
       lemma_select v element integer boolean internal_unknown external_unknown fuel x index selected;
       lemma_lookup_concat (v x) (S.concat_values v rest) index
     | None ->
       (match H.exact_length 16 x with
        | Some n ->
          H.lemma_exact_length v element integer boolean 16 x n;
          lemma_select_many v element integer boolean internal_unknown external_unknown
            fuel rest (index - n) out;
          lemma_lookup_concat (v x) (S.concat_values v rest) index
        | _ -> ()))

let lemma_guard (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a) (x i:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown /\
                     S.sequence_sort (get_sort x) /\ get_sort i == S.int_sort)
          (ensures boolean (guard x i) == (integer i >= 0 && integer i < Q.len (v x))) =
  lemma_models v element integer boolean internal_unknown external_unknown;
  assert (integer (C.numeral 0) == C.integer_meaning v integer (C.numeral 0));
  assert (integer (C.length x) == C.integer_meaning v integer (C.length x));
  assert (boolean (compare true i (C.numeral 0)) ==
    boolean_meaning integer boolean (compare true i (C.numeral 0)));
  assert (boolean (compare false (C.length x) i) ==
    boolean_meaning integer boolean (compare false (C.length x) i));
  assert (boolean (negation (compare false (C.length x) i)) ==
    boolean_meaning integer boolean (negation (compare false (C.length x) i)));
  assert (boolean (guard x i) == boolean_meaning integer boolean (guard x i))

let lemma_inside_at_zero (#a:Type) (unknown:sort -> Q.seq a -> int -> GTot a)
    (s:sort) (xs:Q.seq a)
  : Lemma (inside unknown s (Q.at xs 0) 0 == inside unknown s xs 0) =
  match xs with [] -> () | _ :: _ -> ()

let lemma_step (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a) (e out:expr) =
  lemma_models v element integer boolean internal_unknown external_unknown;
  assert (element e == element_meaning v element integer boolean internal_unknown external_unknown e);
  match view e with
  | Some (kind, x, i) ->
    if kind <> Uninterpreted then (
      if kind = Public && H.exhausted 16 x i then (
        H.lemma_exhausted v element integer boolean 16 x i;
        lemma_access_value v element integer boolean internal_unknown external_unknown Uninterpreted x i
      ) else (
        let selected =
          match S.number i with Some n -> if n >= 0 then select 16 x n else None | _ -> None in
        match selected with
        | Some chosen ->
          assert (integer i == C.integer_meaning v integer i);
          (match S.number i with
           | Some n ->
             lemma_select v element integer boolean internal_unknown external_unknown 16 x n chosen
           | _ -> ())
        | None ->
          if kind = Public then (
            lemma_guard v element integer boolean internal_unknown external_unknown x i;
            lemma_access_value v element integer boolean internal_unknown external_unknown Interpreted x i;
            lemma_access_value v element integer boolean internal_unknown external_unknown Uninterpreted x i;
            lemma_choose_value v element integer boolean internal_unknown external_unknown
              (guard x i) (nth Interpreted x i) (nth Uninterpreted x i)
          ) else (
            match S.view x with
            | S.At y j ->
              assert (integer i == C.integer_meaning v integer i);
              assert (integer j == C.integer_meaning v integer j);
              assert (v x == S.meaning (S.view x) v element integer);
              lemma_inside_at_zero internal_unknown (get_sort x) (v y);
              lemma_access_value v element integer boolean internal_unknown external_unknown Interpreted y i
            | _ ->
              (match H.conditional x with
               | Some (condition, a, b) ->
                 H.lemma_conditional v element integer boolean x condition a b;
                 lemma_access_value v element integer boolean internal_unknown external_unknown Interpreted a i;
                 lemma_access_value v element integer boolean internal_unknown external_unknown Interpreted b i;
                 lemma_choose_value v element integer boolean internal_unknown external_unknown
                   condition (nth Interpreted a i) (nth Interpreted b i)
               | _ -> ())
          )
      )
    ) else (
      match H.conditional x with
      | Some (condition, a, b) ->
        H.lemma_conditional v element integer boolean x condition a b;
        lemma_access_value v element integer boolean internal_unknown external_unknown Uninterpreted a i;
        lemma_access_value v element integer boolean internal_unknown external_unknown Uninterpreted b i;
        lemma_choose_value v element integer boolean internal_unknown external_unknown
          condition (nth Uninterpreted a i) (nth Uninterpreted b i)
      | _ -> ()
    )
  | _ -> ()

let rec lemma_normalize (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a) (fuel:nat) (e:expr)
  : Lemma (requires model v element integer boolean internal_unknown external_unknown)
          (ensures element e == element (normalize fuel e) /\
                   get_sort (normalize fuel e) == get_sort e)
          (decreases fuel) =
  if fuel > 0 then (
    match H.conditional e with
    | Some (condition, x, y) ->
      lemma_choose_value v element integer boolean internal_unknown external_unknown condition x y;
      lemma_normalize v element integer boolean internal_unknown external_unknown (fuel - 1) x;
      lemma_normalize v element integer boolean internal_unknown external_unknown (fuel - 1) y;
      lemma_choose_value v element integer boolean internal_unknown external_unknown
        condition (normalize (fuel - 1) x) (normalize (fuel - 1) y)
    | _ ->
      (match step e with
       | Some out ->
         lemma_step v element integer boolean internal_unknown external_unknown e out;
         lemma_normalize v element integer boolean internal_unknown external_unknown (fuel - 1) out
       | _ -> ())
  )

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (element_project:(s:sort -> V.value base sigma s -> GTot a))
    (internal_unknown external_unknown:sort -> Q.seq a -> int -> GTot a)
    (x y:expr) =
  lemma_normalize sequence element integer boolean internal_unknown external_unknown 16 x;
  lemma_normalize sequence element integer boolean internal_unknown external_unknown 16 y
