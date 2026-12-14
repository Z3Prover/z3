module Z3.Seq.PredicateDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites
module P = Z3.Seq.PredicateLaws
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

let lemma_pair_view (e x y:expr)
  : Lemma (requires concat_pair e == Some (x, y))
          (ensures S.view e == S.Concat [x; y]) =
  match S.view e with S.Concat [p; q] -> () | _ -> ()

let lemma_concat_shape (e:expr) (xs:list expr)
  : Lemma (requires S.view e == S.Concat xs)
          (ensures S.sequence_sort (get_sort e) /\ S.same_sorts (get_sort e) xs) =
  match e with App f ys -> () | _ -> ()

let lemma_sequence (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e:expr)
  : Lemma (requires model v element integer boolean)
          (ensures v e == S.meaning (S.view e) v element integer) = ()

let lemma_pair (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e x y:expr)
  : Lemma (requires model v element integer boolean /\ concat_pair e == Some (x, y))
          (ensures v e == Q.concat (v x) (v y) /\
            S.sequence_sort (get_sort e) /\ get_sort x == get_sort e /\
            get_sort y == get_sort e) =
  lemma_pair_view e x y;
  lemma_concat_shape e [x; y];
  assert (FStar.List.Tot.for_all (fun z -> get_sort z = get_sort e) [y]);
  lemma_sequence v element integer boolean e;
  W.lemma_concat_empty_r (v y)

let lemma_unit (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e x:expr)
  : Lemma (requires model v element integer boolean /\ S.view e == S.Unit x)
          (ensures v e == [element x] /\ S.sequence_sort (get_sort e) /\
            get_sort x == S.element_sort (get_sort e)) =
  lemma_sequence v element integer boolean e

let lemma_empty (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (s:sort)
  : Lemma (requires model v element integer boolean /\ S.sequence_sort s)
          (ensures v (S.empty_expr s) == [] /\ get_sort (S.empty_expr s) == s) =
  lemma_sequence v element integer boolean (S.empty_expr s)

let lemma_unit_pair (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e x y:expr)
  : Lemma (requires model v element integer boolean /\
            concat_pair e == Some (x, y) /\ is_unit x /\ is_unit y)
          (ensures v e <> [] /\ (forall z. v e <> [z])) =
  lemma_pair v element integer boolean e x y;
  match S.view x, S.view y with
  | S.Unit p, S.Unit q ->
    lemma_unit v element integer boolean x p;
    lemma_unit v element integer boolean y q
  | _ -> ()

let lemma_equal_sequence (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v element integer boolean /\
            S.sequence_sort (get_sort x) /\ get_sort x == get_sort y)
          (ensures boolean (C.equal x y) == (v x = v y)) =
  assert (boolean (C.equal x y) == C.boolean_meaning v boolean (C.equal x y))

let lemma_equal_element (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v element integer boolean /\
            not (S.sequence_sort (get_sort x)) /\ get_sort x == get_sort y)
          (ensures boolean (C.equal x y) == (element x = element y)) =
  assert (boolean (C.equal x y) == logic_meaning element boolean (C.equal x y))

let lemma_binary (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v element integer boolean /\
            get_sort x == bool_sort /\ get_sort y == bool_sort)
          (ensures boolean (both x y) == (boolean x && boolean y) /\
            boolean (either x y) == (boolean x || boolean y)) =
  assert (boolean (both x y) == logic_meaning element boolean (both x y));
  assert (boolean (either x y) == logic_meaning element boolean (either x y))

let lemma_predicate (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v element integer boolean /\
            S.sequence_sort (get_sort x) /\ get_sort x == get_sort y)
          (ensures boolean (contains x y) == Q.semantic_contains (v x) (v y) /\
            boolean (prefix x y) == Q.semantic_prefix (v x) (v y) /\
            boolean (suffix x y) == Q.semantic_suffix (v x) (v y)) =
  assert (boolean (contains x y) == C.boolean_meaning v boolean (contains x y));
  assert (boolean (prefix x y) == C.boolean_meaning v boolean (prefix x y));
  assert (boolean (suffix x y) == C.boolean_meaning v boolean (suffix x y))

let lemma_truth (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (b:bool)
  : Lemma (requires model v element integer boolean)
          (ensures boolean (C.truth b) == b) =
  assert (boolean (C.truth b) == C.boolean_meaning v boolean (C.truth b))

let lemma_rewrite_predicate (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v element integer boolean /\ rewrite_predicate e == Some out)
          (ensures boolean e == boolean out) =
  assert (boolean e == C.boolean_meaning v boolean e);
  match C.boolean_view e with
  | C.Equal x y ->
    (match S.view x, S.view y with
     | S.Unit a, S.Unit b ->
       lemma_unit v element integer boolean x a;
       lemma_unit v element integer boolean y b;
       lemma_equal_element v element integer boolean a b
     | S.Unit p, S.Concat [a; b] ->
       lemma_unit v element integer boolean x p;
       lemma_unit_pair v element integer boolean y a b;
       lemma_truth v element integer boolean false
     | S.Concat [a; b], S.Empty ->
       lemma_unit_pair v element integer boolean x a b;
       lemma_sequence v element integer boolean y;
       lemma_truth v element integer boolean false
     | _ -> ())
  | C.Contains x y ->
    (match S.view x, S.view y with
     | S.Unit a, S.Unit b ->
       lemma_unit v element integer boolean x a;
       lemma_unit v element integer boolean y b;
       lemma_equal_sequence v element integer boolean x y;
       P.lemma_contains_singleton_source (element a) (v y)
     | S.Unit a, _ ->
       lemma_unit v element integer boolean x a;
       lemma_empty v element integer boolean (get_sort y);
       lemma_equal_sequence v element integer boolean y (S.empty_expr (get_sort y));
       lemma_equal_sequence v element integer boolean x y;
       lemma_binary v element integer boolean
         (C.equal y (S.empty_expr (get_sort y))) (C.equal x y);
       P.lemma_contains_singleton_source (element a) (v y)
     | S.Concat [a; b], S.Unit c ->
       lemma_pair v element integer boolean x a b;
       lemma_unit v element integer boolean y c;
       P.lemma_contains_singleton_concat (v a) (v b) (element c);
       if is_unit a && is_unit b then (
         match S.view a, S.view b with
         | S.Unit p, S.Unit q ->
           lemma_unit v element integer boolean a p;
           lemma_unit v element integer boolean b q;
           P.lemma_contains_singleton_source (element p) (v y);
           P.lemma_contains_singleton_source (element q) (v y);
           lemma_equal_sequence v element integer boolean a y;
           lemma_equal_sequence v element integer boolean b y;
           lemma_binary v element integer boolean (C.equal a y) (C.equal b y)
         | _ -> ())
       else (
         lemma_predicate v element integer boolean a y;
         lemma_predicate v element integer boolean b y;
         lemma_binary v element integer boolean (contains a y) (contains b y))
     | S.Concat [a; b], S.Concat [c; d] ->
       (match concat_pair b with
        | Some (f, g) ->
          lemma_pair v element integer boolean x a b;
          lemma_pair v element integer boolean y c d;
          lemma_pair v element integer boolean b f g;
          P.lemma_contains_front_pair (v a) (v f) (v g);
          lemma_truth v element integer boolean true
        | _ -> ())
     | _ -> ())
  | C.Prefix x y ->
    (match concat_pair x with
     | Some (a, b) ->
       lemma_pair v element integer boolean x a b;
       if a = y then (
         P.lemma_prefix_exhausted (v a) (v b);
         lemma_empty v element integer boolean (get_sort b);
         lemma_equal_sequence v element integer boolean b (S.empty_expr (get_sort b)))
       else (match concat_pair y with
         | Some (c, d) ->
           lemma_pair v element integer boolean y c d;
           if a = c then (
             P.lemma_prefix_common (v a) (v b) (v d);
             lemma_predicate v element integer boolean b d)
           else if is_unit a && is_unit c then (
             match S.view a, S.view c with
             | S.Unit h, S.Unit k ->
               lemma_unit v element integer boolean a h;
               lemma_unit v element integer boolean c k;
               lemma_equal_sequence v element integer boolean a c;
               if b = d then (
                 Q.lemma_semantic_prefix (v b) (v b);
                 W.lemma_prefix_reflexive (v b))
               else (match concat_pair d with
                 | Some (f, g) ->
                   if b = f then (
                     lemma_pair v element integer boolean d f g;
                     P.lemma_prefix_append (v b) (v g))
                   else (
                     lemma_predicate v element integer boolean b d;
                     lemma_binary v element integer boolean (C.equal a c) (prefix b d))
                 | _ ->
                   lemma_predicate v element integer boolean b d;
                   lemma_binary v element integer boolean (C.equal a c) (prefix b d))
             | _ -> ())
           else ()
         | _ -> ())
     | _ -> ())
  | C.Suffix x y ->
    (match concat_pair x, concat_pair y with
     | Some (a, b), Some (c, d) ->
       lemma_pair v element integer boolean x a b;
       lemma_pair v element integer boolean y c d;
       P.lemma_suffix_common (v a) (v c) (v b);
       lemma_predicate v element integer boolean a c
     | _ -> ())
  | _ -> ()

let lemma_rewrite (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v element integer boolean /\ rewrite e == Some out)
          (ensures boolean e == boolean out) =
  match C.rewrite_boolean e with
  | Some _ -> C.lemma_rewrite_boolean v element integer boolean e out
  | None ->
    (match logic_view e with
     | ElementEqual x y ->
       lemma_equal_element v element integer boolean x y;
       lemma_truth v element integer boolean true
     | _ -> lemma_rewrite_predicate v element integer boolean e out)

let rec lemma_normalize (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (e:expr)
  : Lemma (requires model v element integer boolean)
          (ensures boolean e == boolean (normalize fuel e)) =
  if fuel = 0 then () else
  match rewrite e with
  | None -> ()
  | Some out ->
    lemma_rewrite v element integer boolean e out;
    lemma_normalize v element integer boolean (fuel - 1) out

let lemma_check_predicate (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v element integer boolean /\ check x y)
          (ensures boolean x == boolean y) =
  lemma_normalize v element integer boolean 8 x;
  lemma_normalize v element integer boolean 8 y

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (v:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (project:(s:sort -> V.value base sigma s -> GTot bool)) (x y:expr)
  : Lemma (requires model v element integer boolean /\ check x y /\
      (forall e. D.scoped [] e /\ get_sort e == bool_sort ==>
        boolean e == C.typed_boolean sigma i rho project e) /\
      (forall (s:sort) (u w:V.value base sigma s).
        s == bool_sort /\ project s u == project s w ==> u == w))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y) =
  lemma_check_predicate v element integer boolean x y
