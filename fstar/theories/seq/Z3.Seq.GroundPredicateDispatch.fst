module Z3.Seq.GroundPredicateDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module H = Z3.Seq.SearchDispatch
module Q = Z3.Seq.Semantics
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let rec lemma_length (#a:Type) (element:expr -> GTot a) (xs:list expr)
  : Lemma (Q.len (G.denote element xs) == Q.len xs) =
  match xs with [] -> () | _ :: rest -> lemma_length element rest

let rec lemma_equal (#a:eqtype) (element:expr -> GTot a) (xs ys:list expr)
  : Lemma (requires H.alphabet element /\ H.word xs /\ H.word ys)
          (ensures (G.denote element xs = G.denote element ys) == (xs = ys)) =
  match xs, ys with
  | x :: rest, y :: tail ->
    assert (element x == element y <==> x == y);
    lemma_equal element rest tail
  | _, _ -> ()

let rec lemma_prefix (#a:eqtype) (element:expr -> GTot a) (xs ys:list expr)
  : Lemma (requires H.alphabet element /\ H.word xs /\ H.word ys)
          (ensures Q.semantic_prefix (G.denote element xs) (G.denote element ys) ==
                   Q.is_prefix xs ys) =
  match xs, ys with
  | x :: rest, y :: tail ->
    assert (element x == element y <==> x == y);
    lemma_prefix element rest tail
  | _, _ -> ()

let rec lemma_contains (#a:eqtype) (element:expr -> GTot a) (xs ys:list expr)
  : Lemma (requires H.alphabet element /\ H.word xs /\ H.word ys)
          (ensures Q.semantic_contains (G.denote element xs) (G.denote element ys) ==
                   Q.contains xs ys) =
  lemma_prefix element ys xs;
  match xs with [] -> () | _ :: rest -> lemma_contains element rest ys

let lemma_ground (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (op:operation) (x y:expr) (b:bool) =
  match G.evaluate 16 x, G.evaluate 16 y with
  | Some xs, Some ys ->
    G.lemma_evaluate v element integer boolean 16 x xs;
    G.lemma_evaluate v element integer boolean 16 y ys;
    if op = Equality && Q.len xs <> Q.len ys then (
      lemma_length element xs;
      lemma_length element ys)
    else (match op with
      | Equality -> lemma_equal element xs ys
      | Contains -> lemma_contains element xs ys
      | Prefix -> lemma_prefix element xs ys)
  | _ -> ()

let rec lemma_prefix_extend (#a:Type) (p s t:list a)
  : Lemma (requires Q.semantic_prefix p s)
          (ensures Q.semantic_prefix p (Q.concat s t)) =
  match p, s with
  | _ :: ps, _ :: ss -> lemma_prefix_extend ps ss t
  | _, _ -> ()

let rec lemma_contains_extend (#a:Type) (s t p:list a)
  : Lemma (requires Q.semantic_contains s p \/ Q.semantic_contains t p)
          (ensures Q.semantic_contains (Q.concat s t) p) =
  match s with
  | [] -> ()
  | _ :: rest ->
    if Q.semantic_prefix p s then lemma_prefix_extend p s t
    else lemma_contains_extend rest t p

let rec lemma_chunks (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (ys:list expr) (xs:list expr)
  : Lemma (requires model v element integer boolean /\ H.word ys /\
             L.existsb (chunk ys) xs)
          (ensures Q.semantic_contains (S.concat_values v xs) (G.denote element ys)) =
  match xs with
  | head :: rest ->
    if chunk ys head then (
      match G.evaluate 16 head with
      | Some zs ->
        G.lemma_evaluate v element integer boolean 16 head zs;
        lemma_contains element zs ys
      | _ -> ())
    else lemma_chunks v element integer boolean ys rest;
    lemma_contains_extend (v head) (S.concat_values v rest) (G.denote element ys)
  | _ -> ()

let lemma_contains_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr) (b:bool)
  : Lemma (requires model v element integer boolean /\ contains x y == Some b)
          (ensures Q.semantic_contains (v x) (v y) == b) =
  match ground Contains x y with
  | Some _ -> lemma_ground v element integer boolean Contains x y b
  | None ->
    (match S.view x, G.evaluate 16 y with
     | S.Concat xs, Some ys ->
       assert (v x == S.meaning (S.view x) v element integer);
       G.lemma_evaluate v element integer boolean 16 y ys;
       S.lemma_flatten v element integer 512 xs;
       lemma_chunks v element integer boolean ys (S.flatten 512 xs)
     | _ -> ())

let lemma_prefix_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr) (b:bool)
  : Lemma (requires model v element integer boolean /\ prefix x y == Some b)
          (ensures Q.semantic_prefix (v x) (v y) == b) =
  match ground Prefix x y with
  | Some _ -> lemma_ground v element integer boolean Prefix x y b
  | None ->
    (match G.evaluate 16 x, S.view y with
     | Some xs, S.Concat (head :: rest) ->
       (match G.evaluate 16 head with
        | Some ys ->
          assert (v y == S.meaning (S.view y) v element integer);
          G.lemma_evaluate v element integer boolean 16 x xs;
          G.lemma_evaluate v element integer boolean 16 head ys;
          lemma_prefix element xs ys;
          lemma_prefix_extend (v x) (v head) (S.concat_values v rest)
        | _ -> ())
     | _ -> ())

let lemma_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e:expr) (b:bool) =
  assert (boolean e == C.boolean_meaning v boolean e);
  match C.boolean_view e with
  | C.Equal x y -> lemma_ground v element integer boolean Equality x y b
  | C.Contains x y -> lemma_contains_value v element integer boolean x y b
  | C.Prefix x y -> lemma_prefix_value v element integer boolean x y b
  | _ -> ()

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (project:(s:sort -> V.value base sigma s -> GTot bool)) (x y:expr) =
  match value x with
  | Some b ->
    lemma_value sequence element integer boolean x b;
    lemma_value sequence element integer boolean y b
  | _ -> ()
