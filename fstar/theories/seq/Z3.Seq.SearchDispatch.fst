module Z3.Seq.SearchDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module J = Z3.Seq.Search
module Q = Z3.Seq.Semantics
module V = Z3.Datatype.Value

let rec lemma_length (#a:Type) (element:expr -> GTot a) (xs:list expr)
  : Lemma (Q.len (G.denote element xs) == Q.len xs) =
  match xs with [] -> () | _ :: rest -> lemma_length element rest

let rec lemma_prefix (#a:eqtype) (element:expr -> GTot a) (xs ys:list expr)
  : Lemma (requires alphabet element /\ word xs /\ word ys)
          (ensures Q.semantic_prefix (G.denote element xs) (G.denote element ys) ==
                   Q.is_prefix xs ys) =
  match xs, ys with
  | x :: rest, y :: tail ->
    assert (element x == element y <==> x == y);
    lemma_prefix element rest tail
  | _, _ -> ()

let rec lemma_search (#a:eqtype) (element:expr -> GTot a) (xs ys:list expr)
  : Lemma (requires alphabet element /\ word xs /\ word ys)
          (ensures J.semantic_first (G.denote element xs) (G.denote element ys) == J.first xs ys /\
                   J.semantic_last (G.denote element xs) (G.denote element ys) == J.last xs ys) =
  lemma_prefix element ys xs;
  match xs with [] -> () | _ :: rest -> lemma_search element rest ys

let rec lemma_drop (#a:Type) (element:expr -> GTot a) (xs:list expr) (n:nat)
  : Lemma (G.denote element (Q.drop xs n) == Q.drop (G.denote element xs) n /\
           (word xs ==> word (Q.drop xs n))) =
  match xs with [] -> () | _ :: rest -> if n > 0 then lemma_drop element rest (n - 1)

let lemma_index (#a:eqtype) (element:expr -> GTot a) (xs ys:list expr) (n:int)
  : Lemma (requires alphabet element /\ word xs /\ word ys)
          (ensures J.semantic_index (G.denote element xs) (G.denote element ys) n ==
                   J.index xs ys n) =
  lemma_length element xs;
  if n >= 0 && n <= Q.len xs then (
    lemma_drop element xs n;
    lemma_search element (Q.drop xs n) ys)

let lemma_numeral (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e:expr) (n:int)
  : Lemma (requires model v element integer boolean /\ S.number e == Some n)
          (ensures integer e == n) =
  assert (integer e == C.integer_meaning v integer e)

let lemma_past_extract (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x i:expr) (n:int)
  : Lemma (requires model v element integer boolean /\ past_extract x i /\ S.number i == Some n)
          (ensures n > Q.len (v x)) =
  match S.view x with
  | S.Extract z p k ->
    assert (v x == S.meaning (S.view x) v element integer);
    (match S.number k with
     | Some m ->
       lemma_numeral v element integer boolean k m;
       J.lemma_extract_bound (v z) (integer p) m
     | _ -> ())
  | _ -> ()

let lemma_ground (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr) (xs ys:list expr)
  : Lemma (requires model v element integer boolean /\
             G.evaluate 16 x == Some xs /\ G.evaluate 16 y == Some ys)
          (ensures v x == G.denote element xs /\ v y == G.denote element ys /\
                   Q.len (v x) == Q.len xs /\ Q.len (v y) == Q.len ys) =
  G.lemma_evaluate v element integer boolean 16 x xs;
  G.lemma_evaluate v element integer boolean 16 y ys;
  lemma_length element xs;
  lemma_length element ys

let lemma_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e:expr) (n:int) =
  assert (integer e == meaning v integer e);
  match view e with
  | Index x y i ->
    (match S.number i with
     | Some k ->
       lemma_numeral v element integer boolean i k;
       if k < 0 then ()
       else if past_extract x i then (
         lemma_past_extract v element integer boolean x i k;
         J.lemma_index_past (v x) (v y) k)
       else if x = y then J.lemma_index_self (v x) k
       else if k = 0 && S.view y = S.Empty then (
         assert (v y == S.meaning (S.view y) v element integer);
         J.lemma_index_empty (v x))
       else (match G.evaluate 16 x, G.evaluate 16 y with
         | Some xs, Some ys ->
           lemma_ground v element integer boolean x y xs ys;
           if Q.len xs < Q.len ys then J.lemma_index_short (v x) (v y) k
           else lemma_index element xs ys k
         | _ -> ())
     | _ -> ())
  | Last x y ->
    if x = y then J.lemma_last_self (v x)
    else (match G.evaluate 16 x, G.evaluate 16 y with
      | Some xs, Some ys ->
        lemma_ground v element integer boolean x y xs ys;
        if Q.len xs < Q.len ys then J.lemma_short (v x) (v y)
        else lemma_search element xs ys
      | _ -> ())
  | _ -> lemma_numeral v element integer boolean e n

let lemma_normalize (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e:expr)
  : Lemma (requires model v element integer boolean)
          (ensures integer e == integer (normalize e)) =
  assert (integer e == meaning v integer e);
  match view e with
  | Index x y i ->
    assert (view (index x y i) == Index x y i);
    assert (integer (index x y i) == meaning v integer (index x y i))
  | _ -> ()

let lemma_length_target (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr)
  : Lemma (requires model v element integer boolean /\ length_target x y)
          (ensures integer x == integer y) =
  match view x with
  | Last s t ->
    assert (v t == S.meaning (S.view t) v element integer);
    assert (integer x == meaning v integer x);
    assert (integer y == C.integer_meaning v integer y);
    J.lemma_last_empty (v s)
  | _ -> ()

let lemma_check_values (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr) =
  if normalize x = normalize y then (
    lemma_normalize v element integer boolean x;
    lemma_normalize v element integer boolean y)
  else if length_target x y then lemma_length_target v element integer boolean x y
  else if length_target y x then lemma_length_target v element integer boolean y x
  else match value x with
    | Some n ->
      lemma_value v element integer boolean x n;
      lemma_value v element integer boolean y n
    | _ -> ()

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (project:(s:sort -> V.value base sigma s -> GTot int)) (x y:expr) =
  lemma_check_values sequence element integer boolean x y
