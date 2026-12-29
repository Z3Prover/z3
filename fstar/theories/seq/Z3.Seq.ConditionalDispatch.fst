module Z3.Seq.ConditionalDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites
module V = Z3.Datatype.Value

let lemma_conditional (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e condition x y:expr) =
  assert (v e == sequence_meaning v boolean e)

let rec lemma_denote_length (#a:Type) (element:expr -> GTot a) (xs:list expr)
  : Lemma (Q.len (G.denote element xs) == Q.len xs) (decreases xs) =
  match xs with [] -> () | _ :: rest -> lemma_denote_length element rest

let rec lemma_exact_length (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (e:expr) (n:nat)
  : Lemma (requires model v element integer boolean /\ exact_length fuel e == Some n)
          (ensures Q.len (v e) == n) (decreases fuel) =
  match G.evaluate 16 e with
  | Some xs ->
    G.lemma_evaluate v element integer boolean 16 e xs;
    lemma_denote_length element xs
  | None ->
    (match conditional e with
     | Some (condition, x, y) ->
       lemma_conditional v element integer boolean e condition x y;
       (match exact_length (fuel - 1) x, exact_length (fuel - 1) y with
        | Some m, Some k ->
          lemma_exact_length v element integer boolean (fuel - 1) x m;
          lemma_exact_length v element integer boolean (fuel - 1) y k
        | _ -> ())
     | _ -> ())

let lemma_exhausted (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (x i:expr)
  : Lemma (requires model v element integer boolean /\ exhausted fuel x i)
          (ensures integer i < 0 \/ Q.len (v x) <= integer i) =
  assert (integer i == C.integer_meaning v integer i);
  match S.number i with
  | Some n ->
    if n >= 0 then (
      match exact_length fuel x with
      | Some k -> lemma_exact_length v element integer boolean fuel x k
      | _ -> ()
    )
  | _ -> ()

let rec lemma_constant (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (e:expr) (xs:list expr)
  : Lemma (requires model v element integer boolean /\ constant fuel e == Some xs)
          (ensures v e == G.denote element xs) (decreases fuel) =
  match G.evaluate 16 e with
  | Some ys -> G.lemma_evaluate v element integer boolean 16 e ys
  | None ->
    (match conditional e with
     | Some (condition, x, y) ->
       lemma_conditional v element integer boolean e condition x y;
       (match constant (fuel - 1) x, constant (fuel - 1) y with
        | Some ys, Some zs ->
          lemma_constant v element integer boolean (fuel - 1) x ys;
          lemma_constant v element integer boolean (fuel - 1) y zs
        | _ -> ())
     | _ ->
       assert (v e == S.meaning (S.view e) v element integer);
       (match S.view e with
        | S.Extract x i n ->
          lemma_exhausted v element integer boolean (fuel - 1) x i;
          if integer i < 0 then
            W.lemma_extract_neg_or_nonpos_len (v x) (integer i) (integer n)
          else W.lemma_extract_pos_ge_len (v x) (integer i) (integer n)
        | S.At x i ->
          lemma_exhausted v element integer boolean (fuel - 1) x i
        | _ -> ()))

let lemma_integer_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e:expr) (n:int)
  : Lemma (requires model v element integer boolean /\ integer_value e == Some n)
          (ensures integer e == n) =
  assert (integer e == C.integer_meaning v integer e);
  match S.number e with
  | Some _ -> ()
  | None ->
    (match C.integer_view e with
     | C.Length x ->
       (match exact_length 16 x with
        | Some k -> lemma_exact_length v element integer boolean 16 x k
        | _ -> ())
     | _ -> ())

let lemma_hoist_concat (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v element integer boolean /\ hoist_concat e == Some out)
          (ensures v e == v out) =
  match S.view e with
  | S.At head index ->
    (match conditional head with
     | Some (condition, x, y) ->
       let s = get_sort e in
       let left = S.at_expr s x index in
       let right = S.at_expr s y index in
       lemma_conditional v element integer boolean head condition x y;
       assert (conditional out == Some (condition, left, right));
       lemma_conditional v element integer boolean out condition left right;
       assert (v e == S.meaning (S.view e) v element integer);
       assert (v left == S.meaning (S.view left) v element integer);
       assert (v right == S.meaning (S.view right) v element integer)
     | _ -> ())
  | S.Concat [head; tail] ->
    (match conditional head with
     | Some (condition, x, y) ->
       let s = get_sort e in
       let left = S.concat_expr s [x; tail] in
       let right = S.concat_expr s [y; tail] in
       lemma_conditional v element integer boolean head condition x y;
       S.lemma_concat v element integer s [x; tail];
       S.lemma_concat v element integer s [y; tail];
       assert (conditional out == Some (condition, left, right));
       lemma_conditional v element integer boolean out condition left right;
       assert (v e == S.meaning (S.view e) v element integer)
     | _ -> ())
  | _ -> ()

let lemma_check_values (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr) =
  if S.sequence_sort (get_sort x) then
    if hoist_concat x = Some y then
      lemma_hoist_concat v element integer boolean x y
    else if hoist_concat y = Some x then
      lemma_hoist_concat v element integer boolean y x
    else
      match constant 16 x with
      | Some xs ->
        lemma_constant v element integer boolean 16 x xs;
        lemma_constant v element integer boolean 16 y xs
      | _ -> ()
  else match integer_value x with
    | Some n ->
      lemma_integer_value v element integer boolean x n;
      lemma_integer_value v element integer boolean y n
    | _ -> ()

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (integer:expr -> GTot int)
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (Q.seq a)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (element:expr -> GTot a) (boolean:expr -> GTot bool) (x y:expr) =
  lemma_check_values sequence element integer boolean x y
