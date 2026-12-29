module Z3.Seq.GroundDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let rec lemma_denote_length (#a:Type) (element:expr -> GTot a) (xs:list expr)
  : Lemma (Q.len (denote element xs) == Q.len xs) =
  match xs with [] -> () | _ :: rest -> lemma_denote_length element rest

let rec lemma_denote_concat (#a:Type) (element:expr -> GTot a) (xs ys:list expr)
  : Lemma (denote element (Q.concat xs ys) ==
           Q.concat (denote element xs) (denote element ys)) =
  match xs with [] -> () | _ :: rest -> lemma_denote_concat element rest ys

let rec lemma_denote_extract_nat (#a:Type) (element:expr -> GTot a)
    (xs:list expr) (p n:nat)
  : Lemma (denote element (Q.extract_nat xs p n) ==
           Q.extract_nat (denote element xs) p n) =
  match xs with
  | [] -> ()
  | _ :: rest ->
    if p > 0 then lemma_denote_extract_nat element rest (p - 1) n
    else if n > 0 then lemma_denote_extract_nat element rest 0 (n - 1)

let lemma_denote_extract (#a:Type) (element:expr -> GTot a) (xs:list expr) (p n:int)
  : Lemma (denote element (Q.extract xs p n) == Q.extract (denote element xs) p n) =
  if p >= 0 && n > 0 then lemma_denote_extract_nat element xs p n

let lemma_at_extract_one (#a:eqtype) (xs:Q.seq a) (p:int)
  : Lemma (Q.at xs p == Q.extract xs p 1) =
  if p >= 0 && p < Q.len xs then W.lemma_extract_len1_is_at xs p
  else (
    W.lemma_at_oob xs p;
    if p < 0 then W.lemma_extract_neg_or_nonpos_len xs p 1
    else W.lemma_extract_pos_ge_len xs p 1)

let lemma_denote_at (#a:eqtype) (element:expr -> GTot a) (xs:list expr) (p:int)
  : Lemma (denote element (Q.at xs p) == Q.at (denote element xs) p) =
  lemma_at_extract_one xs p;
  lemma_at_extract_one (denote element xs) p;
  lemma_denote_extract element xs p 1

let rec lemma_denote_power_nat (#a:Type) (element:expr -> GTot a) (xs:list expr) (n:nat)
  : Lemma (denote element (Q.power_nat xs n) == Q.power_nat (denote element xs) n) =
  if n > 0 then (
    lemma_denote_power_nat element xs (n - 1);
    lemma_denote_concat element xs (Q.power_nat xs (n - 1)))

let lemma_denote_power (#a:Type) (element:expr -> GTot a) (xs:list expr) (n:int)
  : Lemma (denote element (Q.power xs n) == Q.power (denote element xs) n) =
  if n > 0 then lemma_denote_power_nat element xs n

let rec lemma_empty_power (#a:Type) (n:nat)
  : Lemma (Q.power_nat #a [] n == []) =
  if n > 0 then lemma_empty_power #a (n - 1)

let rec lemma_evaluate (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (e:expr) (xs:list expr)
  : Lemma (requires model v element integer boolean /\ evaluate fuel e == Some xs)
          (ensures v e == denote element xs)
          (decreases %[fuel; 0]) =
  assert (fuel > 0);
  match literal e with
  | Some _ -> ()
  | None ->
    assert (v e == S.meaning (S.view e) v element integer);
    (match S.view e with
     | S.Concat es ->
       lemma_evaluate_many v element integer boolean (fuel - 1) es xs
     | S.Extract x i n ->
       assert (integer i == C.integer_meaning v integer i);
       assert (integer n == C.integer_meaning v integer n);
       (match evaluate (fuel - 1) x, S.number i, S.number n with
        | Some ys, Some p, Some k ->
          lemma_evaluate v element integer boolean (fuel - 1) x ys;
          lemma_denote_extract element ys p k
        | _ -> ())
     | S.At x i ->
       assert (integer i == C.integer_meaning v integer i);
       (match evaluate (fuel - 1) x, S.number i with
        | Some ys, Some p ->
          lemma_evaluate v element integer boolean (fuel - 1) x ys;
          lemma_denote_at element ys p
        | _ -> ())
     | S.Power x n ->
       assert (integer n == C.integer_meaning v integer n);
       (match evaluate (fuel - 1) x, S.number n with
        | Some ys, Some k ->
          lemma_evaluate v element integer boolean (fuel - 1) x ys;
          if k > 0 && ys = [] then lemma_empty_power #a k;
          lemma_denote_power element ys k
        | _ -> ())
     | _ -> ())
and lemma_evaluate_many (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (es:list expr) (xs:list expr)
  : Lemma (requires model v element integer boolean /\ evaluate_many fuel es == Some xs)
          (ensures S.concat_values v es == denote element xs)
          (decreases %[fuel; 1; es]) =
  match es with
  | [] -> ()
  | h :: t ->
    (match evaluate fuel h, evaluate_many fuel t with
     | Some hs, Some ts ->
       lemma_evaluate v element integer boolean fuel h hs;
       lemma_evaluate_many v element integer boolean fuel t ts;
       lemma_denote_concat element hs ts
     | _ -> ())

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
       (match evaluate 16 x with
        | Some xs ->
          lemma_evaluate v element integer boolean 16 x xs;
          lemma_denote_length element xs
        | _ -> ())
     | _ -> ())

let lemma_check_values (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr) =
  if S.sequence_sort (get_sort x) then
    match evaluate 16 x with
    | Some xs ->
      lemma_evaluate v element integer boolean 16 x xs;
      lemma_evaluate v element integer boolean 16 y xs
    | _ -> ()
  else match integer_value x with
    | Some n ->
      lemma_integer_value v element integer boolean x n;
      lemma_integer_value v element integer boolean y n
    | _ -> ()

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (Q.seq a)))
    (integer_project:(s:sort -> V.value base sigma s -> GTot int))
    (element:expr -> GTot a) (boolean:expr -> GTot bool) (x y:expr) =
  lemma_check_values (S.typed_sequence sigma i rho sequence_project) element
    (C.typed_integer sigma i rho integer_project) boolean x y
