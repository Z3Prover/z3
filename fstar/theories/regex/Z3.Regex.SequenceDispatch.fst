module Z3.Regex.SequenceDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module M = Z3.Regex.MembershipDispatch
module N = Z3.Regex.GroundDispatch
module G = Z3.Seq.GroundDispatch
module C = Z3.Seq.ScalarDispatch
module Q = Z3.Seq.RewriteDispatch
module E = Z3.Seq.ElementDispatch
module B = Z3.Seq.BoundaryDispatch
module R = Z3.Regex.Semantics
module T = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites
module V = Z3.Datatype.Value

#push-options "--fuel 3 --ifuel 1 --z3rlimit 10"
private let rec lemma_literal_length (element:expr -> GTot int) (xs:list expr)
  : Lemma (T.len (G.denote element xs)==FStar.List.Tot.length xs) =
  match xs with [] -> () | _::rest -> lemma_literal_length element rest

private let lemma_xor_length (a b:nat) (p q:bool)
  : Lemma (requires a%2=(if p then 1 else 0) /\ b%2=(if q then 1 else 0))
    (ensures (a+b)%2=(if p<>q then 1 else 0)) = ()

private let rec lemma_parity (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (e:expr) (b:bool)
  : Lemma (requires G.model word element integer boolean /\ parity fuel e=Some b)
    (ensures T.len (word e)%2==(if b then 1 else 0)) (decreases %[fuel;0]) =
  match G.literal e with
  | Some xs ->
    G.lemma_evaluate word element integer boolean 16 e xs;
    lemma_literal_length element xs
  | None ->
    assert (word e==Q.meaning (Q.view e) word element integer);
    (match Q.view e with
     | Q.Concat xs -> lemma_parity_many word element integer boolean (fuel-1) xs b
     | _ -> ())
and lemma_parity_many (word:expr -> GTot (list int)) (element integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (fuel:nat) (xs:list expr) (b:bool)
  : Lemma (requires G.model word element integer boolean /\ parity_many fuel xs=Some b)
    (ensures T.len (Q.concat_values word xs)%2==(if b then 1 else 0))
    (decreases %[fuel;1;xs]) =
  match xs with
  | [] -> ()
  | x::rest ->
    W.lemma_len_concat (word x) (Q.concat_values word rest);
    (match rest with
     | y::tail ->
       if x=y then (
         W.lemma_len_concat (word y) (Q.concat_values word tail);
         lemma_parity_many word element integer boolean fuel tail b)
       else (match parity fuel x,parity_many fuel rest with
         | Some p,Some q ->
           assert (b=(p<>q));
           lemma_parity word element integer boolean fuel x p;
           lemma_parity_many word element integer boolean fuel rest q;
           lemma_xor_length (T.len (word x)) (T.len (Q.concat_values word rest)) p q
         | _,_ -> ())
     | [] ->
       lemma_parity word element integer boolean fuel x b)

private let rec lemma_even_power (base:list int) (n:nat) (w:list int)
  : Lemma (requires T.len base%2=0 /\ R.mem w (R.re_pow (R.re_to_re base) n))
    (ensures T.len w%2=0) (decreases n) =
  if n>0 then
    R.elim_concat (R.re_to_re base) (R.re_pow (R.re_to_re base) (n-1)) w (T.len w%2=0)
      (fun a b ->
        lemma_even_power base (n-1) b;
        W.lemma_len_concat a b)

private let lemma_odd_star (base w:list int)
  : Lemma (requires T.len base%2=0 /\ T.len w%2=1)
    (ensures not (R.mem w (R.re_star (R.re_to_re base)))) =
  let impossible (n:nat) : Lemma (not (R.mem w (R.re_pow (R.re_to_re base) n))) =
    FStar.Classical.move_requires (lemma_even_power base n) w
  in FStar.Classical.forall_intro impossible

private let lemma_odd_star_values word language element integer boolean predicate e
  : Lemma (requires N.model word language element integer boolean predicate /\ odd_star e)
    (ensures boolean e==false) =
  match M.view e with
  | M.Member x r ->
    assert (boolean e==true <==> R.mem (word x) (language r));
    assert (language r==S.meaning (S.view r) language);
    (match S.view r with
     | S.Star child ->
       (match M.singleton child with
        | Some base ->
          assert (language child==R.re_to_re (word base));
          lemma_parity word element integer boolean 16 x true;
          lemma_parity word element integer boolean 16 base false;
          lemma_odd_star (word base) (word x)
        | _ -> ())
     | _ -> ())
  | _ -> ()

let lemma_check_parity_values word language element integer boolean predicate x y =
  assert (boolean (C.truth false)==false);
  if odd_star x then lemma_odd_star_values word language element integer boolean predicate x
  else lemma_odd_star_values word language element integer boolean predicate y
#pop-options

#push-options "--z3rlimit 10"
let language_contains (p:list int) = R.re_concat R.re_full (R.re_concat (R.re_to_re p) R.re_full)
let lemma_prepend_member (x:int) (s p:list int)
  : Lemma (requires R.mem s (language_contains p))
    (ensures R.mem (x::s) (language_contains p)) =
  let step (before after:list int)
    : Lemma (requires s == T.concat before after /\
        R.mem before R.re_full /\ R.mem after (R.re_concat (R.re_to_re p) R.re_full))
      (ensures R.mem (x::s) (language_contains p)) =
    R.intro_concat R.re_full (R.re_concat (R.re_to_re p) R.re_full) (x::s) (x::before) after
  in R.elim_concat R.re_full (R.re_concat (R.re_to_re p) R.re_full) s
    (R.mem (x::s) (language_contains p)) step
let rec lemma_contains_member (s p:list int)
  : Lemma (requires T.semantic_contains s p) (ensures R.mem s (language_contains p))
    (decreases s) =
  if T.semantic_prefix p s then (
    T.lemma_semantic_prefix p s;
    W.lemma_prefix_extract_reconstruct p s;
    R.intro_concat (R.re_to_re p) R.re_full s p (T.drop s (T.len p));
    R.intro_concat R.re_full (R.re_concat (R.re_to_re p) R.re_full) s [] s)
  else match s with
    | [] -> ()
    | x::rest -> lemma_contains_member rest p; lemma_prepend_member x rest p
let rec lemma_contains_parts (before p after:list int)
  : Lemma (T.semantic_contains (T.concat before (T.concat p after)) p) (decreases before) =
  match before with
  | [] ->
    W.lemma_prefix_concat_intro p after;
    T.lemma_semantic_prefix p (T.concat p after)
  | _::rest -> lemma_contains_parts rest p after
let lemma_member_contains (s p:list int)
  : Lemma (requires R.mem s (language_contains p)) (ensures T.semantic_contains s p) =
  let outer (before after:list int)
    : Lemma (requires s == T.concat before after /\ R.mem before R.re_full /\
        R.mem after (R.re_concat (R.re_to_re p) R.re_full))
      (ensures T.semantic_contains s p) =
    let inner (needle tail:list int)
      : Lemma (requires after == T.concat needle tail /\
          R.mem needle (R.re_to_re p) /\ R.mem tail R.re_full)
        (ensures T.semantic_contains s p) =
      lemma_contains_parts before p tail
    in R.elim_concat (R.re_to_re p) R.re_full after (T.semantic_contains s p) inner
  in R.elim_concat R.re_full (R.re_concat (R.re_to_re p) R.re_full) s
    (T.semantic_contains s p) outer
let lemma_contains (s p:list int)
  : Lemma (T.semantic_contains s p <==> R.mem s (language_contains p)) =
  FStar.Classical.move_requires (lemma_contains_member s) p;
  FStar.Classical.move_requires (lemma_member_contains s) p
#pop-options

let lemma_models word language element integer boolean predicate internal_unknown external_unknown e
  : Lemma (requires model word language element integer boolean predicate internal_unknown external_unknown)
    (ensures language e == S.meaning (S.view e) language /\
      language e == H.meaning language boolean predicate e /\
      word e == Q.meaning (Q.view e) word element integer /\
      integer e == C.integer_meaning word integer e /\
      boolean e == C.boolean_meaning word boolean e /\
      boolean e == B.boolean_meaning integer boolean e /\
      boolean e == E.boolean_meaning integer boolean e /\
      element e == E.element_meaning word element integer boolean internal_unknown external_unknown e /\
      (boolean e == true <==> M.meaning word language boolean e)) = ()

let lemma_surrounded_shape (p:expr)
  : Lemma (requires get_sort p == G.string_sort)
    (ensures
      S.view (S.full_expr H.string_regex_sort) == S.Full /\
      M.singleton (M.to_re p) == Some p /\
      S.view (H.binary op_re_concat "re.++" (M.to_re p) (S.full_expr H.string_regex_sort)) ==
        S.Concat (M.to_re p) (S.full_expr H.string_regex_sort) /\
      S.view (surrounded p) ==
        S.Concat (S.full_expr H.string_regex_sort)
          (H.binary op_re_concat "re.++" (M.to_re p) (S.full_expr H.string_regex_sort))) =
  assert_norm (S.regex_sort H.string_regex_sort);
  assert_norm (S.view (S.full_expr H.string_regex_sort) == S.Full)
let lemma_surrounded_values word language element integer boolean predicate internal_unknown external_unknown p
  : Lemma (requires model word language element integer boolean predicate internal_unknown external_unknown /\
      get_sort p == G.string_sort)
    (ensures language (surrounded p) == language_contains (word p)) =
  lemma_surrounded_shape p;
  lemma_models word language element integer boolean predicate internal_unknown external_unknown
    (S.full_expr H.string_regex_sort);
  lemma_models word language element integer boolean predicate internal_unknown external_unknown
    (H.binary op_re_concat "re.++" (M.to_re p) (S.full_expr H.string_regex_sort));
  lemma_models word language element integer boolean predicate internal_unknown external_unknown (surrounded p)
let lemma_containment_shape (e out:expr)
  : Lemma (requires containment e == Some out)
    (ensures (match C.boolean_view e with
      | C.Contains x p ->
        get_sort x == G.string_sort /\ get_sort p == G.string_sort /\
        out == M.connective false [M.member x (surrounded p)]
      | _ -> False)) =
  match C.boolean_view e with C.Contains _ _ -> () | _ -> ()
let lemma_contains_value word element integer boolean e x p
  : Lemma (requires C.model word element integer boolean /\ C.boolean_view e == C.Contains x p)
    (ensures boolean e == T.semantic_contains (word x) (word p)) = ()
let lemma_member_value word language boolean x r
  : Lemma (requires M.model word language boolean /\
      get_sort x == G.string_sort /\ get_sort r == H.string_regex_sort)
    (ensures boolean (M.member x r) == true <==> R.mem (word x) (language r)) =
  assert (M.view (M.member x r) == M.Member x r)
let lemma_unary_or word language boolean e
  : Lemma (requires M.model word language boolean /\ get_sort e == bool_sort)
    (ensures boolean (M.connective false [e]) == boolean e) =
  assert (M.view (M.connective false [e]) == M.Connective false [e])
let lemma_containment word language element integer boolean predicate internal_unknown external_unknown e out
  : Lemma (requires model word language element integer boolean predicate internal_unknown external_unknown /\
      containment e == Some out)
    (ensures boolean e == boolean out) =
  lemma_containment_shape e out;
  match C.boolean_view e with
  | C.Contains x p ->
    lemma_contains_value word element integer boolean e x p;
    lemma_surrounded_values word language element integer boolean predicate internal_unknown external_unknown p;
    lemma_contains (word x) (word p);
    lemma_member_value word language boolean x (surrounded p);
    lemma_unary_or word language boolean (M.member x (surrounded p))
  | _ -> ()

let lemma_at_shape (x i:expr)
  : Lemma (requires get_sort x == G.string_sort /\ get_sort i == Q.int_sort)
    (ensures E.view (E.nth E.Interpreted x i) == Some (E.Interpreted, x, i) /\
      Q.view (unit (E.nth E.Interpreted x i)) == Q.Unit (E.nth E.Interpreted x i) /\
      E.boolean_view (E.compare true i (C.numeral 0)) == E.Ge i (C.numeral 0) /\
      B.boolean_view (B.relation B.Lt i (C.length x)) == B.Compare B.Lt i (C.length x) /\
      E.boolean_view (guard x i) ==
        E.And (E.compare true i (C.numeral 0)) (B.relation B.Lt i (C.length x)) /\
      H.view (at_result x i) == H.Conditional (guard x i)
        (M.to_re (unit (E.nth E.Interpreted x i))) (M.to_re (Q.empty_expr G.string_sort))) = ()
let lemma_primitive_boolean word language element integer boolean predicate internal_unknown external_unknown e
  : Lemma (requires model word language element integer boolean predicate internal_unknown external_unknown)
    (ensures boolean e == E.boolean_meaning integer boolean e /\
      boolean e == B.boolean_meaning integer boolean e) = ()
let lemma_primitive_integer word language element integer boolean predicate internal_unknown external_unknown e
  : Lemma (requires model word language element integer boolean predicate internal_unknown external_unknown)
    (ensures integer e == C.integer_meaning word integer e) = ()
let lemma_zero word language element integer boolean predicate internal_unknown external_unknown
  : Lemma (requires model word language element integer boolean predicate internal_unknown external_unknown)
    (ensures integer (C.numeral 0) == 0) =
  assert_norm (Q.number (C.numeral 0) == Some 0);
  lemma_primitive_integer word language element integer boolean predicate internal_unknown external_unknown (C.numeral 0)
let lemma_length_shape (x:expr)
  : Lemma (requires get_sort x == G.string_sort)
    (ensures Q.number (C.length x) == None /\ C.integer_view (C.length x) == C.Length x) = ()
let lemma_length word language element integer boolean predicate internal_unknown external_unknown x
  : Lemma (requires model word language element integer boolean predicate internal_unknown external_unknown /\
      get_sort x == G.string_sort)
    (ensures integer (C.length x) == T.len (word x)) =
  lemma_length_shape x;
  lemma_primitive_integer word language element integer boolean predicate internal_unknown external_unknown (C.length x)
let lemma_bounds_values (word:expr -> GTot (list int)) (integer:expr -> GTot int)
    (boolean:expr -> GTot bool) (x i:expr)
  : Lemma (requires get_sort x == G.string_sort /\ get_sort i == Q.int_sort /\
      integer (C.numeral 0) == 0 /\ integer (C.length x) == T.len (word x) /\
      boolean (E.compare true i (C.numeral 0)) ==
        E.boolean_meaning integer boolean (E.compare true i (C.numeral 0)) /\
      boolean (B.relation B.Lt i (C.length x)) ==
        B.boolean_meaning integer boolean (B.relation B.Lt i (C.length x)) /\
      boolean (guard x i) == E.boolean_meaning integer boolean (guard x i))
    (ensures boolean (guard x i) == (0 <= integer i && integer i < T.len (word x))) =
  lemma_at_shape x i
#push-options "--fuel 0 --ifuel 0"
let lemma_guard word language element integer boolean predicate internal_unknown external_unknown x i
  : Lemma (requires model word language element integer boolean predicate internal_unknown external_unknown /\
      get_sort x == G.string_sort /\ get_sort i == Q.int_sort)
    (ensures boolean (guard x i) == (0 <= integer i && integer i < T.len (word x))) =
  lemma_zero word language element integer boolean predicate internal_unknown external_unknown;
  lemma_length word language element integer boolean predicate internal_unknown external_unknown x;
  lemma_primitive_boolean word language element integer boolean predicate internal_unknown external_unknown
    (E.compare true i (C.numeral 0));
  lemma_primitive_boolean word language element integer boolean predicate internal_unknown external_unknown
    (B.relation B.Lt i (C.length x));
  lemma_primitive_boolean word language element integer boolean predicate internal_unknown external_unknown (guard x i);
  lemma_bounds_values word integer boolean x i
#pop-options
let lemma_at_word word element integer boolean internal_unknown external_unknown x i
  : Lemma (requires E.model word element integer boolean internal_unknown external_unknown /\
      get_sort x == G.string_sort /\ get_sort i == Q.int_sort)
    (ensures word (Q.at_expr G.string_sort x i) ==
      (if 0 <= integer i && integer i < T.len (word x)
       then word (unit (E.nth E.Interpreted x i)) else word (Q.empty_expr G.string_sort))) =
  let nth = E.nth E.Interpreted x i in
  let at = Q.at_expr G.string_sort x i in
  let one = unit nth in
  let empty = Q.empty_expr G.string_sort in
  lemma_at_shape x i;
  assert (Q.view at == Q.At x i);
  assert (word at == Q.meaning (Q.view at) word element integer);
  assert (word one == Q.meaning (Q.view one) word element integer);
  assert (word empty == Q.meaning (Q.view empty) word element integer);
  assert (element nth ==
    E.element_meaning word element integer boolean internal_unknown external_unknown nth);
  if 0 <= integer i && integer i < T.len (word x) then
    W.lemma_at_in_range (word x) (integer i)
  else W.lemma_at_oob (word x) (integer i)
let lemma_singleton word language boolean e s
  : Lemma (requires M.model word language boolean /\ M.singleton e == Some s)
    (ensures language e == R.re_to_re (word s)) = ()
let lemma_conditional language boolean predicate e c x y
  : Lemma (requires H.model language boolean predicate /\ H.view e == H.Conditional c x y)
    (ensures language e == (if boolean c then language x else language y)) = ()
let lemma_at_input_shape (s x i:expr)
  : Lemma (requires Q.view s == Q.At x i)
    (ensures get_sort s == get_sort x /\ s == Q.at_expr (get_sort x) x i) =
  match s with App _ [_;_] -> () | _ -> ()
let lemma_at_rewrite_shape (e out:expr)
  : Lemma (requires at_rewrite e == Some out)
    (ensures (match M.singleton e with
      | Some s ->
        (match Q.view s with
         | Q.At x i ->
           get_sort x == G.string_sort /\ get_sort i == Q.int_sort /\
           s == Q.at_expr G.string_sort x i /\ out == at_result x i /\
           M.singleton (M.to_re (unit (E.nth E.Interpreted x i))) ==
             Some (unit (E.nth E.Interpreted x i)) /\
           M.singleton (M.to_re (Q.empty_expr G.string_sort)) == Some (Q.empty_expr G.string_sort) /\
           H.view out == H.Conditional (guard x i)
             (M.to_re (unit (E.nth E.Interpreted x i))) (M.to_re (Q.empty_expr G.string_sort))
         | _ -> False)
      | _ -> False)) =
  match M.singleton e with
  | Some s -> (match Q.view s with
    | Q.At x i -> lemma_at_input_shape s x i; lemma_at_shape x i
    | _ -> ())
  | _ -> ()
let lemma_components word language element integer boolean predicate internal_unknown external_unknown
  : Lemma (requires model word language element integer boolean predicate internal_unknown external_unknown)
    (ensures E.model word element integer boolean internal_unknown external_unknown /\
      M.model word language boolean /\ H.model language boolean predicate) = ()
let lemma_language_equal (x y:R.lang int)
  : Lemma (requires x == y) (ensures R.equiv x y) = ()
#push-options "--fuel 0 --ifuel 0"
let lemma_at word language element integer boolean predicate internal_unknown external_unknown e out
  : Lemma (requires model word language element integer boolean predicate internal_unknown external_unknown /\
      at_rewrite e == Some out)
    (ensures R.equiv (language e) (language out)) =
  lemma_components word language element integer boolean predicate internal_unknown external_unknown;
  lemma_at_rewrite_shape e out;
  match M.singleton e with
  | Some s ->
    (match Q.view s with
     | Q.At x i ->
       let one = unit (E.nth E.Interpreted x i) in
       let empty = Q.empty_expr G.string_sort in
       lemma_at_word word element integer boolean internal_unknown external_unknown x i;
       lemma_guard word language element integer boolean predicate internal_unknown external_unknown x i;
       lemma_singleton word language boolean e s;
       lemma_singleton word language boolean (M.to_re one) one;
       lemma_singleton word language boolean (M.to_re empty) empty;
       lemma_conditional language boolean predicate out (guard x i) (M.to_re one) (M.to_re empty);
       lemma_language_equal (language e) (language out)
     | _ -> ())
  | _ -> ()
#pop-options
let lemma_directed word language element integer boolean predicate internal_unknown external_unknown x y
  : Lemma (requires model word language element integer boolean predicate internal_unknown external_unknown /\
      directed x y)
    (ensures (get_sort x == bool_sort ==> boolean x == boolean y) /\
      (get_sort x == H.string_regex_sort ==> R.equiv (language x) (language y))) =
  if get_sort x = bool_sort then
    lemma_containment word language element integer boolean predicate internal_unknown external_unknown x y
  else lemma_at word language element integer boolean predicate internal_unknown external_unknown x y
let lemma_check_values word language element integer boolean predicate internal_unknown external_unknown x y =
  if directed x y then
    lemma_directed word language element integer boolean predicate internal_unknown external_unknown x y
  else lemma_directed word language element integer boolean predicate internal_unknown external_unknown y x
let lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang int)))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool)
    (internal_unknown external_unknown:sort -> list int -> int -> GTot int) (x y:expr) =
  lemma_check_values word (S.typed_language sigma i rho project) element integer boolean predicate
    internal_unknown external_unknown x y
