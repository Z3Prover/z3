module Z3.Seq.EqualityDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module B = Z3.Seq.BoundaryDispatch
module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites
module P = Z3.Seq.PredicateLaws
module V = Z3.Datatype.Value
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

let rec lemma_word_append (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (xs ys:list piece)
  : Lemma (word v el (L.append xs ys) == Q.concat (word v el xs) (word v el ys)) =
  match xs with
  | [] -> ()
  | x::rest ->
    lemma_word_append v el rest ys;
    W.lemma_concat_assoc (value v el x) (word v el rest) (word v el ys)

let rec lemma_elements (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (xs:list expr)
  : Lemma (word v el (elements xs) == G.denote el xs) =
  match xs with [] -> () | _::rest -> lemma_elements v el rest

let rec lemma_pieces (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (fuel:nat) (e:expr)
  : Lemma (requires model v el integer boolean)
          (ensures word v el (pieces fuel e) == v e)
          (decreases %[fuel; 0]) =
  W.lemma_concat_empty_r (v e);
  if fuel > 0 then
    match G.literal e with
    | Some xs -> lemma_elements v el xs
    | None ->
      assert (v e == S.meaning (S.view e) v el integer);
      (match S.view e with
       | S.Concat xs -> lemma_pieces_many v el integer boolean (fuel-1) xs
       | _ -> ())
and lemma_pieces_many (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (fuel:nat) (xs:list expr)
  : Lemma (requires model v el integer boolean)
          (ensures word v el (pieces_many fuel xs) == S.concat_values v xs)
          (decreases %[fuel; 1; xs]) =
  match xs with
  | [] -> ()
  | x::rest ->
    lemma_pieces v el integer boolean fuel x;
    lemma_pieces_many v el integer boolean fuel rest;
    lemma_word_append v el (pieces fuel x) (pieces_many fuel rest)

let rec lemma_left (#a:eqtype) (p xs ys:Q.seq a)
  : Lemma ((Q.concat p xs = Q.concat p ys) == (xs = ys)) =
  match p with [] -> () | _::rest -> lemma_left rest xs ys

let lemma_right (#a:eqtype) (p xs ys:Q.seq a)
  : Lemma ((Q.concat xs p = Q.concat ys p) == (xs = ys)) =
  W.lemma_reverse_concat xs p;
  W.lemma_reverse_concat ys p;
  W.lemma_reverse_reverse (Q.concat xs p);
  W.lemma_reverse_reverse (Q.concat ys p);
  W.lemma_reverse_reverse xs;
  W.lemma_reverse_reverse ys;
  lemma_left (Q.reverse p) (Q.reverse xs) (Q.reverse ys)

let rec lemma_strip (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (xs ys:list piece)
  : Lemma (let a,b = strip xs ys in
      (word v el xs = word v el ys) == (word v el a = word v el b) /\
      Q.semantic_prefix (word v el xs) (word v el ys) ==
        Q.semantic_prefix (word v el a) (word v el b))
          (decreases xs) =
  match xs,ys with
  | x::xt,y::yt ->
    if x = y then (
      lemma_left (value v el x) (word v el xt) (word v el yt);
      P.lemma_prefix_common (value v el x) (word v el xt) (word v el yt);
      lemma_strip v el xt yt)
  | _ -> ()

let rec lemma_strip_suffix (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (xs ys:list piece)
  : Lemma (let a,b = strip xs ys in
      (word v el (L.rev xs) = word v el (L.rev ys)) ==
        (word v el (L.rev a) = word v el (L.rev b)))
          (decreases xs) =
  match xs,ys with
  | x::xt,y::yt ->
    if x = y then (
      LP.rev_append [x] xt;
      LP.rev_append [y] yt;
      lemma_word_append v el (L.rev xt) [x];
      lemma_word_append v el (L.rev yt) [y];
      W.lemma_concat_empty_r (value v el x);
      lemma_right (value v el x) (word v el (L.rev xt)) (word v el (L.rev yt));
      lemma_strip_suffix v el xt yt)
  | _ -> ()

let lemma_trim (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (xs ys:list piece)
  : Lemma (let a,b = trim xs ys in
      (word v el xs = word v el ys) == (word v el a = word v el b)) =
  lemma_strip v el xs ys;
  let a,b = strip xs ys in
  LP.rev_involutive a;
  LP.rev_involutive b;
  lemma_strip_suffix v el (L.rev a) (L.rev b)

let lemma_both (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (boolean:expr -> GTot bool) (x y:condition)
  : Lemma (meaning v el boolean (both x y) ==
      (meaning v el boolean x && meaning v el boolean y)) =
  match x,y with
  | Truth _,_ | _,Truth _ -> ()
  | _ -> ()

let lemma_element_equal (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model v el integer boolean)
          (ensures meaning v el boolean (element_equal x y) == (el x = el y)) =
  if different x y then assert (el x <> el y)

let lemma_either (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (boolean:expr -> GTot bool) (x y:condition)
  : Lemma (meaning v el boolean (either x y) ==
      (meaning v el boolean x || meaning v el boolean y)) =
  match x,y with
  | Truth _,_ | _,Truth _ -> ()
  | _ -> ()

private let lemma_empty_length (#a:eqtype) (xs:list a)
  : Lemma ((Q.len xs=0) == (xs=[])) =
  match xs with [] -> () | _::_ -> ()

private let lemma_singleton_gap_values (#a:eqtype) (before after:list a) (x y:a)
  : Lemma (([x]=Q.concat before (y::after)) ==
      (before=[] && after=[] && x=y)) =
  W.lemma_len_concat before (y::after);
  lemma_empty_length before;
  lemma_empty_length after;
  if [x]=Q.concat before (y::after) then (
    assert (Q.len before=0 /\ Q.len after=0);
    assert (before=[] /\ after=[]))

private let lemma_singleton_gap (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (before after x y:expr)
  : Lemma (requires model v el integer boolean)
    (ensures meaning v el boolean (singleton_gap before after x y) ==
      (word v el [Element x] = word v el [Atom before;Element y;Atom after])) =
  W.lemma_concat_empty_r (v before);
  W.lemma_concat_empty_r (v after);
  lemma_singleton_gap_values (v before) (v after) (el x) (el y);
  lemma_element_equal v el integer boolean x y;
  lemma_both v el boolean (WordEqual [Atom after] []) (element_equal x y);
  lemma_both v el boolean (WordEqual [Atom before] [])
    (both (WordEqual [Atom after] []) (element_equal x y))

private let rec lemma_missing_element (#a:eqtype) (before after target:list a) (x:a)
  : Lemma (requires not (L.mem x target))
    (ensures Q.concat before (x::after) <> target)
    (decreases before) =
  match before,target with
  | _::rest,y::tail -> lemma_missing_element rest after tail x
  | _,_ -> ()

private let rec lemma_equal_length_split (#a:eqtype) (left rest right tail:list a)
  : Lemma (requires Q.len left=Q.len right)
    (ensures (Q.concat left rest=Q.concat right tail) ==
      (left=right && rest=tail))
    (decreases left) =
  match left,right with
  | _::xs,_::ys -> lemma_equal_length_split xs rest ys tail
  | _,_ -> ()

private let lemma_swapped_prefix (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (p q:piece) (rest tail:list piece)
  : Lemma ((word v el (p::q::rest)=word v el (q::p::tail)) ==
      (word v el [p;q]=word v el [q;p] && word v el rest=word v el tail)) =
  W.lemma_concat_empty_r (value v el p);
  W.lemma_concat_empty_r (value v el q);
  W.lemma_len_concat (value v el p) (value v el q);
  W.lemma_len_concat (value v el q) (value v el p);
  lemma_word_append v el [p;q] rest;
  lemma_word_append v el [q;p] tail;
  lemma_equal_length_split (word v el [p;q]) (word v el rest)
    (word v el [q;p]) (word v el tail)

let rec lemma_equality (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (xs ys:list piece)
  : Lemma (requires model v el integer boolean)
          (ensures meaning v el boolean (equality fuel xs ys) == (word v el xs = word v el ys)) =
  if fuel > 0 then (
    lemma_trim v el xs ys;
    let a,b = trim xs ys in
    match a,b with
    | Element x::xt,Element y::yt ->
      lemma_element_equal v el integer boolean x y;
      if element_equal x y <> Truth false then (
        lemma_equality v el integer boolean (fuel-1) xt yt;
        lemma_both v el boolean (element_equal x y) (equality (fuel-1) xt yt))
    | [Element x],[Atom before;Element y;Atom after]
    | [Atom before;Element y;Atom after],[Element x] ->
      lemma_singleton_gap v el integer boolean before after x y
    | [Atom before;Element x;Atom after],[Element y;Element z]
    | [Element y;Element z],[Atom before;Element x;Atom after] ->
      if different x y && different x z then (
        assert (el x<>el y /\ el x<>el z);
        W.lemma_concat_empty_r (v after);
        lemma_missing_element (v before) (v after) [el y;el z] (el x))
    | p::q::rest,r::s::tail ->
      if p=s && q=r then (
        lemma_equality v el integer boolean (fuel-1) rest tail;
        lemma_swapped_prefix v el p q rest tail;
        lemma_both v el boolean (WordEqual [p;q] [r;s]) (equality (fuel-1) rest tail))
    | _ -> ())

let rec lemma_prefix (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (xs ys:list piece)
  : Lemma (requires model v el integer boolean)
          (ensures meaning v el boolean (prefix fuel xs ys) ==
            Q.semantic_prefix (word v el xs) (word v el ys)) =
  if fuel > 0 then (
    lemma_strip v el xs ys;
    let a,b = strip xs ys in
    match a,b with
    | [],_ -> ()
    | _,[] ->
      Q.lemma_semantic_prefix (word v el a) [];
      W.lemma_prefix_of_empty (word v el a);
      lemma_equality v el integer boolean fuel a []
    | Element x::xt,Element y::yt ->
      lemma_element_equal v el integer boolean x y;
      if element_equal x y <> Truth false then (
        lemma_prefix v el integer boolean (fuel-1) xt yt;
        lemma_both v el boolean (element_equal x y) (prefix (fuel-1) xt yt))
    | _ -> ())

#push-options "--z3rlimit 10"
private let rec lemma_prune (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (xs:list piece) (needle:expr)
  : Lemma (requires model v el integer boolean)
          (ensures Q.semantic_contains (word v el (prune xs needle)) [el needle] ==
                   Q.semantic_contains (word v el xs) [el needle]) =
  match xs with
  | [] -> ()
  | p::rest ->
    lemma_prune v el integer boolean rest needle;
    P.lemma_contains_singleton_concat (value v el p) (word v el rest) (el needle);
    P.lemma_contains_singleton_concat (value v el p)
      (word v el (prune rest needle)) (el needle);
    (match p with
     | Element x -> if different x needle then assert (el x <> el needle)
     | _ -> ())

private let lemma_member (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (xs:list piece) (needle:expr)
  : Lemma (requires model v el integer boolean)
          (ensures meaning v el boolean (member xs needle) ==
                   Q.semantic_contains (word v el xs) [el needle]) =
  lemma_prune v el integer boolean xs needle

private let rec lemma_missing_head (#a:eqtype) (xs:list a) (head:a) (tail:list a)
  : Lemma (requires not (Q.semantic_contains xs [head]))
          (ensures not (Q.semantic_contains xs (head::tail))) =
  match xs with
  | [] -> ()
  | _::rest -> lemma_missing_head rest head tail

private let rec lemma_contains_parts (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (xs ys:list piece)
  : Lemma (requires model v el integer boolean)
    (ensures meaning v el boolean (contains_parts fuel xs ys) ==
      Q.semantic_contains (word v el xs) (word v el ys)) =
  if fuel > 0 then
    match xs with
    | [] ->
      lemma_equality v el integer boolean 32 ys [];
      Q.lemma_semantic_contains [] (word v el ys);
      W.lemma_contains_empty_haystack (word v el ys)
    | Element _::rest ->
      lemma_prefix v el integer boolean 32 ys xs;
      lemma_contains_parts v el integer boolean (fuel-1) rest ys;
      lemma_either v el boolean (prefix 32 ys xs) (contains_parts (fuel-1) rest ys)
    | _ -> ()

private let lemma_contains_condition (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (xs ys:list piece) (e:expr)
  : Lemma (requires model v el integer boolean /\
      boolean e == Q.semantic_contains (word v el xs) (word v el ys))
    (ensures meaning v el boolean (contains_condition xs ys e) == boolean e) =
  match ys with
  | [] -> Q.lemma_semantic_contains (word v el xs) []; W.lemma_contains_empty_needle (word v el xs)
  | Element needle::rest ->
    lemma_member v el integer boolean xs needle;
    if rest <> [] && member xs needle = Truth false then
      lemma_missing_head (word v el xs) (el needle) (word v el rest)
  | _ -> lemma_contains_parts v el integer boolean 32 xs ys

let rec lemma_contains (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (xs ys:list expr) (out:bool)
  : Lemma (requires model v el integer boolean /\ contains fuel xs ys == Some out)
          (ensures Q.semantic_contains (G.denote el xs) (G.denote el ys) == out) =
  if fuel > 0 then (
    lemma_prefix v el integer boolean 32 (elements ys) (elements xs);
    lemma_elements v el ys;
    lemma_elements v el xs;
    match prefix 32 (elements ys) (elements xs) with
    | Truth false ->
      (match xs with
       | [] -> ()
      | _::rest -> lemma_contains v el integer boolean (fuel-1) rest ys out)
    | _ -> ())
#pop-options

let rec lemma_normalize (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (fuel:nat) (e:expr)
  : Lemma (requires model v el integer boolean)
          (ensures meaning v el boolean (normalize fuel e) == boolean e)
          (decreases %[fuel; 0]) =
  if fuel > 0 then (
    assert (boolean e == C.boolean_meaning v boolean e);
    match C.boolean_view e with
    | C.Constant _ -> ()
    | C.Equal x y ->
      lemma_pieces v el integer boolean 32 x;
      lemma_pieces v el integer boolean 32 y;
      lemma_equality v el integer boolean 32 (pieces 32 x) (pieces 32 y)
    | C.Prefix x y ->
      lemma_pieces v el integer boolean 32 x;
      lemma_pieces v el integer boolean 32 y;
      lemma_prefix v el integer boolean 32 (pieces 32 x) (pieces 32 y)
    | C.Contains x y ->
      (match G.evaluate 16 x, G.evaluate 16 y with
       | Some xs,Some ys ->
         (match contains 512 xs ys with
          | Some out ->
            G.lemma_evaluate v el integer boolean 16 x xs;
            G.lemma_evaluate v el integer boolean 16 y ys;
            lemma_contains v el integer boolean 512 xs ys out
          | _ -> ())
       | _ ->
         lemma_pieces v el integer boolean 32 x;
         lemma_pieces v el integer boolean 32 y;
         lemma_contains_condition v el integer boolean (pieces 32 x) (pieces 32 y) e)
    | _ ->
      (match element_equality e with
       | Some (x,y) -> lemma_element_equal v el integer boolean x y
       | None ->
         assert (boolean e == B.boolean_meaning integer boolean e);
         (match B.boolean_view e with
          | B.Junction true xs -> lemma_normalize_many v el integer boolean (fuel-1) xs
          | B.Junction false xs -> lemma_normalize_any v el integer boolean (fuel-1) xs
          | _ -> ())))
and lemma_normalize_many (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (fuel:nat) (xs:list expr)
  : Lemma (requires model v el integer boolean)
          (ensures meaning v el boolean (normalize_many fuel xs) == B.all_values boolean xs)
          (decreases %[fuel; 1; xs]) =
  match xs with
  | [] -> ()
  | x::rest ->
    lemma_normalize v el integer boolean fuel x;
    if normalize fuel x <> Truth false then (
      lemma_normalize_many v el integer boolean fuel rest;
      lemma_both v el boolean (normalize fuel x) (normalize_many fuel rest))
and lemma_normalize_any (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (fuel:nat) (xs:list expr)
  : Lemma (requires model v el integer boolean)
          (ensures meaning v el boolean (normalize_any fuel xs) == B.any_values boolean xs)
          (decreases %[fuel; 1; xs]) =
  match xs with
  | [] -> ()
  | x::rest ->
    lemma_normalize v el integer boolean fuel x;
    if normalize fuel x <> Truth true then (
      lemma_normalize_any v el integer boolean fuel rest;
      lemma_either v el boolean (normalize fuel x) (normalize_any fuel rest))

let rec lemma_same (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (boolean:expr -> GTot bool) (x y:condition)
  : Lemma (requires same x y)
          (ensures meaning v el boolean x == meaning v el boolean y)
          (decreases x) =
  match x,y with
  | Both a b,Both c d -> lemma_same v el boolean a c; lemma_same v el boolean b d
  | Either a b,Either c d -> lemma_same v el boolean a c; lemma_same v el boolean b d
  | _ -> ()

let lemma_check_values (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr) =
  lemma_normalize v el integer boolean 16 x;
  lemma_normalize v el integer boolean 16 y;
  lemma_same v el boolean (normalize 16 x) (normalize 16 y)

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (project:(s:sort -> V.value base sigma s -> GTot bool)) (x y:expr) =
  lemma_check_values sequence element integer boolean x y

open FStar.Real
#push-options "--fuel 0 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"
private let lemma_integer_real_product (a b:int)
  : Lemma (of_int (a*b)==of_int a *. of_int b) = ()

private let lemma_equal_fraction_products (a u:real) (b v:real)
  : Lemma (requires b =!= zero /\ v =!= zero /\ a /. b==u /. v)
    (ensures a *. v==u *. b) =
  assert ((a /. b) *. b==a);
  assert ((u /. v) *. v==u);
  assert ((a /. b) *. (b *. v)==a *. v);
  assert ((u /. v) *. (b *. v)==u *. b)

private let lemma_different_fractions (n m:int) (d k:pos)
  : Lemma (requires n*k<>m*d)
    (ensures of_int n /. of_int d =!= of_int m /. of_int k) =
  lemma_integer_real_product n k;
  lemma_integer_real_product m d;
  let impossible () : Lemma
    (requires of_int n /. of_int d==of_int m /. of_int k) (ensures False) =
    lemma_equal_fraction_products (of_int n) (of_int m) (of_int d) (of_int k)
  in FStar.Classical.move_requires impossible ()
#pop-options

#push-options "--fuel 3 --ifuel 1 --z3rlimit 10"
private let lemma_real_different (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (project:a -> GTot real) (x y:expr)
  : Lemma (requires real_model v el integer boolean project /\ real_different x y)
    (ensures el x<>el y) =
  match real_numeral x,real_numeral y with
  | Some (n,d),Some (m,k) ->
    assert (project (el x)==of_int n /. of_int d);
    assert (project (el y)==of_int m /. of_int k);
    lemma_different_fractions n m d k
  | _,_ -> ()

private let lemma_real_units (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (project:a -> GTot real) (e:expr)
  : Lemma (requires real_model v el integer boolean project /\ real_units_different e)
    (ensures boolean e==false) =
  assert (boolean e==C.boolean_meaning v boolean e);
  match C.boolean_view e with
  | C.Equal x y ->
    assert (v x==S.meaning (S.view x) v el integer);
    assert (v y==S.meaning (S.view y) v el integer);
    (match S.view x,S.view y with
     | S.Unit a,S.Unit b -> lemma_real_different v el integer boolean project a b
     | _,_ -> ())
  | _ -> ()

let lemma_check_real_values (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (project:a -> GTot real) (x y:expr) =
  assert (boolean (C.truth false)==false);
  if real_units_different x then lemma_real_units v el integer boolean project x
  else lemma_real_units v el integer boolean project y
#pop-options
