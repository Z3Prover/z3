module Z3.Seq.ReplacementDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module E = Z3.Seq.EqualityDispatch
module B = Z3.Seq.BoundaryDispatch
module H = Z3.Seq.ConditionalDispatch
module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites
module P = Z3.Seq.PredicateLaws
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let rec lemma_piece_append (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (xs ys:list E.piece)
  : Lemma (E.word v el (L.append xs ys)==Q.concat (E.word v el xs) (E.word v el ys)) =
  match xs with
  | [] -> ()
  | x::rest ->
    lemma_piece_append v el rest ys;
    W.lemma_concat_assoc (E.value v el x) (E.word v el rest) (E.word v el ys)
let rec lemma_elements (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (xs:list expr)
  : Lemma (E.word v el (E.elements xs)==G.denote el xs) =
  match xs with [] -> () | _::rest -> lemma_elements v el rest
let rec lemma_pieces (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (fuel:nat) (e:expr)
  : Lemma (requires model v el integer boolean)
          (ensures E.word v el (E.pieces fuel e)==v e)
          (decreases %[fuel; 0]) =
  W.lemma_concat_empty_r (v e);
  if fuel>0 then
    match G.literal e with
    | Some xs -> lemma_elements v el xs
    | None ->
      assert (v e==S.meaning (S.view e) v el integer);
      (match S.view e with
       | S.Concat xs -> lemma_pieces_many v el integer boolean (fuel-1) xs
       | _ -> ())
and lemma_pieces_many (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (fuel:nat) (xs:list expr)
  : Lemma (requires model v el integer boolean)
          (ensures E.word v el (E.pieces_many fuel xs)==S.concat_values v xs)
          (decreases %[fuel; 1; xs]) =
  match xs with
  | [] -> ()
  | x::rest ->
    lemma_pieces v el integer boolean fuel x;
    lemma_pieces_many v el integer boolean fuel rest;
    lemma_piece_append v el (E.pieces fuel x) (E.pieces_many fuel rest)
let rec lemma_plain (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (xs:list E.piece)
  : Lemma (word v el (plain xs)==E.word v el xs) =
  match xs with [] -> () | _::rest -> lemma_plain v el rest
let rec lemma_word_append (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (xs ys:list token)
  : Lemma (word v el (L.append xs ys)==Q.concat (word v el xs) (word v el ys)) =
  match xs with
  | [] -> ()
  | x::rest ->
    lemma_word_append v el rest ys;
    W.lemma_concat_assoc (value v el x) (word v el rest) (word v el ys)
let rec lemma_strip (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (ps xs rest:list E.piece)
  : Lemma (requires strip ps xs==Some rest)
          (ensures E.word v el xs==Q.concat (E.word v el ps) (E.word v el rest))
          (decreases ps) =
  match ps,xs with
  | [],_ -> ()
  | p::pt,x::xt ->
    lemma_strip v el pt xt rest;
    W.lemma_concat_assoc (E.value v el p) (E.word v el pt) (E.word v el rest)
  | _ -> ()
let rec lemma_replace_prefix (#a:eqtype) (p s r:Q.seq a)
  : Lemma (Q.semantic_replace (Q.concat p s) p r==Q.concat r s) =
  P.lemma_prefix_append p s;
  match p with [] -> () | _::rest -> lemma_replace_prefix rest s r
let rec lemma_replace (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (xs ps rs:list E.piece)
  : Lemma (requires model v el integer boolean)
          (ensures word v el (replace fuel xs ps rs)==
            Q.semantic_replace (E.word v el xs) (E.word v el ps) (E.word v el rs)) =
  if fuel=0 then W.lemma_concat_empty_r (
    Q.semantic_replace (E.word v el xs) (E.word v el ps) (E.word v el rs))
  else match strip ps xs with
  | Some rest ->
    lemma_strip v el ps xs rest;
    lemma_plain v el rs;
    lemma_plain v el rest;
    lemma_word_append v el (plain rs) (plain rest);
    lemma_replace_prefix (E.word v el ps) (E.word v el rest) (E.word v el rs)
  | None ->
    (match xs,ps with
     | E.Element x::xt,E.Element y::_ ->
       if E.different x y then (
         assert (el x<>el y);
         lemma_replace v el integer boolean (fuel-1) xt ps rs)
       else W.lemma_concat_empty_r (
         Q.semantic_replace (E.word v el xs) (E.word v el ps) (E.word v el rs))
     | [],E.Element _::_ -> ()
     | _ -> W.lemma_concat_empty_r (
         Q.semantic_replace (E.word v el xs) (E.word v el ps) (E.word v el rs)))
let rec lemma_extract_all (#a:Type) (s:Q.seq a) (n:nat)
  : Lemma (requires Q.len s<=n)
          (ensures Q.extract_nat s 0 n==s) =
  match s with [] -> () | _::rest -> lemma_extract_all rest (n-1)
let lemma_tail (#a:eqtype) (s:Q.seq a)
  : Lemma (Q.semantic_replace s (Q.at s 0) []==Q.drop s 1 /\
           Q.extract s 1 (Q.len s)==Q.drop s 1) =
  match s with [] -> () | _::rest -> lemma_extract_all rest (Q.len s)
let lemma_number (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (e:expr) (n:int)
  : Lemma (requires model v el integer boolean /\ S.number e==Some n)
          (ensures integer e==n) =
  assert (integer e==C.integer_meaning v integer e)
let lemma_at (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x p:expr)
  : Lemma (requires model v el integer boolean /\ first_at x p)
          (ensures v p==Q.at (v x) 0) =
  assert (v p==S.meaning (S.view p) v el integer);
  match S.view p with S.At _ i -> lemma_number v el integer boolean i 0 | _ -> ()
let rec lemma_normalize (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (fuel:nat) (e:expr)
  : Lemma (requires model v el integer boolean)
          (ensures word v el (normalize fuel e)==v e)
          (decreases %[fuel; 0]) =
  if fuel=0 then (
    lemma_plain v el (E.pieces 32 e);
    lemma_pieces v el integer boolean 32 e)
  else (
    assert (v e==S.meaning (S.view e) v el integer);
    match S.view e with
    | S.Concat xs -> lemma_normalize_many v el integer boolean (fuel-1) xs
    | S.Replace x p r ->
      lemma_pieces v el integer boolean 32 x;
      lemma_pieces v el integer boolean 32 p;
      lemma_pieces v el integer boolean 32 r;
      if first_at x p && E.pieces 32 r=[] then (
        lemma_at v el integer boolean x p;
        lemma_tail (v x);
        W.lemma_concat_empty_r (Q.drop (v x) 1))
      else lemma_replace v el integer boolean 32 (E.pieces 32 x) (E.pieces 32 p) (E.pieces 32 r)
    | S.Extract x i n ->
      if tail_extract x i n then (
        lemma_number v el integer boolean i 1;
        assert (integer n==C.integer_meaning v integer n);
        lemma_tail (v x);
        W.lemma_concat_empty_r (Q.drop (v x) 1))
      else (
        lemma_plain v el (E.pieces 32 e);
        lemma_pieces v el integer boolean 32 e)
    | _ ->
      lemma_plain v el (E.pieces 32 e);
      lemma_pieces v el integer boolean 32 e)
and lemma_normalize_many (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (fuel:nat) (xs:list expr)
  : Lemma (requires model v el integer boolean)
          (ensures word v el (normalize_many fuel xs)==S.concat_values v xs)
          (decreases %[fuel; 1; xs]) =
  match xs with
  | [] -> ()
  | x::rest ->
    lemma_normalize v el integer boolean fuel x;
    lemma_normalize_many v el integer boolean fuel rest;
    lemma_word_append v el (normalize fuel x) (normalize_many fuel rest)

let rec lemma_mark_concat (#a:eqtype) (c:a) (xs ys:Q.seq a)
  : Lemma (mark c (Q.concat xs ys)==Q.concat (mark c xs) (mark c ys)) =
  match xs with [] -> () | _::rest -> lemma_mark_concat c rest ys
let rec lemma_mark_extract_nat (#a:eqtype) (c:a) (xs:Q.seq a) (i n:nat)
  : Lemma (mark c (Q.extract_nat xs i n)==Q.extract_nat (mark c xs) i n) =
  match xs with
  | [] -> ()
  | _::rest ->
    if i>0 then lemma_mark_extract_nat c rest (i-1) n
    else if n>0 then lemma_mark_extract_nat c rest 0 (n-1)
let lemma_mark_extract (#a:eqtype) (c:a) (xs:Q.seq a) (i n:int)
  : Lemma (mark c (Q.extract xs i n)==Q.extract (mark c xs) i n) =
  if i>=0 && n>0 then lemma_mark_extract_nat c xs i n
let rec lemma_mark_replace (#a:eqtype) (c p r:a) (xs:Q.seq a)
  : Lemma (requires c<>p /\ c<>r)
          (ensures mark c (Q.semantic_replace xs [p] [r])==mark c xs) =
  match xs with
  | [] -> ()
  | x::rest ->
    Q.lemma_semantic_prefix [p] xs;
    if x<>p then lemma_mark_replace c p r rest
let lemma_harmless (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (c x p r:expr)
  : Lemma (requires model v el integer boolean /\ harmless c p r)
          (ensures mark (el c) (Q.semantic_replace (v x) (v p) (v r))==mark (el c) (v x)) =
  match G.evaluate 16 p,G.evaluate 16 r with
  | Some [a],Some [b] ->
    G.lemma_evaluate v el integer boolean 16 p [a];
    G.lemma_evaluate v el integer boolean 16 r [b];
    assert (el c<>el a /\ el c<>el b);
    lemma_mark_replace (el c) (el a) (el b) (v x)
  | _ -> ()
let rec lemma_clear (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (fuel:nat) (c e:expr)
  : Lemma (requires model v el integer boolean)
          (ensures mask_value v el integer c (clear fuel c e)==mark (el c) (v e))
          (decreases %[fuel; 0]) =
  if fuel>0 then (
    assert (v e==S.meaning (S.view e) v el integer);
    match S.view e with
    | S.Replace x p r ->
      if harmless c p r then (
        lemma_harmless v el integer boolean c x p r;
        lemma_clear v el integer boolean (fuel-1) c x)
    | S.Concat xs -> lemma_clear_many v el integer boolean (fuel-1) c xs
    | S.Extract x i n ->
      lemma_clear v el integer boolean (fuel-1) c x;
      lemma_mark_extract (el c) (v x) (integer i) (integer n)
    | _ -> ())
and lemma_clear_many (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (fuel:nat) (c:expr) (xs:list expr)
  : Lemma (requires model v el integer boolean)
          (ensures mask_values v el integer c (clear_many fuel c xs)==
            mark (el c) (S.concat_values v xs))
          (decreases %[fuel; 1; xs]) =
  match xs with
  | [] -> ()
  | x::rest ->
    lemma_clear v el integer boolean fuel c x;
    lemma_clear_many v el integer boolean fuel c rest;
    lemma_mark_concat (el c) (v x) (S.concat_values v rest)
let rec lemma_contains_mark (#a:eqtype) (c:a) (xs:Q.seq a)
  : Lemma (Q.semantic_contains xs [c]==Q.semantic_contains (mark c xs) [true]) =
  match xs with
  | [] -> ()
  | x::rest ->
    Q.lemma_semantic_prefix [c] xs;
    Q.lemma_semantic_prefix [true] (mark c xs);
    lemma_contains_mark c rest
let lemma_containment_shape (e c:expr) (m:mask)
  : Lemma (requires containment e==Some (c,m))
          (ensures (match C.boolean_view e with
            | C.Contains x y -> G.evaluate 16 y==Some [c] /\ m==clear 16 c x
            | _ -> False)) =
  match C.boolean_view e with
  | C.Contains _ y -> (match G.evaluate 16 y with Some [_] -> () | _ -> ())
  | _ -> ()
let lemma_containment (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (e c:expr) (m:mask)
  : Lemma (requires model v el integer boolean /\ containment e==Some (c,m))
          (ensures boolean e==Q.semantic_contains (mask_value v el integer c m) [true]) =
  lemma_containment_shape e c m;
  assert (boolean e==C.boolean_meaning v boolean e);
  match C.boolean_view e with
  | C.Contains x y ->
    G.lemma_evaluate v el integer boolean 16 y [c];
    lemma_clear v el integer boolean 16 c x;
    lemma_contains_mark (el c) (v x)
  | _ -> ()
#push-options "--z3rlimit 10"
private let rec lemma_prefix_length (#a:eqtype) (p s:Q.seq a)
  : Lemma (requires Q.semantic_prefix p s)
    (ensures Q.len p <= Q.len s /\ (Q.len p = Q.len s ==> p == s))
    (decreases p) =
  match p,s with
  | _::ps,_::ss -> lemma_prefix_length ps ss
  | _,_ -> ()

private let rec lemma_reverse_length (#a:eqtype) (s:Q.seq a)
  : Lemma (Q.len (Q.reverse s) == Q.len s) =
  match s with
  | [] -> ()
  | x::rest ->
    lemma_reverse_length rest;
    W.lemma_len_concat (Q.reverse rest) [x]

private let rec lemma_replace_short (#a:eqtype) (s p r:Q.seq a)
  : Lemma (requires Q.len s < Q.len p)
    (ensures Q.semantic_replace s p r == s)
    (decreases s) =
  if Q.semantic_prefix p s then lemma_prefix_length p s
  else match s with [] -> () | _::rest -> lemma_replace_short rest p r

private let lemma_replace_long_pattern (#a:eqtype) (s p:Q.seq a)
  : Lemma (requires Q.len s <= Q.len p)
    (ensures Q.semantic_replace s p s == s) =
  if Q.len s < Q.len p then lemma_replace_short s p s
  else if Q.semantic_prefix p s then (
    lemma_prefix_length p s;
    Q.lemma_semantic_replace s p s;
    W.lemma_replace_eq s s)
  else match s with [] -> () | _::rest -> lemma_replace_short rest p s

private let rec lemma_replace_growth (#a:eqtype) (s p r:Q.seq a)
  : Lemma (requires Q.len s <= Q.len r)
    (ensures Q.len s <= Q.len (Q.semantic_replace s p r))
    (decreases s) =
  if Q.semantic_prefix p s then W.lemma_len_concat r (Q.drop s (Q.len p))
  else match s with [] -> () | _::rest -> lemma_replace_growth rest p r

private let lemma_replace_boundary (#a:eqtype) (s p:Q.seq a)
  : Lemma (
      Q.semantic_prefix (Q.semantic_replace s p s) p == Q.semantic_prefix s p /\
      Q.semantic_suffix (Q.semantic_replace s p s) p == Q.semantic_suffix s p) =
  if Q.len s <= Q.len p then lemma_replace_long_pattern s p
  else (
    lemma_replace_growth s p s;
    let out = Q.semantic_replace s p s in
    lemma_reverse_length s;
    lemma_reverse_length p;
    lemma_reverse_length out;
    if Q.semantic_prefix s p then lemma_prefix_length s p;
    if Q.semantic_prefix out p then lemma_prefix_length out p;
    if Q.semantic_suffix s p then lemma_prefix_length (Q.reverse s) (Q.reverse p);
    if Q.semantic_suffix out p then lemma_prefix_length (Q.reverse out) (Q.reverse p))

private let lemma_boundary_shape (e out:expr)
  : Lemma (requires rewrite_boundary e = Some out)
    (ensures (match C.boolean_view e with
      | C.Prefix a b ->
        (match S.view a with
         | S.Replace x p r -> x=r /\ p=b /\ C.boolean_view out=C.Prefix x b
         | _ -> False)
      | C.Suffix a b ->
        (match S.view a with
         | S.Replace x p r -> x=r /\ p=b /\ C.boolean_view out=C.Suffix x b
         | _ -> False)
      | _ -> False)) =
  match C.boolean_view e with
  | C.Prefix a _ | C.Suffix a _ ->
    (match S.view a with S.Replace _ _ _ -> () | _ -> ())
  | _ -> ()

private let lemma_rewrite_boundary (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v el integer boolean /\ rewrite_boundary e = Some out)
    (ensures boolean e == boolean out) =
  lemma_boundary_shape e out;
  assert (boolean e == C.boolean_meaning v boolean e);
  assert (boolean out == C.boolean_meaning v boolean out);
  match C.boolean_view e with
  | C.Prefix a b ->
    assert (v a == S.meaning (S.view a) v el integer);
    (match S.view a with
     | S.Replace x p _ ->
       assert (v a == Q.semantic_replace (v x) (v p) (v x));
       assert (boolean e == Q.semantic_prefix (v a) (v b));
       assert (boolean out == Q.semantic_prefix (v x) (v b));
       lemma_replace_boundary (v x) (v p)
     | _ -> ())
  | C.Suffix a b ->
    assert (v a == S.meaning (S.view a) v el integer);
    (match S.view a with
     | S.Replace x p _ ->
       assert (v a == Q.semantic_replace (v x) (v p) (v x));
       assert (boolean e == Q.semantic_suffix (v a) (v b));
       assert (boolean out == Q.semantic_suffix (v x) (v b));
       lemma_replace_boundary (v x) (v p)
     | _ -> ())
  | _ -> ()

private let lemma_terminal_window (#a:eqtype) (x y:a) (p r:Q.seq a)
  : Lemma (requires x <> y)
    (ensures Q.semantic_replace [x;y] (y::p) r ==
      (if [y] = y::p then Q.concat [x] r else [x;y])) =
  assert (not (Q.semantic_prefix (y::p) [x;y]));
  assert (Q.semantic_replace [x;y] (y::p) r ==
    x::Q.semantic_replace [y] (y::p) r);
  match p with
  | [] -> W.lemma_concat_empty_r r
  | _::_ ->
    assert (not (Q.semantic_prefix (y::p) [y]));
    assert (Q.semantic_replace [] (y::p) r == [])

private let lemma_window_shape (e out:expr)
  : Lemma (requires rewrite_window e = Some out)
    (ensures (match S.view e with
      | S.Replace x p r ->
        (match S.view x,S.view p with
         | S.Concat [u;w],S.Concat [z;t] ->
           (match S.view u,S.view w with
            | S.Unit a,S.Unit b ->
              w=z /\ E.different a b /\
              S.sequence_sort (get_sort out) /\
              S.view (S.concat_expr (get_sort e) [u;r])=S.Concat [u;r] /\
              C.boolean_view (C.equal w p)=C.Equal w p /\
              H.conditional out=Some
                (C.equal w p,S.concat_expr (get_sort e) [u;r],x)
            | _,_ -> False)
         | _,_ -> False)
      | _ -> False)) =
  match S.view e with
  | S.Replace x p _ ->
    (match S.view x,S.view p with
     | S.Concat [u;w],S.Concat [_;_] ->
       (match S.view u,S.view w with S.Unit _,S.Unit _ -> () | _,_ -> ())
     | _,_ -> ())
  | _ -> ()

private let lemma_pair_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (e x y:expr)
  : Lemma (requires S.model v el integer /\ S.view e=S.Concat [x;y])
    (ensures v e==Q.concat (v x) (v y)) =
  assert (v e==S.meaning (S.view e) v el integer);
  W.lemma_concat_empty_r (v y)

private let lemma_rewrite_window (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v el integer boolean /\ H.model v el integer boolean /\
      rewrite_window e = Some out)
    (ensures v e == v out) =
  lemma_window_shape e out;
  assert (v e == S.meaning (S.view e) v el integer);
  match S.view e with
  | S.Replace x p r ->
    (match S.view x,S.view p with
     | S.Concat [u;w],S.Concat [z;t] ->
       (match S.view u,S.view w with
        | S.Unit a,S.Unit b ->
          assert (el a <> el b);
          assert (v u == S.meaning (S.view u) v el integer);
          assert (v w == S.meaning (S.view w) v el integer);
          lemma_pair_value v el integer x u w;
          lemma_pair_value v el integer p w t;
          let joined = S.concat_expr (get_sort e) [u;r] in
          lemma_pair_value v el integer joined u r;
          assert (boolean (C.equal w p) == C.boolean_meaning v boolean (C.equal w p));
          H.lemma_conditional v el integer boolean out (C.equal w p) joined x;
          lemma_terminal_window (el a) (el b) (v t) (v r)
        | _,_ -> ())
     | _,_ -> ())
  | _ -> ()
#pop-options

let lemma_check_values (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr) =
  if rewrite_boundary x=Some y then lemma_rewrite_boundary v el integer boolean x y
  else if rewrite_boundary y=Some x then lemma_rewrite_boundary v el integer boolean y x
  else if S.sequence_sort (get_sort x) then (
    lemma_normalize v el integer boolean 16 x;
    lemma_normalize v el integer boolean 16 y)
  else match containment x with
  | Some (c,m) ->
    lemma_containment v el integer boolean x c m;
    lemma_containment v el integer boolean y c m
  | _ -> ()
let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (Q.seq a)))
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool))
    (el:expr -> GTot a) (integer:expr -> GTot int) (x y:expr) =
  lemma_check_values (S.typed_sequence sigma i rho sequence_project) el integer
    (C.typed_boolean sigma i rho boolean_project) x y

let lemma_check_window_values (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr) =
  if rewrite_window x=Some y then lemma_rewrite_window v el integer boolean x y
  else lemma_rewrite_window v el integer boolean y x

let lemma_check_window (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence_project:(s:sort -> V.value base sigma s -> GTot (Q.seq a)))
    (boolean:expr -> GTot bool) (el:expr -> GTot a) (integer:expr -> GTot int)
    (x y:expr) =
  lemma_check_window_values (S.typed_sequence sigma i rho sequence_project) el integer boolean x y

#push-options "--fuel 3 --ifuel 1 --z3rlimit 10"
let rec lemma_drop_prefix_length (#a:eqtype) (p s:Q.seq a)
  : Lemma (requires Q.semantic_prefix p s)
          (ensures Q.len (Q.drop s (Q.len p))+Q.len p==Q.len s)
          (decreases p) =
  match p,s with
  | [],_ -> ()
  | _::ps,_::ss -> lemma_drop_prefix_length ps ss
  | _ -> ()

let rec lemma_replace_length (#a:eqtype) (s p r:Q.seq a)
  : Lemma (requires Q.len p==Q.len r)
          (ensures Q.len (Q.semantic_replace s p r)==Q.len s)
          (decreases s) =
  if Q.semantic_prefix p s then (
    lemma_drop_prefix_length p s;
    W.lemma_len_concat r (Q.drop s (Q.len p)))
  else match s with [] -> () | _::rest -> lemma_replace_length rest p r

let rec lemma_denote_length (#a:eqtype) (el:expr -> GTot a) (xs:list expr)
  : Lemma (Q.len (G.denote el xs)==L.length xs) =
  match xs with [] -> () | _::rest -> lemma_denote_length el rest

let lemma_rewrite_length (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model v el integer boolean /\ rewrite_length e==Some out)
          (ensures integer e==integer out) =
  assert (integer e==C.integer_meaning v integer e);
  match C.integer_view e with
  | C.Length x ->
    assert (v x==S.meaning (S.view x) v el integer);
    (match S.view x with
     | S.Replace source p r ->
       (match G.evaluate 16 p,G.evaluate 16 r with
        | Some ps,Some rs ->
          G.lemma_evaluate v el integer boolean 16 p ps;
          G.lemma_evaluate v el integer boolean 16 r rs;
          lemma_denote_length el ps;
          lemma_denote_length el rs;
          lemma_replace_length (v source) (v p) (v r);
          assert (C.integer_view out==C.Length source);
          assert (integer out==C.integer_meaning v integer out)
        | _,_ -> ())
     | _ -> ())
  | _ -> ()

let lemma_check_length_values (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y:expr) =
  if rewrite_length x=Some y then lemma_rewrite_length v el integer boolean x y
  else lemma_rewrite_length v el integer boolean y x

let lemma_check_length (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (project:(s:sort -> V.value base sigma s -> GTot int)) (x y:expr) =
  lemma_check_length_values sequence el integer boolean x y
#pop-options

#push-options "--fuel 3 --ifuel 1 --z3rlimit 10"
private let rec lemma_prefix_replace_miss (#a:eqtype) (s r:Q.seq a) (c:a)
  : Lemma (requires not (Q.semantic_prefix [c] r))
    (ensures Q.semantic_prefix s (Q.semantic_replace s [c] r) ==
      not (Q.semantic_contains s [c])) (decreases s) =
  match s with
  | [] -> ()
  | x::rest ->
    if x = c then
      (match r with
       | [] ->
         if Q.semantic_prefix s rest then lemma_prefix_length s rest
       | _::_ -> ())
    else lemma_prefix_replace_miss rest r c

private let lemma_self_prefix (#a:eqtype) (s:Q.seq a) (c:a)
  : Lemma (Q.semantic_prefix s (Q.semantic_replace s [c] s) ==
    (not (Q.semantic_contains s [c]) || Q.semantic_prefix [c] s)) =
  if Q.semantic_prefix [c] s then (
    W.lemma_prefix_concat_intro s (Q.drop s 1);
    Q.lemma_semantic_prefix s (Q.concat s (Q.drop s 1)))
  else lemma_prefix_replace_miss s s c

private let lemma_prefix_shape (e out:expr)
  : Lemma (requires rewrite_prefix e==Some out)
    (ensures (match C.boolean_view e with
      | C.Prefix x y ->
        (match S.view y with
         | S.Replace source p r ->
           source==x /\ r==x /\ (exists c. G.evaluate 16 p==Some [c]) /\
           out==B.junction false
             [logical_not (C.predicate C.op_contains x p); C.predicate C.op_prefix p x]
         | _ -> False)
      | _ -> False)) =
  match C.boolean_view e with
  | C.Prefix _ y ->
    (match S.view y with
     | S.Replace _ p _ -> (match G.evaluate 16 p with Some [_] -> () | _ -> ())
     | _ -> ())
  | _ -> ()

private let lemma_prefix_output_shape (x p:expr)
  : Lemma (requires S.sequence_sort (get_sort x) /\ get_sort p==get_sort x)
    (ensures
      C.boolean_view (C.predicate C.op_contains x p)==C.Contains x p /\
      C.boolean_view (C.predicate C.op_prefix p x)==C.Prefix p x /\
      B.boolean_view (B.junction false
        [logical_not (C.predicate C.op_contains x p);C.predicate C.op_prefix p x])==
        B.Junction false
          [logical_not (C.predicate C.op_contains x p);C.predicate C.op_prefix p x]) = ()

private let lemma_prefix_output (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x p:expr)
  : Lemma (requires prefix_model v el integer boolean /\
      S.sequence_sort (get_sort x) /\ get_sort p==get_sort x)
    (ensures boolean (B.junction false
      [logical_not (C.predicate C.op_contains x p);C.predicate C.op_prefix p x])==
      (not (Q.semantic_contains (v x) (v p)) || Q.semantic_prefix (v p) (v x))) =
  let contains = C.predicate C.op_contains x p in
  let starts = C.predicate C.op_prefix p x in
  let out = B.junction false [logical_not contains;starts] in
  lemma_prefix_output_shape x p;
  assert (boolean contains==C.boolean_meaning v boolean contains);
  assert (boolean starts==C.boolean_meaning v boolean starts);
  assert (boolean (logical_not contains)==not (boolean contains));
  assert (boolean out==B.boolean_meaning integer boolean out)

private let lemma_rewrite_prefix (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (e out:expr)
  : Lemma (requires prefix_model v el integer boolean /\ rewrite_prefix e==Some out)
    (ensures boolean e==boolean out) =
  lemma_prefix_shape e out;
  assert (boolean e==C.boolean_meaning v boolean e);
  match C.boolean_view e with
  | C.Prefix x y ->
    assert (v y==S.meaning (S.view y) v el integer);
    (match S.view y with
     | S.Replace _ p _ ->
       (match G.evaluate 16 p with
        | Some [c] ->
          G.lemma_evaluate v el integer boolean 16 p [c];
          lemma_self_prefix (v x) (el c);
          lemma_prefix_output v el integer boolean x p
        | _ -> ())
     | _ -> ())
  | _ -> ()

let lemma_check_prefix_values (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr) =
  if rewrite_prefix x=Some y then lemma_rewrite_prefix v el integer boolean x y
  else lemma_rewrite_prefix v el integer boolean y x

let lemma_check_prefix (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (el:expr -> GTot a) (integer:expr -> GTot int)
    (boolean_project:(s:sort -> V.value base sigma s -> GTot bool)) (x y:expr) =
  lemma_check_prefix_values sequence el integer (C.typed_boolean sigma i rho boolean_project) x y
#pop-options

#push-options "--fuel 3 --ifuel 1 --z3rlimit 10"
private let rec first_split (#a:eqtype) (s:list a) (c:a) : option (list a & list a) =
  match s with
  | [] -> None
  | x::rest ->
    if x=c then Some ([],rest)
    else match first_split rest c with
    | Some (before,after) -> Some (x::before,after)
    | None -> None

private let rec lemma_first_split (#a:eqtype) (s:list a) (c:a)
  : Lemma (match first_split s c with
    | None ->
      not (Q.semantic_contains s [c]) /\ Q.semantic_replace s [c] []==s
    | Some (before,after) ->
      s==Q.concat before (c::after) /\
      Q.semantic_replace s [c] []==Q.concat before after /\
      Q.semantic_contains s [c] /\
      not (Q.semantic_contains before [c]) /\
      (Q.semantic_prefix [c] s==(before=[]))) =
  match s with
  | [] -> ()
  | x::rest ->
    if x<>c then (
      lemma_first_split rest c;
      match first_split rest c with
      | None -> assert (first_split s c=None)
      | Some (before,after) -> assert (first_split s c=Some (x::before,after)))

private let rec lemma_reverse_absent (#a:eqtype) (s:list a) (c:a)
  : Lemma (requires not (Q.semantic_contains s [c]))
    (ensures not (Q.semantic_contains (Q.reverse s) [c]) /\
      (Q.reverse s=[] <==> s=[])) =
  match s with
  | [] -> ()
  | x::rest ->
    lemma_reverse_absent rest c;
    P.lemma_contains_singleton_concat (Q.reverse rest) [x] c;
    (match Q.reverse rest with [] -> () | _::_ -> ())

private let lemma_suffix_absent (#a:eqtype) (s:list a) (c:a)
  : Lemma (requires not (Q.semantic_contains s [c]))
    (ensures Q.semantic_suffix s (Q.concat s [c])==(s=[])) =
  lemma_reverse_absent s c;
  W.lemma_reverse_concat s [c];
  W.lemma_reverse_unit c;
  match Q.reverse s with [] -> () | _::_ -> ()

private let lemma_delete_suffix (#a:eqtype) (s:list a) (c:a)
  : Lemma (Q.semantic_suffix (Q.semantic_replace s [c] []) s==
    (not (Q.semantic_contains s [c]) || Q.semantic_prefix [c] s)) =
  lemma_first_split s c;
  match first_split s c with
  | None ->
    P.lemma_prefix_append (Q.reverse s) [];
    W.lemma_concat_empty_r (Q.reverse s)
  | Some (before,after) ->
    W.lemma_concat_assoc before [c] after;
    P.lemma_suffix_common before (Q.concat before [c]) after;
    lemma_suffix_absent before c

private let lemma_suffix_shape (e out:expr)
  : Lemma (requires rewrite_suffix e=Some out)
    (ensures (match C.boolean_view e with
      | C.Suffix y x ->
        (match S.view y with
         | S.Replace source p r ->
           source==x /\ G.evaluate 16 r==Some [] /\
           (exists c. G.evaluate 16 p==Some [c]) /\
           out==B.junction false
             [logical_not (C.predicate C.op_contains x p); C.predicate C.op_prefix p x]
         | _ -> False)
      | _ -> False)) =
  match C.boolean_view e with
  | C.Suffix y _ ->
    (match S.view y with
     | S.Replace _ p _ -> (match G.evaluate 16 p with Some [_] -> () | _ -> ())
     | _ -> ())
  | _ -> ()

private let lemma_rewrite_suffix (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (e out:expr)
  : Lemma (requires prefix_model v el integer boolean /\ rewrite_suffix e=Some out)
    (ensures boolean e==boolean out) =
  lemma_suffix_shape e out;
  assert (boolean e==C.boolean_meaning v boolean e);
  match C.boolean_view e with
  | C.Suffix y x ->
    assert (v y==S.meaning (S.view y) v el integer);
    (match S.view y with
     | S.Replace _ p r ->
       G.lemma_evaluate v el integer boolean 16 r [];
       (match G.evaluate 16 p with
        | Some [c] ->
          G.lemma_evaluate v el integer boolean 16 p [c];
          lemma_delete_suffix (v x) (el c);
          lemma_prefix_output v el integer boolean x p
        | _ -> ())
     | _ -> ())
  | _ -> ()

let lemma_check_suffix_values (#a:eqtype) (v:expr -> GTot (Q.seq a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr) =
  if rewrite_suffix x=Some y then lemma_rewrite_suffix v el integer boolean x y
  else lemma_rewrite_suffix v el integer boolean y x
#pop-options
