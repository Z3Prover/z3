module Z3.Seq.SearchExtendedDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module R = Z3.Seq.SearchDispatch
module J = Z3.Seq.Search
module E = Z3.Seq.EqualityDispatch
module W = Z3.Seq.ReplacementDispatch
module B = Z3.Seq.BoundaryDispatch
module H = Z3.Seq.ConditionalDispatch
module Q = Z3.Seq.Semantics
module Laws = Z3.Seq.Rewrites
module V = Z3.Datatype.Value

let shifted (n:int) = if n>=0 then 1+n else -1
let lemma_zero (#a:eqtype) (s t:list a)
  : Lemma (J.semantic_index s t 0==J.semantic_first s t) = ()
let lemma_empty_needle (#a:eqtype) (s:list a) (i:int)
  : Lemma (J.semantic_index s [] i==(if 0<=i && i<=Q.len s then i else -1)) = ()
let lemma_empty_source (#a:eqtype) (t:list a) (i:int)
  : Lemma (J.semantic_index [] t i==(if i=0 && t=[] then 0 else -1)) =
  match t with [] -> () | _::_ -> ()
let lemma_singleton_index (#a:eqtype) (x y:a) (i:int)
  : Lemma (J.semantic_index [x] [y] i==
      (if i<= -1 then -1 else if i=0 then (if x=y then 0 else -1) else -1)) =
  if i=0 then () else if i=1 then () else ()
let lemma_shift (#a:eqtype) (x:a) (s t:list a)
  : Lemma (J.semantic_index (x::s) t 1==shifted (J.semantic_index s t 0)) =
  lemma_zero s t
let lemma_head (#a:eqtype) (x:a) (s t:list a)
  : Lemma (J.semantic_index (x::s) t 0==
      (if Q.semantic_prefix t (x::s) then 0 else shifted (J.semantic_index s t 0))) =
  lemma_zero (x::s) t;
  lemma_zero s t
let lemma_distinct_head (#a:eqtype) (x y:a) (s t:list a)
  : Lemma (requires x<>y)
          (ensures J.semantic_index (x::s) (y::t) 0==shifted (J.semantic_index s (y::t) 0)) =
  lemma_head x s (y::t)
let lemma_singleton_last (#a:eqtype) (x y:a)
  : Lemma (J.semantic_last [x] [y]==(if x=y then 0 else -1)) = ()
let lemma_singleton_index_words (#a:eqtype) (s t:list a) (i:int)
  : Lemma (requires (exists x. s==[x]) /\ (exists y. t==[y]))
          (ensures J.semantic_index s t i==
            (if i<= -1 then -1 else if i=0 then (if s=t then 0 else -1) else -1)) =
  match s,t with [x],[y] -> lemma_singleton_index x y i | _ -> ()
let lemma_singleton_last_words (#a:eqtype) (s t:list a)
  : Lemma (requires (exists x. s==[x]) /\ (exists y. t==[y]))
          (ensures J.semantic_last s t==(if s=t then 0 else -1)) =
  match s,t with [x],[y] -> lemma_singleton_last x y | _ -> ()
let lemma_head_word (#a:eqtype) (source s t:list a)
  : Lemma (requires exists x. source==x::s)
          (ensures J.semantic_index source t 0==
            (if Q.semantic_prefix t source then 0 else shifted (J.semantic_index s t 0))) =
  match source with x::rest -> lemma_head x rest t | _ -> ()
let lemma_shift_word (#a:eqtype) (source s t:list a)
  : Lemma (requires exists x. source==x::s)
          (ensures J.semantic_index source t 1==shifted (J.semantic_index s t 0)) =
  match source with x::rest -> lemma_shift x rest t | _ -> ()
let lemma_middle_last (#a:eqtype) (x y z:a)
  : Lemma (requires x<>y /\ z<>y)
          (ensures J.semantic_last [x;y;z] [y]==1) =
  lemma_singleton_last z y
let rec lemma_marker_first (#a:eqtype) (c:a) (s:list a)
  : Lemma (J.semantic_first s [c]==J.semantic_first (W.mark c s) [true]) =
  match s with [] -> () | _::rest -> lemma_marker_first c rest

let lemma_index_shape (e x y i:expr)
  : Lemma (requires R.view e=R.Index x y i)
          (ensures S.sequence_sort (get_sort x) /\ get_sort x=get_sort y /\
            get_sort i=S.int_sort) =
  match e with App _ [_;_] -> () | App _ [_;_;_] -> () | _ -> ()
let lemma_last_shape (e x y:expr)
  : Lemma (requires R.view e=R.Last x y)
          (ensures S.sequence_sort (get_sort x) /\ get_sort x=get_sort y) =
  match e with App _ [_;_] -> () | _ -> ()
let lemma_sequence_equal (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires C.model v el integer boolean /\ S.sequence_sort (get_sort x) /\
      get_sort x=get_sort y)
          (ensures boolean (C.equal x y)==(v x=v y)) =
  assert (C.boolean_view (C.equal x y)==C.Equal x y);
  assert (boolean (C.equal x y)==C.boolean_meaning v boolean (C.equal x y))
let lemma_integer_equal (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires B.model v el integer boolean /\ get_sort x=S.int_sort /\ get_sort y=S.int_sort)
          (ensures boolean (C.equal x y)==(integer x=integer y)) =
  assert (B.boolean_view (C.equal x y)==B.IntegerEqual x y);
  assert (boolean (C.equal x y)==B.boolean_meaning integer boolean (C.equal x y))
let lemma_prefix (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires C.model v el integer boolean /\ S.sequence_sort (get_sort x) /\
      get_sort x=get_sort y)
          (ensures boolean (C.predicate C.op_prefix x y)==Q.semantic_prefix (v x) (v y)) =
  assert (C.boolean_view (C.predicate C.op_prefix x y)==C.Prefix x y);
  assert (boolean (C.predicate C.op_prefix x y)==
    C.boolean_meaning v boolean (C.predicate C.op_prefix x y))
let lemma_conjunction (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires B.model v el integer boolean /\ get_sort x=bool_sort /\ get_sort y=bool_sort)
          (ensures boolean (B.junction true [x;y])==(boolean x && boolean y)) =
  assert (B.boolean_view (B.junction true [x;y])==B.Junction true [x;y]);
  assert (boolean (B.junction true [x;y])==
    B.boolean_meaning integer boolean (B.junction true [x;y]))
let lemma_le (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires B.model v el integer boolean /\ get_sort x=S.int_sort /\ get_sort y=S.int_sort)
          (ensures boolean (B.relation B.Le x y)==(integer x<=integer y)) =
  assert (B.boolean_view (B.relation B.Le x y)==B.Compare B.Le x y);
  assert (boolean (B.relation B.Le x y)==B.boolean_meaning integer boolean (B.relation B.Le x y))
let lemma_number (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (e:expr) (n:int)
  : Lemma (requires model v el integer boolean /\ S.number e=Some n)
          (ensures integer e==n) =
  assert (integer e==C.integer_meaning v integer e)
let lemma_constants (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
  : Lemma (requires model v el integer boolean)
          (ensures integer zero==0 /\ integer failure== -1 /\ integer (C.numeral 1)==1) =
  lemma_number v el integer boolean zero 0;
  lemma_number v el integer boolean failure (-1);
  lemma_number v el integer boolean (C.numeral 1) 1
let lemma_choose (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (c x y:expr)
  : Lemma (requires B.model v el integer boolean /\ get_sort c=bool_sort /\
      get_sort x=S.int_sort /\ get_sort y=S.int_sort)
          (ensures integer (H.choose c x y)==(if boolean c then integer x else integer y)) =
  assert (integer (H.choose c x y)==B.integer_meaning integer boolean (H.choose c x y))
let lemma_sum (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires C.model v el integer boolean /\ get_sort x=S.int_sort /\ get_sort y=S.int_sort)
          (ensures integer (C.sum [x;y])==integer x+integer y) =
  assert (integer (C.sum [x;y])==C.integer_meaning v integer (C.sum [x;y]))
let lemma_ge (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires B.model v el integer boolean /\ get_sort x=S.int_sort /\ get_sort y=S.int_sort)
          (ensures boolean (B.relation B.Ge x y)==(integer x>=integer y)) =
  assert (B.boolean_view (B.relation B.Ge x y)==B.Compare B.Ge x y);
  assert (boolean (B.relation B.Ge x y)==B.boolean_meaning integer boolean (B.relation B.Ge x y))
let lemma_adjust (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (e:expr)
  : Lemma (requires model v el integer boolean /\ get_sort e=S.int_sort)
          (ensures integer (adjust e)==shifted (integer e)) =
  lemma_constants v el integer boolean;
  lemma_ge v el integer boolean e zero;
  lemma_sum v el integer boolean (C.numeral 1) e;
  lemma_choose v el integer boolean (B.relation B.Ge e zero) (C.sum [C.numeral 1;e]) failure
let lemma_singleton (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (e:expr)
  : Lemma (requires model v el integer boolean /\ singleton e)
          (ensures exists x. v e==[x]) =
  match G.evaluate 16 e with
  | Some [x] -> G.lemma_evaluate v el integer boolean 16 e [x]
  | _ -> ()
let lemma_unit_head (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (u tail x:expr)
  : Lemma (requires model v el integer boolean /\ S.view x=S.Concat [u;tail] /\ S.Unit? (S.view u))
          (ensures exists h. v x==h::v tail) =
  Laws.lemma_concat_empty_r (v tail);
  assert (v x==S.meaning (S.view x) v el integer);
  assert (v u==S.meaning (S.view u) v el integer);
  match S.view u with S.Unit h -> () | _ -> ()
let lemma_distinct_prefix (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model v el integer boolean /\ distinct_heads x y)
          (ensures not (Q.semantic_prefix (v y) (v x))) =
  match S.view x,S.view y with
  | S.Concat [u;xt],S.Concat [w;yt] ->
    Laws.lemma_concat_empty_r (v xt);
    Laws.lemma_concat_empty_r (v yt);
    assert (v x==S.meaning (S.view x) v el integer);
    assert (v y==S.meaning (S.view y) v el integer);
    assert (v u==S.meaning (S.view u) v el integer);
    assert (v w==S.meaning (S.view w) v el integer);
    (match S.view u,S.view w with S.Unit a,S.Unit b -> () | _ -> ())
  | _ -> ()

let lemma_empty_needle_expr (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y i:expr)
  : Lemma (requires model v el integer boolean /\ S.sequence_sort (get_sort x) /\
      get_sort x=get_sort y /\ get_sort i=S.int_sort /\ S.view y=S.Empty)
          (ensures J.semantic_index (v x) (v y) (integer i)==
            integer (H.choose (B.junction true [B.relation B.Le zero i;
              B.relation B.Le i (C.length x)]) i failure)) =
  lemma_constants v el integer boolean;
  assert (v y==S.meaning (S.view y) v el integer);
  assert (integer (C.length x)==C.integer_meaning v integer (C.length x));
  let c = B.junction true [B.relation B.Le zero i;B.relation B.Le i (C.length x)] in
  lemma_le v el integer boolean zero i;
  lemma_le v el integer boolean i (C.length x);
  lemma_conjunction v el integer boolean (B.relation B.Le zero i) (B.relation B.Le i (C.length x));
  lemma_choose v el integer boolean c i failure;
  lemma_empty_needle (v x) (integer i)
let lemma_empty_source_expr (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y i:expr)
  : Lemma (requires model v el integer boolean /\ S.sequence_sort (get_sort x) /\
      get_sort x=get_sort y /\ get_sort i=S.int_sort /\ S.view x=S.Empty)
          (ensures J.semantic_index (v x) (v y) (integer i)==
            integer (H.choose (B.junction true [C.equal i zero;C.equal y x]) zero failure)) =
  lemma_constants v el integer boolean;
  assert (v x==S.meaning (S.view x) v el integer);
  let c = B.junction true [C.equal i zero;C.equal y x] in
  lemma_integer_equal v el integer boolean i zero;
  lemma_sequence_equal v el integer boolean y x;
  lemma_conjunction v el integer boolean (C.equal i zero) (C.equal y x);
  lemma_choose v el integer boolean c zero failure;
  lemma_empty_source (v y) (integer i)
let lemma_self_expr (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x i:expr)
  : Lemma (requires model v el integer boolean /\ get_sort i=S.int_sort)
          (ensures J.semantic_index (v x) (v x) (integer i)==
            integer (H.choose (C.equal zero i) zero failure)) =
  lemma_constants v el integer boolean;
  lemma_integer_equal v el integer boolean zero i;
  lemma_choose v el integer boolean (C.equal zero i) zero failure;
  J.lemma_index_self (v x) (integer i)
let lemma_singleton_index_expr (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y i:expr)
  : Lemma (requires model v el integer boolean /\ S.sequence_sort (get_sort x) /\
      get_sort x=get_sort y /\ get_sort i=S.int_sort /\ singleton x /\ singleton y)
          (ensures J.semantic_index (v x) (v y) (integer i)==
            integer (H.choose (B.relation B.Le i failure) failure
              (H.choose (C.equal i zero) (H.choose (C.equal x y) zero failure) failure))) =
  lemma_constants v el integer boolean;
  lemma_singleton v el integer boolean x;
  lemma_singleton v el integer boolean y;
  lemma_sequence_equal v el integer boolean x y;
  lemma_integer_equal v el integer boolean i zero;
  lemma_le v el integer boolean i failure;
  lemma_choose v el integer boolean (C.equal x y) zero failure;
  lemma_choose v el integer boolean (C.equal i zero) (H.choose (C.equal x y) zero failure) failure;
  lemma_choose v el integer boolean (B.relation B.Le i failure) failure
    (H.choose (C.equal i zero) (H.choose (C.equal x y) zero failure) failure);
  lemma_singleton_index_words (v x) (v y) (integer i)
let lemma_tail_expr (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (tail y:expr)
  : Lemma (requires model v el integer boolean /\ S.sequence_sort (get_sort tail) /\
      get_sort tail=get_sort y)
          (ensures integer (adjust (R.index tail y zero))==
            shifted (J.semantic_index (v tail) (v y) 0)) =
  lemma_constants v el integer boolean;
  let rest = R.index tail y zero in
  assert (R.view rest==R.Index tail y zero);
  assert (integer rest==R.meaning v integer rest);
  lemma_adjust v el integer boolean rest
let lemma_head_expr (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (x y u tail i:expr)
  : Lemma (requires model v el integer boolean /\ S.view x=S.Concat [u;tail] /\
      S.Unit? (S.view u) /\ get_sort x=get_sort y /\
      (S.number i=Some 1 \/ S.zero i))
          (ensures J.semantic_index (v x) (v y) (integer i)==
            integer (if S.number i=Some 1 || distinct_heads x y
              then adjust (R.index tail y zero)
              else H.choose (C.predicate C.op_prefix y x) zero (adjust (R.index tail y zero)))) =
  lemma_constants v el integer boolean;
  lemma_unit_head v el integer boolean u tail x;
  lemma_tail_expr v el integer boolean tail y;
  if S.number i=Some 1 then (
    lemma_number v el integer boolean i 1;
    lemma_shift_word (v x) (v tail) (v y))
  else (
    lemma_number v el integer boolean i 0;
    lemma_head_word (v x) (v tail) (v y);
    if distinct_heads x y then lemma_distinct_prefix v el integer boolean x y
    else (
      lemma_prefix v el integer boolean y x;
      lemma_choose v el integer boolean (C.predicate C.op_prefix y x) zero
        (adjust (R.index tail y zero))))
let lemma_singleton_last_expr (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model v el integer boolean /\ S.sequence_sort (get_sort x) /\
      get_sort x=get_sort y /\ singleton x /\ singleton y)
          (ensures J.semantic_last (v x) (v y)==
            integer (H.choose (C.equal x y) zero failure)) =
  lemma_constants v el integer boolean;
  lemma_singleton v el integer boolean x;
  lemma_singleton v el integer boolean y;
  lemma_sequence_equal v el integer boolean x y;
  lemma_choose v el integer boolean (C.equal x y) zero failure;
  lemma_singleton_last_words (v x) (v y)
let lemma_rewrite (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr) =
  assert (integer e==R.meaning v integer e);
  match R.view e with
  | R.Index x y i ->
    lemma_index_shape e x y i;
    if S.view y=S.Empty then lemma_empty_needle_expr v el integer boolean x y i
    else if S.view x=S.Empty then lemma_empty_source_expr v el integer boolean x y i
    else if x=y then lemma_self_expr v el integer boolean x i
    else if singleton x && singleton y then lemma_singleton_index_expr v el integer boolean x y i
    else (match S.view x with
      | S.Concat [u;tail] -> lemma_head_expr v el integer boolean x y u tail i
      | _ -> ())
  | R.Last x y ->
    lemma_last_shape e x y;
    lemma_singleton_last_expr v el integer boolean x y
  | _ -> ()

let rec lemma_length (#a:Type) (el:expr -> GTot a) (xs:list expr)
  : Lemma (Q.len (G.denote el xs)==Q.len xs) =
  match xs with [] -> () | _::rest -> lemma_length el rest
let lemma_value (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (e:expr) (n:int)
  : Lemma (requires model v el integer boolean /\ value e=Some n)
          (ensures integer e==n) =
  match R.view e with
  | R.Last x y ->
    (match G.evaluate 16 x,G.evaluate 16 y with
     | Some [a;b;c],Some [d] ->
       G.lemma_evaluate v el integer boolean 16 x [a;b;c];
       G.lemma_evaluate v el integer boolean 16 y [d];
       assert (integer e==R.meaning v integer e);
       lemma_middle_last (el a) (el b) (el c)
     | _ -> ())
  | _ ->
    (match S.number e with
     | Some k -> lemma_number v el integer boolean e k
     | _ ->
       (match C.integer_view e with
        | C.Length x ->
          (match G.evaluate 16 x with
           | Some xs ->
             G.lemma_evaluate v el integer boolean 16 x xs;
             lemma_length el xs;
             assert (integer e==C.integer_meaning v integer e)
           | _ -> ())
        | _ -> ()))
let lemma_markers (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model v el integer boolean /\ marker_check x y)
          (ensures integer x==integer y) =
  match R.view x,R.view y with
  | R.Index a p i,R.Index b q j ->
    (match G.evaluate 16 p with
     | Some [c] ->
       G.lemma_evaluate v el integer boolean 16 p [c];
       W.lemma_clear v el integer boolean 16 c a;
       W.lemma_clear v el integer boolean 16 c b;
       lemma_number v el integer boolean i 0;
       lemma_number v el integer boolean j 0;
       lemma_zero (v a) [el c];
       lemma_zero (v b) [el c];
       lemma_marker_first (el c) (v a);
       lemma_marker_first (el c) (v b);
       assert (integer x==R.meaning v integer x);
       assert (integer y==R.meaning v integer y)
     | _ -> ())
  | _ -> ()
let lemma_check_values (#a:eqtype) (v:expr -> GTot (Q.seq a))
    (el:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr) =
  if rewrite x=Some y then lemma_rewrite v el integer boolean x y
  else if rewrite y=Some x then lemma_rewrite v el integer boolean y x
  else if marker_check x y then lemma_markers v el integer boolean x y
  else match value x with
    | Some n ->
      lemma_value v el integer boolean x n;
      lemma_value v el integer boolean y n
    | _ -> ()
let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (sequence:expr -> GTot (Q.seq a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (project:(s:sort -> V.value base sigma s -> GTot int)) (x y:expr) =
  lemma_check_values sequence element integer boolean x y
