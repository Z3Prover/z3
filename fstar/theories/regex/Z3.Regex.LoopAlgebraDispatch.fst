module Z3.Regex.LoopAlgebraDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module K = Z3.Regex.LoopDispatch
module A = Z3.Regex.AlgebraDispatch
module M = Z3.Regex.MembershipDispatch
module G = Z3.Seq.GroundDispatch
module R = Z3.Regex.Semantics
module V = Z3.Datatype.Value
module W = Z3.Regex.Rewrites
module Q = Z3.Seq.Semantics
module Classical = FStar.Classical

let within (lo:nat) (hi:option nat) (n:nat) : prop =
  lo <= n /\ (match hi with Some h -> n <= h | _ -> True)
let valid_bounds (lo:nat) (hi:option nat) : prop =
  match hi with Some h -> lo <= h | _ -> True
let runs (#a:eqtype) (l:R.lang a) (lo:nat) (hi:option nat) : R.lang a =
  fun w -> exists (n:nat{within lo hi n}). R.mem w (R.re_pow l n)
let intro_run (#a:eqtype) (l:R.lang a) (lo:nat) (hi:option nat)
    (w:list a) (n:nat)
  : Lemma (requires within lo hi n /\ R.mem w (R.re_pow l n))
          (ensures R.mem w (runs l lo hi)) =
  Classical.exists_intro (fun (i:nat{within lo hi i}) -> R.mem w (R.re_pow l i)) n
let elim_run (#a:eqtype) (l:R.lang a) (lo:nat) (hi:option nat)
    (w:list a) (goal:prop)
    (f:(n:nat{within lo hi n} -> Lemma (requires R.mem w (R.re_pow l n)) (ensures goal)))
  : Lemma (requires R.mem w (runs l lo hi)) (ensures goal) =
  Classical.exists_elim goal #(n:nat{within lo hi n})
    #(fun n -> R.mem w (R.re_pow l n)) () (fun n -> f n)

let left_count (hi:option nat) (m n:nat) : int =
  match hi with Some h -> if n <= h+m then n-m else h | _ -> n-m
let lemma_split_count (lo:nat) (hi:option nat) (m:nat) (k:option nat) (n:nat)
  : Lemma (requires valid_bounds lo hi /\ valid_bounds m k /\ within (lo+m) (upper_sum hi k) n)
          (ensures (let i = left_count hi m n in
                   0 <= i /\ i <= n /\ within lo hi i /\ within m k (n-i))) =
  match hi, k with Some _, Some _ -> () | Some _, None -> () | None, _ -> ()

let lemma_runs_forward (#a:eqtype) (l:R.lang a)
    (lo:nat) (hi:option nat) (m:nat) (k:option nat) (w:list a)
  : Lemma (requires R.mem w (R.re_concat (runs l lo hi) (runs l m k)))
          (ensures R.mem w (runs l (lo+m) (upper_sum hi k))) =
  let goal = R.mem w (runs l (lo+m) (upper_sum hi k)) in
  R.elim_concat (runs l lo hi) (runs l m k) w goal (fun u v ->
    elim_run l lo hi u goal (fun i ->
      elim_run l m k v goal (fun j ->
        W.lemma_pow_concat_intro l i j u v;
        intro_run l (lo+m) (upper_sum hi k) w (i+j))))

let lemma_runs_backward (#a:eqtype) (l:R.lang a)
    (lo:nat) (hi:option nat) (m:nat) (k:option nat) (w:list a)
  : Lemma (requires valid_bounds lo hi /\ valid_bounds m k /\
                   R.mem w (runs l (lo+m) (upper_sum hi k)))
          (ensures R.mem w (R.re_concat (runs l lo hi) (runs l m k))) =
  let goal = R.mem w (R.re_concat (runs l lo hi) (runs l m k)) in
  elim_run l (lo+m) (upper_sum hi k) w goal (fun n ->
    lemma_split_count lo hi m k n;
    let i = left_count hi m n in
    let j = n-i in
    W.lemma_pow_add l i j;
    R.elim_concat (R.re_pow l i) (R.re_pow l j) w goal (fun u v ->
      intro_run l lo hi u i;
      intro_run l m k v j;
      R.intro_concat (runs l lo hi) (runs l m k) w u v))

let lemma_runs_concat (#a:eqtype) (l:R.lang a)
    (lo:nat) (hi:option nat) (m:nat) (k:option nat)
  : Lemma (requires valid_bounds lo hi /\ valid_bounds m k)
          (ensures R.equiv (R.re_concat (runs l lo hi) (runs l m k))
                           (runs l (lo+m) (upper_sum hi k))) =
  let proof (w:list a)
    : Lemma (R.mem w (R.re_concat (runs l lo hi) (runs l m k)) <==>
             R.mem w (runs l (lo+m) (upper_sum hi k))) =
    Classical.move_requires (lemma_runs_forward l lo hi m k) w;
    Classical.move_requires (lemma_runs_backward l lo hi m k) w
  in Classical.forall_intro proof

let lemma_runs_bounded (#a:eqtype) (l:R.lang a) (lo hi:nat)
  : Lemma (R.equiv (R.re_loop l lo hi) (runs l lo (Some hi))) = ()
let lemma_runs_exact (#a:eqtype) (l:R.lang a) (n:nat)
  : Lemma (R.equiv (R.re_pow l n) (runs l n (Some n))) = ()
let lemma_runs_star (#a:eqtype) (l:R.lang a)
  : Lemma (R.equiv (R.re_star l) (runs l 0 None)) = ()
let lemma_runs_lower (#a:eqtype) (l:R.lang a) (lo:nat)
  : Lemma (R.equiv (R.re_loop_lo l lo) (runs l lo None)) =
  lemma_runs_exact l lo;
  lemma_runs_star l;
  W.lemma_concat_congr (R.re_pow l lo) (R.re_star l) (runs l lo (Some lo)) (runs l 0 None);
  lemma_runs_concat l lo (Some lo) 0 None
let lemma_runs_one (#a:eqtype) (l:R.lang a)
  : Lemma (R.equiv l (runs l 1 (Some 1))) =
  lemma_runs_exact l 1;
  R.lemma_concat_unit_r l

let lemma_concat_union (#a:eqtype) (p q z:R.lang a)
  : Lemma (R.equiv (R.re_concat p (R.re_union q z))
                   (R.re_union (R.re_concat p q) (R.re_concat p z))) =
  let forward (w:list a)
    : Lemma (requires R.mem w (R.re_concat p (R.re_union q z)))
            (ensures R.mem w (R.re_union (R.re_concat p q) (R.re_concat p z))) =
    let goal = R.mem w (R.re_union (R.re_concat p q) (R.re_concat p z)) in
    R.elim_concat p (R.re_union q z) w goal (fun u v ->
      let left () : Lemma (requires R.mem v q) (ensures goal) =
        R.intro_concat p q w u v in
      let right () : Lemma (requires R.mem v z) (ensures goal) =
        R.intro_concat p z w u v in
      Classical.move_requires left (); Classical.move_requires right ())
  in
  let backward (w:list a)
    : Lemma (requires R.mem w (R.re_union (R.re_concat p q) (R.re_concat p z)))
            (ensures R.mem w (R.re_concat p (R.re_union q z))) =
    let goal = R.mem w (R.re_concat p (R.re_union q z)) in
    let left () : Lemma (requires R.mem w (R.re_concat p q)) (ensures goal) =
      R.elim_concat p q w goal (fun u v -> R.intro_concat p (R.re_union q z) w u v) in
    let right () : Lemma (requires R.mem w (R.re_concat p z)) (ensures goal) =
      R.elim_concat p z w goal (fun u v -> R.intro_concat p (R.re_union q z) w u v) in
    Classical.move_requires left (); Classical.move_requires right ()
  in
  let proof (w:list a)
    : Lemma (R.mem w (R.re_concat p (R.re_union q z)) <==>
             R.mem w (R.re_union (R.re_concat p q) (R.re_concat p z))) =
    Classical.move_requires forward w; Classical.move_requires backward w
  in Classical.forall_intro proof

let lemma_prefix_union (#a:eqtype) (l k:R.lang a)
  : Lemma (R.equiv (R.re_concat R.re_full (R.re_union (R.re_concat R.re_full l) k))
                   (R.re_union (R.re_concat R.re_full l) (R.re_concat R.re_full k))) =
  lemma_concat_union R.re_full (R.re_concat R.re_full l) k;
  R.lemma_concat_assoc_lang R.re_full R.re_full l;
  W.lemma_concat_full_full #a;
  W.lemma_concat_congr (R.re_concat R.re_full R.re_full) l R.re_full l

let lemma_suffix_closed (#a:eqtype) (l:R.lang a)
  : Lemma (R.equiv (R.re_concat (R.re_concat l R.re_full) R.re_full)
                   (R.re_concat l R.re_full)) =
  R.lemma_concat_assoc_lang l R.re_full R.re_full;
  W.lemma_concat_full_full #a;
  W.lemma_concat_congr l (R.re_concat R.re_full R.re_full) l R.re_full

let lemma_suffix_inter (#a:eqtype) (l k:R.lang a)
  : Lemma (R.equiv
      (R.re_concat (R.re_inter (R.re_concat l R.re_full) (R.re_concat k R.re_full)) R.re_full)
      (R.re_inter (R.re_concat l R.re_full) (R.re_concat k R.re_full))) =
  let p = R.re_concat l R.re_full in
  let q = R.re_concat k R.re_full in
  lemma_suffix_closed l; lemma_suffix_closed k;
  let forward (w:list a)
    : Lemma (requires R.mem w (R.re_concat (R.re_inter p q) R.re_full))
            (ensures R.mem w (R.re_inter p q)) =
    R.elim_concat (R.re_inter p q) R.re_full w (R.mem w (R.re_inter p q)) (fun u v ->
      R.intro_concat p R.re_full w u v;
      R.intro_concat q R.re_full w u v)
  in
  let backward (w:list a)
    : Lemma (requires R.mem w (R.re_inter p q))
            (ensures R.mem w (R.re_concat (R.re_inter p q) R.re_full)) =
    R.lemma_concat_empty_r w;
    R.intro_concat (R.re_inter p q) R.re_full w w []
  in
  let proof (w:list a)
    : Lemma (R.mem w (R.re_concat (R.re_inter p q) R.re_full) <==>
             R.mem w (R.re_inter p q)) =
    Classical.move_requires forward w; Classical.move_requires backward w
  in Classical.forall_intro proof

let lemma_node (#a:eqtype) (v:expr -> GTot (R.lang a)) (e:expr)
  : Lemma (requires A.model v /\ K.model v)
          (ensures v e == S.meaning (S.view e) v /\ v e == K.meaning v e /\
                   (A.allchar e ==> v e == R.re_allchar)) = ()

let lemma_repetition (#a:eqtype) (v:expr -> GTot (R.lang a))
    (r e:expr) (lo:nat) (hi:option nat)
  : Lemma (requires A.model v /\ K.model v /\ repetition r e == Some (lo, hi))
          (ensures valid_bounds lo hi /\ R.equiv (v e) (runs (v r) lo hi)) =
  lemma_node v e;
  if e = r then lemma_runs_one (v r) else
  match K.view e with
  | K.Bounded _ n m -> lemma_runs_bounded (v r) n m
  | K.Unbounded _ n -> lemma_runs_lower (v r) n
  | _ -> lemma_runs_star (v r)

let lemma_result (#a:eqtype) (v:expr -> GTot (R.lang a))
    (r:expr) (lo:nat) (hi:option nat)
  : Lemma (requires A.model v /\ K.model v /\ S.regex_sort (get_sort r))
          (ensures R.equiv (v (repeat_expr r lo hi)) (runs (v r) lo hi)) =
  let out = repeat_expr r lo hi in
  lemma_node v out;
  match hi with
  | Some h -> assert (K.view out == K.Bounded r lo h); lemma_runs_bounded (v r) lo h
  | None -> assert (K.view out == K.Unbounded r lo); lemma_runs_lower (v r) lo

let lemma_combine_shape (e x y r:expr) (lo:nat) (hi:option nat) (m:nat) (n:option nat)
  : Lemma (requires view e == Combine x y r lo hi m n)
          (ensures S.view e == S.Concat x y /\ S.regex_sort (get_sort r) /\
                   repetition r x == Some (lo, hi) /\ repetition r y == Some (m, n)) = ()

let lemma_combine (#a:eqtype) (v:expr -> GTot (R.lang a))
    (e out x y r:expr) (lo:nat) (hi:option nat) (m:nat) (n:option nat)
  : Lemma (requires A.model v /\ K.model v /\
                   view e == Combine x y r lo hi m n /\ rewrite e == Some out)
          (ensures R.equiv (v e) (v out)) =
  lemma_combine_shape e x y r lo hi m n;
  lemma_node v e;
  lemma_repetition v r x lo hi;
  lemma_repetition v r y m n;
  W.lemma_concat_congr (v x) (v y) (runs (v r) lo hi) (runs (v r) m n);
  lemma_runs_concat (v r) lo hi m n;
  lemma_result v r (lo+m) (upper_sum hi n)

let lemma_prefix (#a:eqtype) (v:expr -> GTot (R.lang a)) (e out u r b:expr)
  : Lemma (requires A.model v /\ K.model v /\ view e == PrefixUnion u r b /\ rewrite e == Some out)
          (ensures R.equiv (v e) (v out)) =
  lemma_node v e; lemma_node v out; lemma_node v u;
  match S.view e with
  | S.Concat f z ->
    lemma_node v f; lemma_node v z;
    (match S.view u with S.Concat g _ -> lemma_node v g | _ -> ());
    (match S.view out with
     | S.Union _ t ->
       lemma_node v t;
       (match S.view t with S.Concat g _ -> lemma_node v g | _ -> ())
     | _ -> ());
    lemma_prefix_union (v r) (v b)
  | _ -> ()

let lemma_suffix_shape (e out u z r q:expr)
  : Lemma (requires view e == SuffixInter u z r q /\ rewrite e == Some out)
          (ensures S.view out == S.Inter u z /\
            (match S.view e with
             | S.Concat t f -> S.view t == S.Inter u z /\ S.view f == S.Full
             | _ -> False) /\
            (match S.view u with S.Concat p f -> p == r /\ S.view f == S.Full | _ -> False) /\
            (match S.view z with S.Concat p f -> p == q /\ S.view f == S.Full | _ -> False)) = ()

let lemma_suffix (#a:eqtype) (v:expr -> GTot (R.lang a)) (e out u z r q:expr)
  : Lemma (requires A.model v /\ K.model v /\ view e == SuffixInter u z r q /\ rewrite e == Some out)
          (ensures R.equiv (v e) (v out)) =
  lemma_suffix_shape e out u z r q;
  lemma_node v e; lemma_node v out; lemma_node v u; lemma_node v z;
  (match S.view e with
   | S.Concat t f -> lemma_node v t; lemma_node v f
   | _ -> ());
  (match S.view u with S.Concat _ f -> lemma_node v f | _ -> ());
  (match S.view z with S.Concat _ f -> lemma_node v f | _ -> ());
  lemma_suffix_inter (v r) (v q)

let lemma_nonempty (#a:eqtype) (word:expr -> GTot (list a)) (v:expr -> GTot (R.lang a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool) (e:expr)
  : Lemma (requires model word v element integer boolean /\ nonempty_word e)
          (ensures forall w. R.mem w (v e) ==> w <> []) =
  match M.singleton e with
  | Some x ->
    (match G.evaluate 16 x with
     | Some xs ->
       G.lemma_evaluate word element integer boolean 16 x xs;
       (match xs with _::_ -> () | _ -> ())
     | _ -> ())
  | _ -> ()

let lemma_nonempty_language (#a:eqtype) (v:expr -> GTot (R.lang a)) (e:expr)
  : Lemma (requires A.model v /\ K.model v /\ nonempty_language e)
          (ensures forall w. R.mem w (v e) <==> w <> []) =
  lemma_node v e;
  match S.view e with
  | S.Plus x -> lemma_node v x; W.lemma_plus_allchar_eq_nonempty #a
  | _ -> ()

let lemma_word_shape (e out x y:expr)
  : Lemma (requires rewrite e == Some out /\
                   (view e == UnionWord x y \/ view e == InterWord x y))
          (ensures nonempty_language x /\ nonempty_word y /\
            ((S.view e == S.Union x y /\ out == x) \/
             (S.view e == S.Inter x y /\ out == y))) = ()

let lemma_absorb (#a:eqtype) (l k:R.lang a)
  : Lemma (requires (forall w. R.mem w k ==> R.mem w l))
          (ensures R.equiv (R.re_union l k) l /\ R.equiv (R.re_inter l k) k) = ()

let lemma_word (#a:eqtype) (word:expr -> GTot (list a)) (v:expr -> GTot (R.lang a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out x y:expr)
  : Lemma (requires model word v element integer boolean /\ rewrite e == Some out /\
                   (view e == UnionWord x y \/ view e == InterWord x y))
          (ensures R.equiv (v e) (v out)) =
  lemma_word_shape e out x y;
  lemma_node v e;
  lemma_nonempty word v element integer boolean y;
  lemma_nonempty_language v x;
  lemma_absorb (v x) (v y)

let lemma_rewrite (#a:eqtype) (word:expr -> GTot (list a)) (v:expr -> GTot (R.lang a))
    (element:expr -> GTot a) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e out:expr)
  : Lemma (requires model word v element integer boolean /\ rewrite e == Some out)
          (ensures R.equiv (v e) (v out)) =
  match view e with
  | Combine x y r lo hi m n -> lemma_combine v e out x y r lo hi m n
  | PrefixUnion u r b -> lemma_prefix v e out u r b
  | SuffixInter u z r q -> lemma_suffix v e out u z r q
  | UnionWord x y | InterWord x y -> lemma_word word v element integer boolean e out x y
  | Other -> ()

let lemma_check_language (#a:eqtype) (word:expr -> GTot (list a))
    (v:expr -> GTot (R.lang a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires model word v element integer boolean /\ check x y)
          (ensures R.equiv (v x) (v y)) =
  if rewrite x = Some y then lemma_rewrite word v element integer boolean x y
  else lemma_rewrite word v element integer boolean y x

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang a)))
    (word:expr -> GTot (list a)) (element:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (x y:expr)
  : Lemma (requires check x y /\
      model word (S.typed_language sigma i rho project) element integer boolean /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.regex_sort s /\ R.equiv (project s u) (project s v) ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y) =
  lemma_check_language word (S.typed_language sigma i rho project) element integer boolean x y
