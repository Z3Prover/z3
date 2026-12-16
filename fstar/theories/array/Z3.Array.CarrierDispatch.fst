module Z3.Array.CarrierDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module L = FStar.List.Tot
module A = Z3.Array.Syntax
module P = Z3.Array.PrimitiveDispatch
module F = Z3.Array.FunctionDispatch
module N = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope
module ID = FStar.IndefiniteDescription

let index (#i:Type0) (m:model i) (env:list i) (e:expr) : GTot i =
  match e with
  | Var n _ -> (match F.lookup n env with Some q -> q | None -> m.indices e)
  | _ -> m.indices e

let rec number (#i:Type0) (s:sort) (m:model i) (env:list i) (e:expr)
  : GTot int (decreases e) =
  if get_sort e <> N.int_s then F.number m.integers [] e
  else match P.literal e with
  | Some n -> n
  | None ->
    (match select_parts s e, conditional_parts s e with
     | Some (a, k), _ -> read s m env a (index m env k)
     | _, Some (k, j, a, b) ->
       if ID.strong_excluded_middle (index m env k == index m env j)
       then number s m env a else number s m env b
     | _, _ -> F.number m.integers [] e)

and read (#i:Type0) (s:sort) (m:model i) (env:list i) (e:expr) (q:i)
  : GTot int (decreases e) =
  if get_sort e <> array_sort s then m.arrays e q
  else match e with
  | Quantifier Lambda_k [t] r body ->
    if t = s && r = array_sort s then number s m (q :: env) body else m.arrays e q
  | _ ->
    (match store_parts s e, constant_parts s e with
     | Some (a, k, v), _ ->
       if ID.strong_excluded_middle (q == index m env k)
       then number s m env v else read s m env a q
     | _, Some v -> number s m env v
     | _, _ -> m.arrays e q)

let truth (#i:Type0) (s:sort) (m:model i) (env:list i) (e:expr) : GTot bool =
  match A.equality_parts e with
  | Some (a, b) ->
    if get_sort a = array_sort s then
      ID.strong_excluded_middle (forall (q:i). read s m env a q == read s m env b q)
    else if get_sort a = N.int_s then number s m env a = number s m env b
    else if get_sort a = s then ID.strong_excluded_middle (index m env a == index m env b)
    else m.booleans e
  | None ->
    (match e with
     | Quantifier Forall_k [t] r body ->
       if t <> s || r <> bool_sort then m.booleans e
       else (match F.int_equality body with
             | Some (a, b) ->
               ID.strong_excluded_middle
                 (forall (q:i). number s m (q :: env) a == number s m (q :: env) b)
             | None -> m.booleans e)
     | _ -> m.booleans e)

let evaluate_key (#i:Type0) (m:model i) (env:list i) (q:i) (k:key) : GTot i =
  match k with
  | Point -> q
  | Bound n -> (match F.lookup n env with Some x -> x | None -> m.witness)
  | Atom e -> m.indices e

let rec evaluate_keys (#i:Type0) (m:model i) (env:list i) (q:i) (ks:list key)
  : GTot (list i) (decreases ks) =
  match ks with
  | [] -> []
  | k :: rest -> evaluate_key m env q k :: evaluate_keys m env q rest

let rec evaluate (#i:Type0) (m:model i) (env:list i) (q:i) (n:normal)
  : GTot int (decreases n) =
  match n with
  | Literal k -> k
  | Scalar e -> F.number m.integers [] e
  | IfEqual a b t u ->
    if ID.strong_excluded_middle (evaluate_key m env q a == evaluate_key m env q b)
    then evaluate m env q t else evaluate m env q u

let rec lemma_lookup (#i:Type0) (m:model i) (env:list i) (q:i)
                     (ks:list key) (n:nat) (k:key)
  : Lemma (requires F.lookup n ks == Some k)
          (ensures F.lookup n (evaluate_keys m env q ks) == Some (evaluate_key m env q k))
          (decreases ks) =
  match ks with
  | [] -> ()
  | _ :: rest -> if n <> 0 then lemma_lookup m env q rest (n - 1) k

let lemma_index (#i:Type0) (s:sort) (m:model i) (env:list i) (q:i)
                (e:expr) (ks:list key) (k:key)
  : Lemma (requires normalize_index s e ks == Some k)
          (ensures index m (evaluate_keys m env q ks) e == evaluate_key m env q k) =
  match e with
  | Var n _ -> lemma_lookup m env q ks n k
  | _ -> ()

let rec lemma_number (#i:Type0) (s:sort) (m:model i) (env:list i) (q:i)
                     (e:expr) (ks:list key) (n:normal)
  : Lemma (requires normalize_number s e ks == Some n)
          (ensures number s m (evaluate_keys m env q ks) e == evaluate m env q n)
          (decreases e) =
  match P.literal e with
  | Some _ -> ()
  | None ->
    (match select_parts s e, conditional_parts s e with
     | Some (a, k), _ ->
       let key = Some?.v (normalize_index s k ks) in
       lemma_index s m env q k ks key;
       lemma_read s m env q a ks key n
     | _, Some (k, j, a, b) ->
       let x = Some?.v (normalize_index s k ks) in
       let y = Some?.v (normalize_index s j ks) in
       let t = Some?.v (normalize_number s a ks) in
       let u = Some?.v (normalize_number s b ks) in
       lemma_index s m env q k ks x;
       lemma_index s m env q j ks y;
       lemma_number s m env q a ks t;
       lemma_number s m env q b ks u
     | _, _ -> ())

and lemma_read (#i:Type0) (s:sort) (m:model i) (env:list i) (q:i)
               (e:expr) (ks:list key) (key:key) (n:normal)
  : Lemma (requires normalize_read s e ks key == Some n)
          (ensures read s m (evaluate_keys m env q ks) e (evaluate_key m env q key) ==
                   evaluate m env q n)
          (decreases e) =
  match e with
  | Quantifier Lambda_k [_] _ body -> lemma_number s m env q body (key :: ks) n
  | _ ->
    (match store_parts s e, constant_parts s e with
     | Some (a, k, v), _ ->
       let j = Some?.v (normalize_index s k ks) in
       let w = Some?.v (normalize_number s v ks) in
       let base = Some?.v (normalize_read s a ks key) in
       lemma_index s m env q k ks j;
       lemma_number s m env q v ks w;
       lemma_read s m env q a ks key base
     | _, Some v -> lemma_number s m env q v ks n
     | _, _ -> ())

let lemma_initial_env (#i:Type0) (s:sort) (m:model i) (scope:list sort) (env:list i) (q:i)
  : Lemma (requires valid_scope s scope /\ L.length env == L.length scope)
          (ensures evaluate_keys m env q (initial_env scope) == env) =
  match scope, env with
  | [], [] -> ()
  | [_], [_] -> ()
  | _, _ -> ()

let lemma_predicate (#i:Type0) (s:sort) (m:model i) (scope:list sort)
                    (env:list i) (e:expr) (x y:normal)
  : Lemma (requires valid_scope s scope /\ L.length env == L.length scope /\
                    normalize_predicate s e (initial_env scope) == Some (x, y))
          (ensures truth s m env e <==>
                   (forall (q:i). evaluate m env q x == evaluate m env q y)) =
  let ks = initial_env scope in
  match A.equality_parts e with
  | Some (a, b) ->
    if get_sort a = array_sort s then (
      let point (q:i)
        : Lemma (read s m env a q == evaluate m env q x /\
                 read s m env b q == evaluate m env q y) =
        lemma_initial_env s m scope env q;
        lemma_read s m env q a ks Point x;
        lemma_read s m env q b ks Point y in
      FStar.Classical.forall_intro point)
    else (
      let point (q:i)
        : Lemma (number s m env a == evaluate m env q x /\
                 number s m env b == evaluate m env q y) =
        lemma_initial_env s m scope env q;
        lemma_number s m env q a ks x;
        lemma_number s m env q b ks y in
      FStar.Classical.forall_intro point;
      point m.witness)
  | None ->
    (match e with
     | Quantifier Forall_k [_] _ body ->
       let a, b = Some?.v (F.int_equality body) in
       let point (q:i)
         : Lemma (number s m (q :: env) a == evaluate m env q x /\
                  number s m (q :: env) b == evaluate m env q y) =
         lemma_initial_env s m scope env q;
         lemma_number s m env q a (Point :: ks) x;
         lemma_number s m env q b (Point :: ks) y in
       FStar.Classical.forall_intro point
     | _ -> ())

let lemma_check_at (#i:Type0) (s:sort) (m:model i) (scope:list sort)
                   (env:list i) (a b:expr) =
  let ks = initial_env scope in
  if get_sort a = N.int_s then (
    let x = Some?.v (normalize_number s a ks) in
    let y = Some?.v (normalize_number s b ks) in
    lemma_initial_env s m scope env m.witness;
    lemma_number s m env m.witness a ks x;
    lemma_number s m env m.witness b ks y)
  else if get_sort a = array_sort s then (
    let x = Some?.v (normalize_read s a ks Point) in
    let y = Some?.v (normalize_read s b ks Point) in
    let point (q:i) : Lemma (read s m env a q == read s m env b q) =
      lemma_initial_env s m scope env q;
      lemma_read s m env q a ks Point x;
      lemma_read s m env q b ks Point y in
    FStar.Classical.forall_intro point)
  else (
    let x, y = Some?.v (normalize_predicate s a ks) in
    let u, v = Some?.v (normalize_predicate s b ks) in
    lemma_predicate s m scope env a x y;
    lemma_predicate s m scope env b u v;
    assert ((forall (q:i). evaluate m env q x == evaluate m env q y) <==>
            (forall (q:i). evaluate m env q u == evaluate m env q v)))

let lemma_check_in (#i:Type0) (s:sort) (m:model i) (scope:list sort)
                   (env:list i) (a b:expr) =
  lemma_check_at s m scope env a b

let lemma_singleton_store (s:sort) (m:model unit) (env:list unit) (e:expr) (a k v:child e) =
  let point (q:unit) : Lemma (read s m env e q == number s m env v) =
    match e with
    | App _ [_; _; _] -> ()
    | _ -> () in
  FStar.Classical.forall_intro point
