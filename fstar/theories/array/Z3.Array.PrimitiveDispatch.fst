module Z3.Array.PrimitiveDispatch

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10"

open Z3.Ast.Syntax
module A = Z3.Array.Syntax
module N = Z3.Arith.Linear.Syntax
module C = Z3.Proof.Clause
module D = Z3.Ast.Scope
module ID = FStar.IndefiniteDescription

#push-options "--ifuel 1"
let rec number (m:interpretation) (e:expr) : GTot int (decreases e) =
  match literal e with
  | Some n -> n
  | None ->
    (match e with
     | App f [a; k] ->
       if A.select_app f a k && get_sort a = int_array
       then read m a (number m k) else m.scalar e
     | App f [c; t; u] ->
       if A.ite_parts e = Some (c, t, u) && get_sort t = N.int_s
       then (if truth m c then number m t else number m u)
       else m.scalar e
     | _ -> m.scalar e)

and read (m:interpretation) (e:expr) (q:int) : GTot int (decreases e) =
  match e with
  | App f [a; k; v] ->
    if A.store_app f a k v && get_sort a = int_array
    then (if number m k = q then number m v else read m a q)
    else m.array e q
  | App f [v] ->
    if f.range = int_array && A.const_array f v then number m v else m.array e q
  | _ -> m.array e q

and truth (m:interpretation) (e:expr) : GTot bool (decreases e) =
  match e with
  | App f [a; b] ->
    if conjunction_parts e = Some (a, b) then truth m a && truth m b
    else if A.equality_parts e = Some (a, b) then
      if get_sort a = N.int_s then number m a = number m b
      else if get_sort a = int_array then
        ID.strong_excluded_middle (forall (q:int). read m a q == read m b q)
      else m.boolean e
    else m.boolean e
  | _ -> m.boolean e
#pop-options

let lemma_literal (m:interpretation) (e:expr) (n:int) = ()

let lemma_select (m:interpretation) (e a k:expr) =
  match e with App _ [_; _] -> () | _ -> ()

let lemma_store (m:interpretation) (e a k v:expr) (q:int) =
  match e with App _ [_; _; _] -> () | _ -> ()

let lemma_constant (m:interpretation) (e v:expr) (q:int) =
  match e with App _ [_] -> () | _ -> ()

let lemma_ite (m:interpretation) (e c t u:expr) =
  match e with App _ [_; _; _] -> () | _ -> ()

let lemma_equality (m:interpretation) (e a b:expr) =
  match e with App _ [_; _] -> () | _ -> ()

let lemma_conjunction (m:interpretation) (e a b:expr) =
  match e with App _ [_; _] -> () | _ -> ()

let lemma_different (m:interpretation) (a b:expr)
  : Lemma (requires different a b) (ensures number m a <> number m b) =
  let x = Some?.v (literal a) in
  let y = Some?.v (literal b) in
  lemma_literal m a x;
  lemma_literal m b y

let lemma_select_shape (a k:expr)
  : Lemma (requires get_sort a == int_array /\ get_sort k == N.int_s)
          (ensures select_parts (select a k) == Some (a, k)) = ()

let lemma_store_shape (a k v:expr)
  : Lemma (requires get_sort a == int_array /\ get_sort k == N.int_s /\ get_sort v == N.int_s)
          (ensures store_parts (store a k v) == Some (a, k, v)) = ()

let lemma_read_contract (m:interpretation) (s t:expr)
  : Lemma (requires read_contract s == Some t)
          (ensures equivalent m s t) =
  let a, k = Some?.v (select_parts s) in
  lemma_select m s a k;
  match store_parts a with
  | Some (base, j, v) ->
    lemma_store m a base j v (number m k);
    if j <> k then (
      lemma_different m j k;
      lemma_select_shape base k;
      lemma_select m t base k)
  | None ->
    lemma_constant m a t (number m k)

let rec lemma_erase (m:interpretation) (fuel:nat) (a k b:expr) (q:int)
  : Lemma (requires erase fuel a k == Some b /\ q <> number m k)
          (ensures get_sort a == int_array /\ get_sort b == int_array /\
                   read m a q == read m b q)
          (decreases fuel) =
  let base, j, v = Some?.v (store_parts a) in
  lemma_store m a base j v q;
  if j <> k then (
    let c = Some?.v (erase (fuel - 1) base k) in
    lemma_erase m (fuel - 1) base k c q;
    lemma_store_shape c j v;
    lemma_store m b c j v q)

let lemma_store_contract_point (m:interpretation) (s t:expr) (q:int)
  : Lemma (requires store_contract s == Some t)
          (ensures get_sort s == int_array /\ get_sort t == int_array /\
                   read m s q == read m t q) =
  let a, k, v = Some?.v (store_parts s) in
  lemma_store m s a k v q;
  if select_parts v = Some (a, k) then (
    lemma_select m v a k)
  else if constant_parts a = Some v then (
    lemma_constant m a v q)
  else (
    let base = Some?.v (erase 64 a k) in
    if q <> number m k then lemma_erase m 64 a k base q
    else lemma_erase m 64 a k base (number m k + 1);
    lemma_store_shape base k v;
    lemma_store m t base k v q)

let lemma_store_contract (m:interpretation) (s t:expr)
  : Lemma (requires store_contract s == Some t) (ensures equivalent m s t) =
  let point (q:int) : Lemma (read m s q == read m t q) =
    lemma_store_contract_point m s t q in
  FStar.Classical.forall_intro point;
  lemma_store_contract_point m s t 0

let lemma_expanded (m:interpretation) (s t:expr)
  : Lemma (requires expanded s t) (ensures equivalent m s t) =
  let a, k = Some?.v (select_parts s) in
  let base, j, v = Some?.v (store_parts a) in
  let c, x, y = Some?.v (A.ite_parts t) in
  let u, w = Some?.v (A.equality_parts c) in
  lemma_select m s a k;
  lemma_store m a base j v (number m k);
  lemma_select m y base k;
  lemma_equality m c u w;
  lemma_ite m t c x y

let lemma_swapped_point (m:interpretation) (s t:expr) (q:int)
  : Lemma (requires swapped s t)
          (ensures get_sort s == int_array /\ get_sort t == int_array /\
                   read m s q == read m t q) =
  let a, k, v = Some?.v (store_parts s) in
  let b, j, w = Some?.v (store_parts t) in
  let base, j', w' = Some?.v (store_parts a) in
  let base', k', v' = Some?.v (store_parts b) in
  lemma_different m j k;
  lemma_store m s a k v q;
  lemma_store m t b j w q;
  lemma_store m a base j' w' q;
  lemma_store m b base' k' v' q

let lemma_swapped (m:interpretation) (s t:expr)
  : Lemma (requires swapped s t) (ensures equivalent m s t) =
  let point (q:int) : Lemma (read m s q == read m t q) =
    lemma_swapped_point m s t q in
  FStar.Classical.forall_intro point;
  lemma_swapped_point m s t 0

let lemma_constants (m:interpretation) (a b x y:expr)
  : Lemma (requires constant_parts a == Some x /\ constant_parts b == Some y)
          (ensures (same_array m a b <==> number m x == number m y)) =
  lemma_constant m a x 0;
  lemma_constant m b y 0;
  if number m x = number m y then (
    let point (q:int) : Lemma (read m a q == read m b q) =
      lemma_constant m a x q;
      lemma_constant m b y q in
    FStar.Classical.forall_intro point)

let lemma_stored (m:interpretation) (a base k v:expr)
  : Lemma (requires store_parts a == Some (base, k, v))
          (ensures (same_array m a base <==> read m base (number m k) == number m v)) =
  lemma_store m a base k v (number m k);
  if read m base (number m k) = number m v then (
    let point (q:int) : Lemma (read m a q == read m base q) =
      lemma_store m a base k v q in
    FStar.Classical.forall_intro point)

let lemma_stored_equality (m:interpretation) (a b t:expr)
  : Lemma (requires stored_equality a b t)
          (ensures get_sort a == int_array /\ get_sort b == int_array /\
                   get_sort t == bool_sort /\ (truth m t <==> same_array m a b)) =
  let base, k, v = Some?.v (store_parts a) in
  let x, y = Some?.v (A.equality_parts t) in
  if select_parts x = Some (base, k) then lemma_select m x base k
  else lemma_select m y base k;
  lemma_equality m t x y;
  lemma_stored m a base k v

let lemma_equal_stores (m:interpretation) (a b t:expr)
  : Lemma (requires equal_stores a b t)
          (ensures get_sort a == int_array /\ get_sort b == int_array /\
                   get_sort t == bool_sort /\ (truth m t <==> same_array m a b)) =
  let base, k, v = Some?.v (store_parts a) in
  let other, j, w = Some?.v (store_parts b) in
  let x, y = Some?.v (A.equality_parts t) in
  lemma_store m a base k v (number m k);
  lemma_store m b other j w (number m k);
  lemma_equality m t x y;
  if number m v = number m w then (
    let point (q:int) : Lemma (read m a q == read m b q) =
      lemma_store m a base k v q;
      lemma_store m b other j w q in
    FStar.Classical.forall_intro point)

let lemma_read_equality (m:interpretation) (e a b k:expr)
  : Lemma (requires read_equality e a b k)
          (ensures get_sort e == bool_sort /\
                   (truth m e <==> read m a (number m k) == read m b (number m k))) =
  let x, y = Some?.v (A.equality_parts e) in
  if select_parts x = Some (a, k) then (
    lemma_select m x a k;
    lemma_select m y b k)
  else (
    lemma_select m x b k;
    lemma_select m y a k);
  lemma_equality m e x y

let lemma_expanded_equal_stores (m:interpretation) (a b t:expr)
  : Lemma (requires expanded_equal_stores a b t)
          (ensures get_sort a == int_array /\ get_sort b == int_array /\
                   get_sort t == bool_sort /\ (truth m t <==> same_array m a b)) =
  let base, k, v = Some?.v (store_parts a) in
  let other, j, w = Some?.v (store_parts b) in
  let x, y = Some?.v (conjunction_parts t) in
  lemma_read_equality m x a b k;
  lemma_read_equality m y a b k;
  lemma_conjunction m t x y;
  lemma_store m a base k v (number m k);
  lemma_store m b other j w (number m k);
  assert (truth m t <==> number m v == number m w);
  if number m v = number m w then (
    let point (q:int) : Lemma (read m a q == read m b q) =
      lemma_store m a base k v q;
      lemma_store m b other j w q in
    FStar.Classical.forall_intro point)

let lemma_value_equality (m:interpretation) (e x y:expr)
  : Lemma (requires value_equality e x y)
          (ensures truth m e <==> number m x == number m y) =
  let a, b = Some?.v (A.equality_parts e) in
  lemma_equality m e a b

let lemma_constant_store_equality (m:interpretation) (a b t:expr)
  : Lemma (requires constant_store_equality a b t)
          (ensures get_sort a == int_array /\ get_sort b == int_array /\
                   get_sort t == bool_sort /\ (truth m t <==> same_array m a b)) =
  let base, k, v = Some?.v (store_parts a) in
  let w = Some?.v (constant_parts b) in
  let z = Some?.v (constant_parts base) in
  let x, y = Some?.v (conjunction_parts t) in
  if value_equality x w v then (
    lemma_value_equality m x w v;
    lemma_value_equality m y w z)
  else (
    lemma_value_equality m y w v;
    lemma_value_equality m x w z);
  lemma_conjunction m t x y;
  lemma_store m a base k v (number m k);
  lemma_constant m b w (number m k);
  let fresh = number m k + 1 in
  lemma_store m a base k v fresh;
  lemma_constant m base z fresh;
  lemma_constant m b w fresh;
  assert (truth m t <==> (number m w == number m v /\ number m w == number m z));
  if truth m t then (
    let point (q:int) : Lemma (read m a q == read m b q) =
      lemma_store m a base k v q;
      lemma_constant m base z q;
      lemma_constant m b w q in
    FStar.Classical.forall_intro point)

let lemma_equality_contract (m:interpretation) (s t:expr)
  : Lemma (requires equality_contract s t) (ensures equivalent m s t) =
  let a, b = Some?.v (A.equality_parts s) in
  lemma_equality m s a b;
  if equal_stores a b t then lemma_equal_stores m a b t
  else if expanded_equal_stores a b t then lemma_expanded_equal_stores m a b t
  else if constant_store_equality a b t then lemma_constant_store_equality m a b t
  else if constant_store_equality b a t then lemma_constant_store_equality m b a t
  else match constant_parts a, constant_parts b with
  | Some x, Some y ->
    if value_equality t x y then (
      let u, v = Some?.v (A.equality_parts t) in
      lemma_equality m t u v;
      lemma_constants m a b x y)
    else if stored_equality a b t then lemma_stored_equality m a b t
    else (
      lemma_stored_equality m b a t;
      assert (same_array m a b <==> same_array m b a))
  | _, _ ->
    if stored_equality a b t then lemma_stored_equality m a b t
    else (
      lemma_stored_equality m b a t;
      assert (same_array m a b <==> same_array m b a))

let lemma_directed (m:interpretation) (s t:expr)
  : Lemma (requires directed s t) (ensures equivalent m s t) =
  if read_contract s = Some t then lemma_read_contract m s t
  else if store_contract s = Some t then lemma_store_contract m s t
  else if expanded s t then lemma_expanded m s t
  else if swapped s t then lemma_swapped m s t
  else lemma_equality_contract m s t

let lemma_check (m:interpretation) (a b:expr) =
  if directed a b then lemma_directed m a b
  else (
    lemma_directed m b a;
    assert (same_array m a b <==> same_array m b a))
