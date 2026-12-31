module Z3.Array.FunctionDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module L = FStar.List.Tot
module A = Z3.Array.Syntax
module P = Z3.Array.PrimitiveDispatch
module N = Z3.Arith.Linear.Syntax
module D = Z3.Ast.Scope
module ID = FStar.IndefiniteDescription

let rec number (m:model) (env:list int) (e:expr) : GTot int (decreases e) =
  if get_sort e <> N.int_s then m.scalars e
  else match P.literal e with
  | Some n -> n
  | None ->
    (match e with
     | Var n _ -> (match lookup n env with Some v -> v | None -> m.scalars e)
     | App f xs ->
       (match function_id f with
        | Some i ->
          if sorts_match xs f.domain then m.functions i (numbers m env xs)
          else m.scalars e
        | None ->
          (match select_parts e, plus_parts e, conditional_parts e with
           | Some (a, k), _, _ -> read m env a (number m env k)
           | _, Some (a, b), _ -> number m env a + number m env b
           | _, _, Some (k, j, a, b) ->
             if number m env k = number m env j then number m env a else number m env b
           | _, _, _ -> m.scalars e))
     | _ -> m.scalars e)

and read (m:model) (env:list int) (e:expr) (q:int) : GTot int (decreases e) =
  if get_sort e <> int_array then m.arrays e q
  else match e with
  | Quantifier Lambda_k [s] r body ->
    if s = N.int_s && r = int_array then number m (q :: env) body else m.arrays e q
  | App f xs ->
    if not (sorts_match xs f.domain) then m.arrays e q
    else (match map_id f, as_array_id f, store_parts e, constant_parts e with
          | Some i, _, _, _ -> m.functions i (reads m env xs q)
          | _, Some i, _, _ -> m.functions i [q]
          | _, _, Some (a, k, v), _ ->
            if q = number m env k then number m env v else read m env a q
          | _, _, _, Some v -> number m env v
          | _, _, _, _ -> m.arrays e q)
  | _ -> m.arrays e q

and numbers (m:model) (env:list int) (es:list expr)
  : GTot (list int) (decreases es) =
  match es with [] -> [] | e :: rest -> number m env e :: numbers m env rest

and reads (m:model) (env:list int) (es:list expr) (q:int)
  : GTot (list int) (decreases es) =
  match es with [] -> [] | e :: rest -> read m env e q :: reads m env rest q

let truth (m:model) (e:expr) : GTot bool =
  match A.equality_parts e with
  | Some (a, b) ->
    if get_sort a = int_array then
      ID.strong_excluded_middle (forall (q:int). read m [] a q == read m [] b q)
    else if get_sort a = N.int_s then number m [] a = number m [] b
    else m.booleans e
  | None ->
    (match e with
     | Quantifier Forall_k [s] r body ->
       if s <> N.int_s || r <> bool_sort then m.booleans e
       else (match int_equality body with
             | Some (a, b) ->
               ID.strong_excluded_middle
                 (forall (q:int). number m [q] a == number m [q] b)
             | None -> m.booleans e)
     | _ -> m.booleans e)

let rec evaluate (m:model) (q:int) (n:normal) : GTot int (decreases n) =
  match n with
  | Literal k -> k
  | Index -> q
  | Scalar e -> m.scalars e
  | Read a k -> m.arrays a (evaluate m q k)
  | Apply i ns -> m.functions i (evaluate_args m q ns)
  | Plus a b -> evaluate m q a + evaluate m q b
  | IfEqual a b t u ->
    if evaluate m q a = evaluate m q b then evaluate m q t else evaluate m q u

and evaluate_args (m:model) (q:int) (ns:list normal)
  : GTot (list int) (decreases ns) =
  match ns with [] -> [] | n :: rest -> evaluate m q n :: evaluate_args m q rest

let lemma_arguments_nil (m:model) (q:int)
  : Lemma (evaluate_args m q [] == []) = ()

let lemma_arguments_cons (m:model) (q:int) (n:normal) (ns:list normal)
  : Lemma (evaluate_args m q (n :: ns) == evaluate m q n :: evaluate_args m q ns) = ()

let lemma_arguments_one (m:model) (q:int) (n:normal)
  : Lemma (evaluate_args m q [n] == [evaluate m q n]) =
  lemma_arguments_nil m q;
  lemma_arguments_cons m q n []

let lemma_arguments_two (m:model) (q:int) (a b:normal)
  : Lemma (evaluate_args m q [a; b] == [evaluate m q a; evaluate m q b]) =
  lemma_arguments_one m q b;
  lemma_arguments_cons m q a [b]

let lemma_if (m:model) (q:int) (a b t u:normal)
  : Lemma (evaluate m q (IfEqual a b t u) ==
           (if evaluate m q a = evaluate m q b then evaluate m q t else evaluate m q u)) = ()

let rec lemma_lookup (m:model) (q:int) (env:list normal) (i:nat) (n:normal)
  : Lemma (requires lookup i env == Some n)
          (ensures lookup i (evaluate_args m q env) == Some (evaluate m q n))
          (decreases env) =
  match env with
  | [] -> ()
  | _ :: rest -> if i <> 0 then lemma_lookup m q rest (i - 1) n

let rec lemma_distribute (m:model) (q:int) (fuel:nat) (i:int) (ns:list normal) (n:normal)
  : Lemma (requires distribute fuel i ns == Some n)
          (ensures evaluate m q n == m.functions i (evaluate_args m q ns))
          (decreases fuel) =
  match ns with
  | [IfEqual a b t u] ->
    let k = (fuel - 1) / 2 in
    let x = Some?.v (distribute k i [t]) in
    let y = Some?.v (distribute k i [u]) in
    lemma_distribute m q k i [t] x;
    lemma_distribute m q k i [u] y;
    assert (n == IfEqual a b x y);
    lemma_arguments_one m q (IfEqual a b t u);
    lemma_arguments_one m q t;
    lemma_arguments_one m q u;
    lemma_if m q a b t u;
    lemma_if m q a b x y
  | [IfEqual a b t u; v] ->
    let k = (fuel - 1) / 2 in
    let x = Some?.v (distribute k i [t; v]) in
    let y = Some?.v (distribute k i [u; v]) in
    lemma_distribute m q k i [t; v] x;
    lemma_distribute m q k i [u; v] y;
    assert (n == IfEqual a b x y);
    lemma_arguments_two m q (IfEqual a b t u) v;
    lemma_arguments_two m q t v;
    lemma_arguments_two m q u v;
    lemma_if m q a b t u;
    lemma_if m q a b x y
  | [v; IfEqual a b t u] ->
    let k = (fuel - 1) / 2 in
    let x = Some?.v (distribute k i [v; t]) in
    let y = Some?.v (distribute k i [v; u]) in
    lemma_distribute m q k i [v; t] x;
    lemma_distribute m q k i [v; u] y;
    assert (n == IfEqual a b x y);
    lemma_arguments_two m q v (IfEqual a b t u);
    lemma_arguments_two m q v t;
    lemma_arguments_two m q v u;
    lemma_if m q a b t u;
    lemma_if m q a b x y
  | _ -> ()

let rec lemma_number (m:model) (q:int) (e:expr) (env:list normal) (n:normal)
  : Lemma (requires normalize_number e env == Some n)
          (ensures number m (evaluate_args m q env) e == evaluate m q n)
          (decreases e) =
  match P.literal e with
  | Some _ -> ()
  | None ->
    (match e with
     | Var i _ -> lemma_lookup m q env i n
     | App f xs ->
       (match function_id f with
        | Some i ->
          let ns = Some?.v (normalize_numbers xs env) in
          lemma_numbers m q xs env ns;
          lemma_distribute m q 128 i ns n
        | None ->
          (match select_parts e, plus_parts e, conditional_parts e with
           | Some (a, k), _, _ ->
             let key = Some?.v (normalize_number k env) in
             lemma_number m q k env key;
             lemma_read m q a env key n
           | _, Some (a, b), _ ->
             let x = Some?.v (normalize_number a env) in
             let y = Some?.v (normalize_number b env) in
             lemma_number m q a env x;
             lemma_number m q b env y
           | _, _, Some (k, j, a, b) ->
             let x = Some?.v (normalize_number k env) in
             let y = Some?.v (normalize_number j env) in
             let t = Some?.v (normalize_number a env) in
             let u = Some?.v (normalize_number b env) in
             lemma_number m q k env x;
             lemma_number m q j env y;
             lemma_number m q a env t;
             lemma_number m q b env u
           | _, _, _ -> ()))
     | _ -> ())

and lemma_read (m:model) (q:int) (e:expr) (env:list normal) (key n:normal)
  : Lemma (requires normalize_read e env key == Some n)
          (ensures read m (evaluate_args m q env) e (evaluate m q key) == evaluate m q n)
          (decreases e) =
  match e with
  | Quantifier Lambda_k [_] _ body -> lemma_number m q body (key :: env) n
  | App f xs ->
    (match map_id f, as_array_id f, store_parts e, constant_parts e with
     | Some i, _, _, _ ->
       let ns = Some?.v (normalize_reads xs env key) in
       lemma_reads m q xs env key ns;
       lemma_distribute m q 128 i ns n
     | _, Some i, _, _ -> lemma_distribute m q 128 i [key] n
     | _, _, Some (a, k, v), _ ->
       let j = Some?.v (normalize_number k env) in
       let w = Some?.v (normalize_number v env) in
       let base = Some?.v (normalize_read a env key) in
       lemma_number m q k env j;
       lemma_number m q v env w;
       lemma_read m q a env key base
     | _, _, _, Some v -> lemma_number m q v env n
     | _, _, _, _ -> ())
  | _ -> ()

and lemma_numbers (m:model) (q:int) (es:list expr) (env:list normal) (ns:list normal)
  : Lemma (requires normalize_numbers es env == Some ns)
          (ensures numbers m (evaluate_args m q env) es == evaluate_args m q ns)
          (decreases es) =
  match es with
  | [] -> ()
  | e :: rest ->
    let n = Some?.v (normalize_number e env) in
    let tail = Some?.v (normalize_numbers rest env) in
    lemma_number m q e env n;
    lemma_numbers m q rest env tail

and lemma_reads (m:model) (q:int) (es:list expr) (env:list normal) (key:normal) (ns:list normal)
  : Lemma (requires normalize_reads es env key == Some ns)
          (ensures reads m (evaluate_args m q env) es (evaluate m q key) == evaluate_args m q ns)
          (decreases es) =
  match es with
  | [] -> ()
  | e :: rest ->
    let n = Some?.v (normalize_read e env key) in
    let tail = Some?.v (normalize_reads rest env key) in
    lemma_read m q e env key n;
    lemma_reads m q rest env key tail

let lemma_predicate (m:model) (e:expr) (x y:normal)
  : Lemma (requires normalize_predicate e == Some (x, y))
          (ensures truth m e <==>
                   (forall (q:int). evaluate m q x == evaluate m q y)) =
  match A.equality_parts e with
  | Some (a, b) ->
    if get_sort a = int_array then (
      let point (q:int)
        : Lemma (read m [] a q == evaluate m q x /\ read m [] b q == evaluate m q y) =
        lemma_read m q a [] Index x;
        lemma_read m q b [] Index y in
      FStar.Classical.forall_intro point)
    else (
      let point (q:int)
        : Lemma (number m [] a == evaluate m q x /\ number m [] b == evaluate m q y) =
        lemma_number m q a [] x;
        lemma_number m q b [] y in
      FStar.Classical.forall_intro point;
      point 0)
  | None ->
    (match e with
     | Quantifier Forall_k [_] _ body ->
       let a, b = Some?.v (int_equality body) in
       let point (q:int)
         : Lemma (number m [q] a == evaluate m q x /\ number m [q] b == evaluate m q y) =
         lemma_number m q a [Index] x;
         lemma_number m q b [Index] y in
       FStar.Classical.forall_intro point
     | _ -> ())

let lemma_check (m:model) (a b:expr) =
  if get_sort a = N.int_s then (
    let x = Some?.v (normalize_number a []) in
    let y = Some?.v (normalize_number b []) in
    lemma_number m 0 a [] x;
    lemma_number m 0 b [] y)
  else if get_sort a = int_array then (
    let x = Some?.v (normalize_read a [] Index) in
    let y = Some?.v (normalize_read b [] Index) in
    let point (q:int) : Lemma (read m [] a q == read m [] b q) =
      lemma_read m q a [] Index x;
      lemma_read m q b [] Index y in
    FStar.Classical.forall_intro point)
  else (
    let x, y = Some?.v (normalize_predicate a) in
    let u, v = Some?.v (normalize_predicate b) in
    lemma_predicate m a x y;
    lemma_predicate m b u v;
    assert ((forall (q:int). evaluate m q x == evaluate m q y) <==>
            (forall (q:int). evaluate m q u == evaluate m q v)))
