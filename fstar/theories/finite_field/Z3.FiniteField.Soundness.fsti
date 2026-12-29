module Z3.FiniteField.Soundness

#set-options "--fuel 1 --ifuel 1 --z3rlimit 40"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module DT = Z3.Datatype.Syntax
module SS = Z3.Semantics.Core
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause
module B = Z3.Bool.TruthTable
module PT = Z3.Proof.Semantics
module C = Z3.Ast.Operators
module IX = Z3.Proof.Index
module A = Z3.Array.Syntax
module SArray = Z3.Array.Soundness
module SBR = Z3.Bool.Soundness
module L = FStar.List.Tot
module M = FStar.Math.Lemmas

(* This module deliberately owns the finite-field syntax and semantic
   interface: importing either legacy checker here would reintroduce the
   untyped value model through the dependency closure. *)

let op_ff_num : decl_kind = 300
let op_ff_add : decl_kind = 301
let op_ff_mul : decl_kind = 302
let op_ff_neg : decl_kind = 303
let op_ff_bitsum : decl_kind = 304

let ff_sort (p:int) : sort = SortApp (FiniteFieldSymbol p) []

let numeral (e:expr) : option (int & int) =
  match e with
  | App f [] ->
    (match f.int_params with
     | [p; n] ->
       if p >= 2 && f.interp = Some op_ff_num && f.domain = [] &&
          f.range = ff_sort p && 0 <= n && n < p
       then Some (p, n)
       else None
     | _ -> None)
  | _ -> None

let rec repeat_sort (p:int) (n:nat) : Tot (list sort) (decreases n) =
  if n = 0 then [] else ff_sort p :: repeat_sort p (n - 1)

let rec args_have_sort (p:int) (args:list expr) : Tot bool (decreases args) =
  match args with
  | [] -> true
  | a :: rest -> sort_eq (get_sort a) (ff_sort p) && args_have_sort p rest

let operation_of (f:func_decl) : Tot (option (int & decl_kind)) =
  match f.int_params, f.interp with
  | [p], Some tag ->
    if p < 2 || not (sort_eq f.range (ff_sort p)) then None
    else if tag = op_ff_neg && sort_list_eq f.domain [ff_sort p] then Some (p, op_ff_neg)
    else if tag = op_ff_add && sort_list_eq f.domain (repeat_sort p (L.length f.domain)) &&
            L.length f.domain >= 2 then Some (p, op_ff_add)
    else if tag = op_ff_mul && sort_list_eq f.domain (repeat_sort p (L.length f.domain)) &&
            L.length f.domain >= 2 then Some (p, op_ff_mul)
    else if tag = op_ff_bitsum && sort_list_eq f.domain (repeat_sort p (L.length f.domain)) &&
            L.length f.domain >= 2 then Some (p, op_ff_bitsum)
    else None
  | _, _ -> None

let operation_at (f:func_decl) (args:list expr) : Tot (option (int & decl_kind)) =
  match operation_of f with
  | Some (p, op) ->
    if args_have_sort p args &&
       L.length args = L.length f.domain
    then Some (p, op)
    else None
  | None -> None

let rec sum_mod (p:pos) (xs:list int) : Tot int (decreases xs) =
  match xs with
  | [] -> 0
  | x :: rest -> (x + sum_mod p rest) % p

let rec product_mod (p:pos) (xs:list int) : Tot int (decreases xs) =
  match xs with
  | [] -> 1 % p
  | x :: rest -> (x * product_mod p rest) % p

let rec bitsum_mod (p:pos) (weight:int) (xs:list int) : Tot int (decreases xs) =
  match xs with
  | [] -> 0
  | x :: rest -> (x * weight + bitsum_mod p (2 * weight) rest) % p

let calculate (p:pos) (op:decl_kind) (xs:list int) : int =
  if op = op_ff_add then sum_mod p xs
  else if op = op_ff_mul then product_mod p xs
  else if op = op_ff_bitsum then bitsum_mod p 1 xs
  else match xs with [x] -> (0 - x) % p | _ -> 0

type mono = list nat
type poly = list (mono & int)

let rec mval (v:nat -> int) (m:mono) : Tot int (decreases m) =
  match m with
  | [] -> 1
  | k :: rest -> v k * mval v rest

let rec peval (v:nat -> int) (q:poly) : Tot int (decreases q) =
  match q with
  | [] -> 0
  | (m, c) :: rest -> c * mval v m + peval v rest

let rec mono_mul (a b:mono) : Tot mono (decreases (L.length a + L.length b)) =
  match a, b with
  | [], _ -> b
  | _, [] -> a
  | x :: a', y :: b' -> if x <= y then x :: mono_mul a' b else y :: mono_mul a b'

let rec mono_lt (a b:mono) : Tot bool (decreases a) =
  match a, b with
  | [], [] -> false
  | [], _ -> true
  | _, [] -> false
  | x :: a', y :: b' -> if x < y then true else if x > y then false else mono_lt a' b'

let rec padd (a b:poly) : Tot poly (decreases (L.length a + L.length b)) =
  match a, b with
  | [], _ -> b
  | _, [] -> a
  | (m1, c1) :: a', (m2, c2) :: b' ->
    if m1 = m2 then (m1, c1 + c2) :: padd a' b'
    else if mono_lt m1 m2 then (m1, c1) :: padd a' b
    else (m2, c2) :: padd a b'

let rec pscale (k:int) (q:poly) : Tot poly (decreases q) =
  match q with
  | [] -> []
  | (m, c) :: rest -> (m, k * c) :: pscale k rest

let rec pmul_term (m:mono) (c:int) (b:poly) : Tot poly (decreases b) =
  match b with
  | [] -> []
  | (m2, c2) :: rest ->
    padd [(mono_mul m m2, c * c2)] (pmul_term m c rest)

let rec pmul (a b:poly) : Tot poly (decreases a) =
  match a with
  | [] -> []
  | (m, c) :: rest -> padd (pmul_term m c b) (pmul rest b)

let rec psum (qs:list poly) : Tot poly (decreases qs) =
  match qs with
  | [] -> []
  | q :: rest -> padd q (psum rest)

let max_product_terms : nat = 256

let rec pprod (qs:list poly) : Tot (option poly) (decreases qs) =
  match qs with
  | [] -> Some [([], 1)]
  | q :: rest ->
    (match pprod rest with
     | None -> None
     | Some r ->
       if L.length q * L.length r > max_product_terms then None
       else Some (pmul q r))

let rec pbitsum (weight:int) (qs:list poly) : Tot poly (decreases qs) =
  match qs with
  | [] -> []
  | q :: rest -> padd (pscale weight q) (pbitsum (2 * weight) rest)

let combine (op:decl_kind) (qs:list poly) : option poly =
  if op = op_ff_add then Some (psum qs)
  else if op = op_ff_mul then pprod qs
  else if op = op_ff_bitsum then Some (pbitsum 1 qs)
  else match qs with [q] -> Some (pscale (-1) q) | _ -> None

val lemma_mul_swap3 (a x b:int) : Lemma (a * (x * b) == x * (a * b))

val lemma_mul4 (a b c d:int)
  : Lemma ((a * b) * (c * d) == (a * c) * (b * d))

val lemma_mval_mul (v:nat -> int) (a b:mono)
  : Lemma (ensures mval v (mono_mul a b) == mval v a * mval v b)


val lemma_padd (v:nat -> int) (a b:poly)
  : Lemma (ensures peval v (padd a b) == peval v a + peval v b)


val lemma_pscale (v:nat -> int) (k:int) (q:poly)
  : Lemma (ensures peval v (pscale k q) == k * peval v q)

#push-options "--fuel 2"
val lemma_pmul_term (v:nat -> int) (m:mono) (c:int) (b:poly)
  : Lemma (ensures peval v (pmul_term m c b) == (c * mval v m) * peval v b)


#pop-options

val lemma_pmul (v:nat -> int) (a b:poly)
  : Lemma (ensures peval v (pmul a b) == peval v a * peval v b)

val lemma_add_cong (p:pos) (a b a' b':int)
  : Lemma (requires a % p == a' % p /\ b % p == b' % p)
          (ensures (a + b) % p == (a' + b') % p)

val lemma_mul_cong (p:pos) (a b a' b':int)
  : Lemma (requires a % p == a' % p /\ b % p == b' % p)
          (ensures (a * b) % p == (a' * b') % p)

let rec match_list (v:nat -> int) (p:pos) (qs:list poly) (xs:list int)
  : Tot prop (decreases qs) =
  match qs, xs with
  | [], [] -> True
  | q :: qs', x :: xs' -> peval v q % p == x /\ match_list v p qs' xs'
  | _, _ -> False

val lemma_psum (v:nat -> int) (p:pos) (qs:list poly) (xs:list int)
  : Lemma (requires match_list v p qs xs)
          (ensures peval v (psum qs) % p == sum_mod p xs)


#push-options "--fuel 2"
val lemma_pprod (v:nat -> int) (p:pos) (qs:list poly) (xs:list int) (r:poly)
  : Lemma (requires match_list v p qs xs /\ pprod qs == Some r)
          (ensures peval v r % p == product_mod p xs)


#pop-options

val lemma_pbitsum (v:nat -> int) (p:pos) (weight:int)
                      (qs:list poly) (xs:list int)
  : Lemma (requires match_list v p qs xs)
          (ensures peval v (pbitsum weight qs) % p == bitsum_mod p weight xs)


#push-options "--fuel 2"
val lemma_combine (v:nat -> int) (p:pos) (op:decl_kind) (qs:list poly)
                  (xs:list int) (r:poly)
  : Lemma (requires match_list v p qs xs /\ combine op qs == Some r)
          (ensures peval v r % p == calculate p op xs)

#pop-options

(* PAC certificate format and the original production replay limits. *)
include Z3.FiniteField.Certificate

let max_premises : nat = 4096
let max_variables : nat = 4096
let max_equations : nat = 8192
let max_nodes : nat = 100000
let max_poly_size : nat = 16384
let max_work : nat = 4000000

type origin =
  | Definition
  | Premise : index:nat -> literal:expr -> origin
  | Witness

type equation = poly & origin

type encoding = {
  terms: list expr;
  equations: list equation;
  count: nat;
}

let empty_encoding : encoding = { terms = []; equations = []; count = 0 }

let rec index_of (e:expr) (tbl:list expr) : Tot (option nat) (decreases tbl) =
  match tbl with
  | [] -> None
  | x :: rest ->
    if x = e then Some 0
    else (match index_of e rest with Some k -> Some (k + 1) | None -> None)

let term_poly (p:int) (tbl:list expr) (t:expr) : option poly =
  match numeral t with
  | Some (q, n) -> if q = p then Some [([], n)] else None
  | None ->
    (match index_of t tbl with
     | Some k -> Some [([k], 1)]
     | None -> None)

let rec term_polys (p:int) (tbl:list expr) (ts:list expr)
  : Tot (option (list poly)) (decreases ts) =
  match ts with
  | [] -> Some []
  | t :: rest ->
    (match term_poly p tbl t, term_polys p tbl rest with
     | Some q, Some qs -> Some (q :: qs)
     | _, _ -> None)

let allocate (st:encoding) (t:expr) : option encoding =
  if L.length st.terms + 1 > max_variables then None
  else Some { st with terms = L.append st.terms [t] }

let push (st:encoding) (e:equation) : option encoding =
  if st.count + 1 > max_equations then None
  else Some { st with equations = e :: st.equations; count = st.count + 1 }

let definition (k:nat) (f:poly) : poly =
  padd [([k], 1)] (pscale (-1) f)

let define (st:encoding) (t:expr) (f:poly) : option encoding =
  let k = L.length st.terms in
  match allocate st t with
  | Some st1 -> push st1 (definition k f, Definition)
  | None -> None

let rec visit (p:int) (st:encoding) (t:expr) : Tot (option encoding) (decreases t) =
  match numeral t with
  | Some (q, _) -> if q = p then Some st else None
  | None ->
    if Some? (index_of t st.terms) then Some st
    else if get_sort t <> ff_sort p then None
    else
      match t with
      | App f args ->
        (match operation_at f args with
         | Some (q, op) ->
           if q <> p then None
           else
             (match visit_args p st args with
              | None -> None
              | Some st1 ->
                (match term_polys p st1.terms args with
                 | None -> None
                 | Some qs ->
                   (match combine op qs with
                    | None -> None
                    | Some f -> define st1 t f)))
         | None -> allocate st t)
      | _ -> None

and visit_args (p:int) (st:encoding) (args:list expr)
  : Tot (option encoding) (decreases args) =
  match args with
  | [] -> Some st
  | a :: rest ->
    (match visit_args p st rest with
     | None -> None
     | Some st1 -> visit p st1 a)

let eq_parts (e:expr) : option (expr & expr) =
  match e with
  | App f [a; b] ->
    if f = R.eq_decl (get_sort a) && get_sort a = get_sort b then Some (a, b)
    else None
  | _ -> None

let closed_ff (p:int) (e:expr) : bool =
  D.scoped [] e && get_sort e = ff_sort p

let premise_parts (p:int) (l:expr) : option (bool & expr & expr) =
  let positive, atom =
    match PT.is_not l with
    | Some a -> false, a
    | None -> true, l in
  match eq_parts atom with
  | Some (a, b) ->
    if closed_ff p a && closed_ff p b then Some (positive, a, b) else None
  | None -> None

let premise_equation (p:int) (k:nat) (l a b:expr) (st:encoding)
                     (positive:bool) : option encoding =
  if positive then
    (match term_poly p st.terms a, term_poly p st.terms b with
     | Some qa, Some qb ->
       push st (padd qa (pscale (-1) qb), Premise k l)
     | _, _ -> None)
  else
    (match allocate st l with
     | Some st1 -> push st1 ([], Witness)
     | None -> None)

let rec bind (p:int) (k:nat) (st:encoding) (ps:list expr)
  : Tot (option encoding) (decreases ps) =
  match ps with
  | [] -> Some st
  | l :: rest ->
    (match premise_parts p l with
     | None -> None
     | Some (positive, a, b) ->
       (match visit p st a with
        | None -> None
        | Some st1 ->
          (match visit p st1 b with
           | None -> None
           | Some st2 ->
             (match premise_equation p k l a b st2 positive with
              | None -> None
              | Some st3 -> bind p (k + 1) st3 rest))))

let rec index_equations (tree:IX.index_tree equation) (k:int) (es:list equation)
  : Tot (IX.index_tree equation) (decreases es) =
  match es with
  | [] -> tree
  | e :: rest ->
    if k < 0 then tree else index_equations (IX.index_put tree k e) (k - 1) rest

let clause_literals (e:expr) : list expr =
  match e with
  | App f args -> if C.canonical_or f then args else [e]
  | _ -> [e]

let rec negated_in (l:expr) (lits:list expr) : Tot bool (decreases lits) =
  match lits with
  | [] -> false
  | x :: rest -> PT.is_not x = Some l || negated_in l rest

let rec support_tree (n:int) (previous:int) (tree:IX.index_tree bool) (s:list int)
  : Tot (option (IX.index_tree bool)) (decreases s) =
  match s with
  | [] -> Some tree
  | k :: rest ->
    if 0 <= k && previous < k && k < n
    then support_tree n k (IX.index_put tree k true) rest
    else None

let rec all_used (used:IX.index_tree bool) (s:list int) : Tot bool (decreases s) =
  match s with
  | [] -> true
  | k :: rest -> k >= 0 && IX.index_get used k = Some true && all_used used rest

let rec variables (n:nat) (previous:int) (fs:list int)
  : Tot (option (list nat)) (decreases fs) =
  match fs with
  | [] -> Some []
  | f :: rest ->
    if 0 <= f && previous <= f && f < n
    then (match variables n f rest with Some vs -> Some (f :: vs) | None -> None)
    else None

let rec poly_size (q:poly) : Tot nat (decreases q) =
  match q with
  | [] -> 0
  | (m, _) :: rest -> 1 + L.length m + poly_size rest

let rec scale_mono (m:mono) (c:int) (q:poly) : Tot poly (decreases q) =
  match q with
  | [] -> []
  | (m2, c2) :: rest -> (mono_mul m m2, c * c2) :: scale_mono m c rest

#push-options "--fuel 2"
let rec split (q:poly)
  : Tot (r:(poly & poly){L.length (fst r) + L.length (snd r) == L.length q /\
                          (L.length q >= 2 ==>
                           L.length (fst r) < L.length q /\
                           L.length (snd r) < L.length q)})
        (decreases q) =
  match q with
  | x :: y :: rest -> let (a, b) = split rest in (x :: a, y :: b)
  | _ -> (q, [])
#pop-options

let rec canon (q:poly) : Tot poly (decreases (L.length q)) =
  if L.length q < 2 then q
  else let (a, b) = split q in padd (canon a) (canon b)

let rec reduce (p:pos) (q:poly) : Tot poly (decreases q) =
  match q with
  | [] -> []
  | (m, c) :: rest ->
    if c % p = 0 then reduce p rest else (m, c % p) :: reduce p rest

let normalize (p:pos) (q:poly) : poly = reduce p (canon q)

noeq
type replay = {
  values: IX.index_tree poly;
  next: nat;
  work: nat;
  used: IX.index_tree bool;
}

let initial_replay : replay = { values = IX.Empty; next = 0; work = 0; used = IX.Empty }

let earlier (r:replay) (j:int) : option poly =
  if 0 <= j && j < r.next then IX.index_get r.values j else None

let record (p:pos) (r:replay) (cost:nat) (q:poly)
           (used:IX.index_tree bool) : option replay =
  Some { values = IX.index_put r.values r.next (normalize p q);
         next = r.next + 1; work = r.work + cost; used = used }

let step (p:pos) (nvars:nat) (eqs:IX.index_tree equation)
         (sup:IX.index_tree bool) (lits:list expr) (r:replay)
         (n:pac_node) : option replay =
  match n with
  | PacInput j ->
    if j < 0 then None
    else
      (match IX.index_get eqs j with
       | Some (q, Definition) ->
         if r.work + poly_size q > max_work then None
         else record p r (poly_size q) q r.used
       | Some (q, Premise k l) ->
         if IX.index_get sup k = Some true && negated_in l lits &&
            r.work + poly_size q <= max_work
         then record p r (poly_size q) q (IX.index_put r.used k true)
         else None
       | _ -> None)
  | PacAdd a b ->
    (match earlier r a, earlier r b with
     | Some qa, Some qb ->
       let cost = poly_size qa + poly_size qb in
       if cost > max_poly_size || r.work + cost > max_work then None
       else record p r cost (padd qa qb) r.used
     | _, _ -> None)
  | PacMul source c fs ->
    (match earlier r source, numeral c, variables nvars 0 fs with
     | Some q, Some (pc, k), Some vs ->
       let cost = poly_size q + L.length q * L.length vs in
       if pc <> p || cost > max_poly_size || r.work + cost > max_work
       then None
       else record p r cost (scale_mono vs k q) r.used
     | _, _, _ -> None)

let rec replay_nodes (p:pos) (nvars:nat) (eqs:IX.index_tree equation)
                     (sup:IX.index_tree bool) (lits:list expr)
                     (r:replay) (ns:list pac_node)
  : Tot (option replay) (decreases ns) =
  match ns with
  | [] -> Some r
  | n :: rest ->
    (match step p nvars eqs sup lits r n with
     | Some r' -> replay_nodes p nvars eqs sup lits r' rest
     | None -> None)

let unit_root (r:replay) (root:int) : bool =
  0 <= root && root < r.next &&
  IX.index_get r.values root = Some [([], 1)]

let modulus_of (e:expr) : option int =
  match numeral e with
  | Some (p, _) -> Some p
  | None ->
    (match e with
     | App f args -> (match operation_at f args with Some (p, _) -> Some p | None -> None)
     | _ -> None)

let rec find_modulus (e:expr) : Tot (option int) (decreases e) =
  match modulus_of e with
  | Some p -> Some p
  | None -> (match e with App _ args -> find_modulus_args args | _ -> None)

and find_modulus_args (args:list expr) : Tot (option int) (decreases args) =
  match args with
  | [] -> None
  | a :: rest ->
    (match find_modulus a with Some p -> Some p | None -> find_modulus_args rest)

let check (c:certificate) (e:expr) : bool =
  let n = L.length c.pac_premises in
  if n = 0 || n > max_premises || L.length c.pac_nodes > max_nodes then false
  else
    match find_modulus_args c.pac_premises with
    | None -> false
    | Some p ->
      if p < 2 then false
      else
        (match bind p 0 empty_encoding c.pac_premises,
               support_tree n (-1) IX.Empty c.pac_support with
         | Some st, Some sup ->
           let eqs = index_equations IX.Empty
                       (L.length st.equations - 1) st.equations in
           (match replay_nodes p (L.length st.terms) eqs sup
                    (clause_literals e) initial_replay c.pac_nodes with
            | Some r -> unit_root r c.pac_root && all_used r.used c.pac_support
            | None -> false)
         | _, _ -> false)

#push-options "--fuel 2"
val lemma_split (v:nat -> int) (q:poly)
  : Lemma (ensures peval v (fst (split q)) + peval v (snd (split q)) ==
                   peval v q)


#pop-options

val lemma_canon (v:nat -> int) (q:poly)
  : Lemma (ensures peval v (canon q) == peval v q)


val lemma_reduce (v:nat -> int) (p:pos) (q:poly)
  : Lemma (ensures peval v (reduce p q) % p == peval v q % p)


val lemma_normalize (v:nat -> int) (p:pos) (q:poly)
  : Lemma (peval v (normalize p q) % p == peval v q % p)

val lemma_scale_mono (v:nat -> int) (m:mono) (c:int) (q:poly)
  : Lemma (ensures peval v (scale_mono m c q) ==
                   (c * mval v m) * peval v q)


val lemma_zero_product (p:pos) (a b:int)
  : Lemma (requires b % p == 0) (ensures (a * b) % p == 0)

val lemma_zero_sum (p:pos) (a b:int)
  : Lemma (requires a % p == 0 /\ b % p == 0)
          (ensures (a + b) % p == 0)

#push-options "--fuel 2"
val lemma_peval_constant (v:nat -> int) (n:int)
  : Lemma (peval v [([], n)] == n)

val lemma_peval_variable (v:nat -> int) (k:nat)
  : Lemma (peval v [([k], 1)] == v k)

#pop-options

let rec projections (#base:sort -> Type0) (project:V.tree base -> int)
                    (xs:list (V.tree base)) : Tot (list int) (decreases xs) =
  match xs with
  | [] -> []
  | x :: rest -> project x :: projections project rest

(* Primitive field applications are specified at the operation boundary.
   The interface is polymorphic in the sorted base carriers and is separate
   from the arbitrary interpretation used for declarations outside FF. *)
noeq
type model (base:sort -> Type0) (schema:S.checked_schema) (p:pos) = {
  booleans: S.boolean_carrier base;
  scalar_model: SS.scalar_model base;
  other: V.interpretation base (S.signature schema);
  field_sort_is_scalar: not (V.datatype_sort (S.signature schema) (ff_sort p));
  project: V.tree base -> int;
  project_range:
    v:V.tree base ->
    Lemma (requires V.has_sort (S.signature schema) (ff_sort p) v)
          (ensures 0 <= project v /\ project v < p);
  project_reflection:
    x:V.tree base -> y:V.tree base ->
    Lemma (requires V.has_sort (S.signature schema) (ff_sort p) x /\
                     V.has_sort (S.signature schema) (ff_sort p) y)
          (ensures (x == y <==> project x == project y));
  field_application:
    f:func_decl -> V.arguments base (S.signature schema) f.domain ->
    GTot (V.value base (S.signature schema) f.range);
  numeral_law:
    f:func_decl -> n:int ->
    Lemma (requires numeral (App f []) == Some (p, n))
          (ensures project (field_application f []) == n);
  operation_law:
    f:func_decl -> xs:V.arguments base (S.signature schema) f.domain ->
    op:decl_kind ->
    Lemma (requires operation_of f == Some (p, op))
          (ensures project (field_application f xs) ==
                   calculate p op (projections project xs))
}

let application (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                (m:model base schema p) (f:func_decl)
                (xs:V.arguments base (S.signature schema) f.domain)
  : GTot (V.value base (S.signature schema) f.range) =
  match numeral (App f []) with
  | Some (q, _) -> if q = p then m.field_application f xs else m.other.application f xs
  | None ->
    (match operation_of f with
     | Some (q, _) -> if q = p then m.field_application f xs else m.other.application f xs
     | None -> m.other.application f xs)

let override (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
             (m:model base schema p)
  : V.interpretation base (S.signature schema) = {
  application = application schema p m;
  quantification = m.other.quantification;
}

#push-options "--fuel 4 --ifuel 2"
val lemma_not_registered (sigma:V.signature) (f:func_decl)
  : Lemma (requires not (V.datatype_sort sigma f.range))
          (ensures not (L.mem f sigma))


val lemma_no_recognizer (f:func_decl) (cs:list S.constructor_case)
  : Lemma (requires f.range <> bool_sort)
          (ensures not (Some? (S.find_recognizer f cs)))


val lemma_no_accessor (f:func_decl) (cs:list S.constructor_case)
  : Lemma (requires f.interp <> Some DT.op_accessor)
          (ensures not (Some? (S.find_accessor f cs)))


val lemma_application_dispatch (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                               (m:model base schema p) (f:func_decl)
                               (xs:V.arguments base (S.signature schema) f.domain)
                               (op:decl_kind)
  : Lemma (requires operation_of f == Some (p, op))
          (ensures SS.application schema m.booleans m.scalar_model
                    (override schema p m) f xs == m.field_application f xs)

#pop-options

val lemma_numeral_dispatch (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                           (m:model base schema p) (f:func_decl) (n:int)
  : Lemma (requires numeral (App f []) == Some (p, n))
          (ensures SS.application schema m.booleans m.scalar_model
                    (override schema p m) f [] == m.field_application f [])

let interpretation (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                   (m:model base schema p)
  : V.interpretation base (S.signature schema) =
  SS.interpretation schema m.booleans m.scalar_model (override schema p m)

let empty_environment (#base:sort -> Type0) (schema:S.checked_schema)
  : V.environment base (S.signature schema) [] =
  SS.empty_environment (S.signature schema)

let evaluate_at (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                (m:model base schema p)
                (scope:list sort)
                (rho:V.environment base (S.signature schema) scope)
                (e:expr{D.scoped scope e})
  : GTot (V.value base (S.signature schema) (get_sort e)) =
  V.evaluate (S.signature schema) (interpretation schema p m) scope rho e

#push-options "--fuel 3 --ifuel 2"
val lemma_evaluate_operation_at (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                               (m:model base schema p) (scope:list sort)
                               (rho:V.environment base (S.signature schema) scope)
                               (f:func_decl) (args:list expr) (op:decl_kind)
  : Lemma (requires D.scoped scope (App f args) /\
                    operation_of f == Some (p, op))
          (ensures m.project
                     (evaluate_at schema p m scope rho (App f args)) ==
                   calculate p op
                     (projections m.project
                       (V.evaluate_args (S.signature schema)
                         (interpretation schema p m) scope rho args f.domain)))

val lemma_evaluate_numeral_at (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                             (m:model base schema p) (scope:list sort)
                             (rho:V.environment base (S.signature schema) scope)
                             (f:func_decl) (n:int)
  : Lemma (requires D.scoped scope (App f []) /\
                    numeral (App f []) == Some (p, n))
          (ensures m.project (evaluate_at schema p m scope rho (App f [])) == n)

#pop-options

let evaluate (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
             (m:model base schema p)
             (e:expr{D.scoped [] e})
  : GTot (V.value base (S.signature schema) (get_sort e)) =
  evaluate_at schema p m [] (empty_environment schema) e

unfold let truth_at (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
             (m:model base schema p)
             (scope:list sort) (rho:V.environment base (S.signature schema) scope)
             (e:expr) : GTot bool =
  SS.truth_at schema m.booleans m.scalar_model (override schema p m) scope rho e

let truth (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
          (m:model base schema p)
          (e:expr) : GTot bool =
  SS.truth schema m.booleans m.scalar_model (override schema p m) e

let residue (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
            (m:model base schema p)
            (rho:V.environment base (S.signature schema) [])
            (e:expr{D.scoped [] e}) : GTot int =
  m.project (evaluate_at schema p m [] rho e)

let rec expressions_residues (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                             (m:model base schema p)
                             (rho:V.environment base (S.signature schema) [])
                             (args:list expr{D.scoped_args [] args})
                             : GTot (list int) (decreases args) =
  match args with
  | [] -> []
  | a :: rest -> residue schema p m rho a :: expressions_residues schema p m rho rest

let valuation (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
              (m:model base schema p)
              (rho:V.environment base (S.signature schema) [])
              (tbl:list expr{D.scoped_args [] tbl}) : GTot (nat -> int) =
  let values = expressions_residues schema p m rho tbl in
  fun k -> if k < L.length values then L.index values k else 0

val lemma_index_of (e:expr) (tbl:list expr) (k:nat)
  : Lemma (requires index_of e tbl == Some k)
          (ensures k < L.length tbl /\ L.index tbl k == e)


let rec prefix (a b:list expr) : Tot bool (decreases a) =
  match a, b with
  | [], _ -> true
  | x :: a', y :: b' -> x = y && prefix a' b'
  | _, _ -> false

val lemma_prefix_refl (a:list expr)
  : Lemma (ensures prefix a a)

val lemma_prefix_trans (a b c:list expr)
  : Lemma (requires prefix a b /\ prefix b c) (ensures prefix a c)


val lemma_prefix_append (a:list expr) (t:expr)
  : Lemma (ensures prefix a (L.append a [t]))

val lemma_scoped_append_single (xs:list expr) (t:expr)
  : Lemma (requires D.scoped_args [] xs /\ D.scoped [] t)
          (ensures D.scoped_args [] (L.append xs [t]))


val lemma_allocate_scoped (st:encoding) (t:expr) (st':encoding)
  : Lemma (requires allocate st t == Some st' /\
                    D.scoped_args [] st.terms /\ D.scoped [] t)
          (ensures D.scoped_args [] st'.terms)

val lemma_visit_scoped (p:int) (st:encoding) (t:expr) (st':encoding)
  : Lemma (requires D.scoped_args [] st.terms /\ D.scoped [] t /\
                    visit p st t == Some st')
          (ensures D.scoped_args [] st'.terms)


val lemma_visit_args_scoped (p:int) (st:encoding) (args:list expr) (st':encoding)
  : Lemma (requires D.scoped_args [] st.terms /\ D.scoped_args [] args /\
                    visit_args p st args == Some st')
          (ensures D.scoped_args [] st'.terms)


val lemma_prefix_index (a b:list expr) (k:nat)
  : Lemma (requires prefix a b /\ k < L.length a)
          (ensures k < L.length b /\ L.index b k == L.index a k)


val lemma_append_last (a:list expr) (t:expr)
  : Lemma (ensures L.length (L.append a [t]) == L.length a + 1 /\
                   L.index (L.append a [t]) (L.length a) == t)


val lemma_scoped_args_index (args:list expr) (k:nat)
  : Lemma (requires D.scoped_args [] args /\ k < L.length args)
          (ensures D.scoped [] (L.index args k))


val lemma_expressions_residues_length (#base:sort -> Type0)
                                          (schema:S.checked_schema) (p:pos)
                                          (m:model base schema p)
                                          (rho:V.environment base (S.signature schema) [])
                                          (args:list expr{D.scoped_args [] args})
  : Lemma (ensures L.length (expressions_residues schema p m rho args) == L.length args)


val lemma_expressions_residues_index (#base:sort -> Type0)
                                         (schema:S.checked_schema) (p:pos)
                                         (m:model base schema p)
                                         (rho:V.environment base (S.signature schema) [])
                                         (args:list expr{D.scoped_args [] args}) (k:nat)
  : Lemma (requires k < L.length args /\
                    k < L.length (expressions_residues schema p m rho args) /\
                    D.scoped [] (L.index args k))
          (ensures L.index (expressions_residues schema p m rho args) k ==
                   residue schema p m rho (L.index args k))


val lemma_valuation_index (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                          (m:model base schema p)
                          (rho:V.environment base (S.signature schema) [])
                          (tbl:list expr{D.scoped_args [] tbl}) (k:nat)
  : Lemma (requires k < L.length tbl /\ D.scoped [] (L.index tbl k))
          (ensures valuation schema p m rho tbl k ==
                   residue schema p m rho (L.index tbl k))

val lemma_same_mod_diff (p:pos) (x y:int)
  : Lemma (requires x % p == y % p)
          (ensures (x - y) % p == 0)

val lemma_truth_field_eq (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                         (m:model base schema p)
                         (rho:V.environment base (S.signature schema) [])
                         (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == ff_sort p /\ get_sort b == ff_sort p)
          (ensures SS.truth_at schema m.booleans m.scalar_model (override schema p m) [] rho
                     (R.mk_eq_expr a b) ==
                   (residue schema p m rho a == residue schema p m rho b))

val lemma_truth_positive_premise (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                                 (m:model base schema p)
                                 (rho:V.environment base (S.signature schema) [])
                                 (l a b:expr)
  : Lemma (requires D.scoped [] l /\ eq_parts l == Some (a, b) /\
                    D.scoped [] a /\ D.scoped [] b /\ l == R.mk_eq_expr a b /\
                    get_sort a == ff_sort p /\ get_sort b == ff_sort p)
          (ensures (SS.truth_at schema m.booleans m.scalar_model (override schema p m) [] rho l ==>
                    residue schema p m rho a == residue schema p m rho b))

#push-options "--fuel 8 --ifuel 4"
val lemma_nary_at (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                  (m:model base schema p)
                  (rho:V.environment base (S.signature schema) [])
                  (f:func_decl) (args:list expr) (op:B.nary_op)
  : Lemma (requires D.scoped [] (App f args) /\ SS.classify f == SS.Nary op)
          (ensures SS.truth_at schema m.booleans m.scalar_model
                     (override schema p m) [] rho (App f args) ==
                   B.geval_args
                     (SS.truth_at schema m.booleans m.scalar_model
                       (override schema p m) [] rho)
                     op (L.map B.Atom args))

val lemma_negation_at (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                      (m:model base schema p)
                      (rho:V.environment base (S.signature schema) [])
                      (f:func_decl) (arg:expr)
  : Lemma (requires D.scoped [] (App f [arg]) /\ SS.classify f == SS.Negation)
          (ensures SS.truth_at schema m.booleans m.scalar_model (override schema p m) [] rho
                     (App f [arg]) ==
                   not (SS.truth_at schema m.booleans m.scalar_model (override schema p m) [] rho arg))

#pop-options

let rec none_true (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                  (m:model base schema p)
                  (rho:V.environment base (S.signature schema) [])
                  (lits:list expr) : Tot prop (decreases lits) =
  match lits with
  | [] -> True
  | l :: rest ->
    not (SS.truth_at schema m.booleans m.scalar_model (override schema p m) [] rho l) /\
    none_true schema p m rho rest

#push-options "--fuel 8 --ifuel 4"
val lemma_negated_in (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                         (m:model base schema p)
                         (rho:V.environment base (S.signature schema) [])
                         (l:expr) (lits:list expr)
  : Lemma (requires D.scoped_args [] lits /\
                    none_true schema p m rho lits /\ negated_in l lits)
          (ensures SS.truth_at schema m.booleans m.scalar_model
                     (override schema p m) [] rho l)


val lemma_or_false_args (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                            (m:model base schema p)
                            (rho:V.environment base (S.signature schema) [])
                            (args:list expr)
  : Lemma (requires not (B.geval_args
                    (SS.truth_at schema m.booleans m.scalar_model
                       (override schema p m) [] rho)
                    B.Or (L.map B.Atom args)))
          (ensures none_true schema p m rho args)


val lemma_boolean_sorts_agree (dom:list sort)
  : Lemma (C.boolean_sorts dom == SS.boolean_sorts dom)

val lemma_canonical_or_classified (f:func_decl)
  : Lemma (requires C.canonical_or f)
          (ensures SS.classify f == SS.Nary B.Or)

val lemma_canonical_and_classified (f:func_decl)
  : Lemma (requires C.canonical_and f)
          (ensures SS.classify f == SS.Nary B.And)

val lemma_clause_false_literals (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                               (m:model base schema p)
                               (rho:V.environment base (S.signature schema) [])
                               (e:expr)
  : Lemma (requires D.scoped [] e /\ get_sort e == bool_sort /\
                    not (SS.truth_at schema m.booleans m.scalar_model
                           (override schema p m) [] rho e))
          (ensures none_true schema p m rho (clause_literals e))

#pop-options

let eq_ok (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
          (m:model base schema p)
          (rho:V.environment base (S.signature schema) [])
          (v:nat -> int) (e:equation) : prop =
  match e with
  | (q, Definition) -> peval v q % p == 0
  | (q, Premise _ l) ->
    get_sort l == bool_sort /\
    (SS.truth_at schema m.booleans m.scalar_model (override schema p m) [] rho l ==>
     peval v q % p == 0)
  | (_, Witness) -> True

let rec eqs_ok (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
               (m:model base schema p)
               (rho:V.environment base (S.signature schema) [])
               (v:nat -> int) (es:list equation) : Tot prop (decreases es) =
  match es with
  | [] -> True
  | e :: rest -> eq_ok schema p m rho v e /\ eqs_ok schema p m rho v rest

val lemma_term_poly (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                        (m:model base schema p)
                        (rho:V.environment base (S.signature schema) [])
                        (tbl final:list expr) (t:expr) (q:poly)
  : Lemma (requires D.scoped [] t /\ get_sort t == ff_sort p /\
                    D.scoped_args [] final /\ prefix tbl final /\
                    term_poly p tbl t == Some q)
          (ensures peval (valuation schema p m rho final) q % p ==
                   residue schema p m rho t)

val lemma_term_polys (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                         (m:model base schema p)
                         (rho:V.environment base (S.signature schema) [])
                         (tbl final:list expr) (args:list expr) (qs:list poly)
  : Lemma (requires D.scoped_args [] args /\
                    args_have_sort p args /\
                    D.scoped_args [] final /\ prefix tbl final /\
                    term_polys p tbl args == Some qs)
          (ensures match_list (valuation schema p m rho final) p qs
                   (expressions_residues schema p m rho args))


val lemma_residues_args (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                            (m:model base schema p)
                            (rho:V.environment base (S.signature schema) [])
                            (args:list expr{D.scoped_args [] args})
                            (dom:list sort{sorts_match args dom})
  : Lemma (expressions_residues schema p m rho args ==
           projections m.project
             (V.evaluate_args (S.signature schema) (interpretation schema p m)
                              [] rho args dom))


val lemma_definition (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                     (m:model base schema p)
                     (rho:V.environment base (S.signature schema) [])
                     (tbl final:list expr) (f:func_decl) (args:list expr)
                     (op:decl_kind) (qs:list poly) (fq:poly)
  : Lemma (requires D.scoped [] (App f args) /\
                    operation_at f args == Some (p, op) /\
                    D.scoped_args [] final /\
                    prefix tbl final /\
                    L.length tbl < L.length final /\
                    L.index final (L.length tbl) == App f args /\
                    term_polys p tbl args == Some qs /\ combine op qs == Some fq)
          (ensures peval (valuation schema p m rho final)
                    (definition (L.length tbl) fq) % p == 0)

val lemma_eqs_prepend (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                     (m:model base schema p)
                     (rho:V.environment base (S.signature schema) [])
                     (v:nat -> int) (e:equation) (es:list equation)
  : Lemma (ensures eqs_ok schema p m rho v (e :: es) ==
                    (eq_ok schema p m rho v e /\ eqs_ok schema p m rho v es))

val lemma_visit (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                    (m:model base schema p)
                    (rho:V.environment base (S.signature schema) [])
                    (st:encoding) (t:expr) (st':encoding) (final:list expr)
  : Lemma (requires p >= 2 /\ D.scoped_args [] st.terms /\ D.scoped [] t /\
                    D.scoped_args [] final /\ visit p st t == Some st' /\
                    prefix st'.terms final)
          (ensures prefix st.terms st'.terms /\
                   (eqs_ok schema p m rho (valuation schema p m rho final) st.equations ==>
                    eqs_ok schema p m rho (valuation schema p m rho final) st'.equations))


val lemma_visit_args (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                     (m:model base schema p)
                     (rho:V.environment base (S.signature schema) [])
                     (st:encoding) (args:list expr) (st':encoding) (final:list expr)
  : Lemma (requires p >= 2 /\ D.scoped_args [] st.terms /\ D.scoped_args [] args /\
                    D.scoped_args [] final /\ visit_args p st args == Some st' /\
                    prefix st'.terms final)
          (ensures prefix st.terms st'.terms /\
                   (eqs_ok schema p m rho (valuation schema p m rho final) st.equations ==>
                    eqs_ok schema p m rho (valuation schema p m rho final) st'.equations))


#push-options "--fuel 6 --ifuel 3"
val lemma_eq_parts_normalized (e a b:expr)
  : Lemma (requires eq_parts e == Some (a, b))
          (ensures e == R.mk_eq_expr a b)

val lemma_premise_parts_wf (p:int) (l:expr) (positive:bool) (a b:expr)
  : Lemma (requires premise_parts p l == Some (positive, a, b))
          (ensures D.scoped [] a /\ D.scoped [] b /\
                   get_sort a == ff_sort p /\ get_sort b == ff_sort p /\
                   get_sort l == bool_sort /\
                   (positive ==> l == R.mk_eq_expr a b))

#pop-options

val lemma_premise_equation (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                           (m:model base schema p)
                           (rho:V.environment base (S.signature schema) [])
                           (k:nat) (l a b:expr) (st st':encoding)
                           (positive:bool) (final:list expr)
  : Lemma (requires p >= 2 /\ D.scoped_args [] st.terms /\
                    D.scoped_args [] final /\ D.scoped [] l /\
                    premise_parts p l == Some (positive, a, b) /\
                    premise_equation p k l a b st positive == Some st' /\
                    prefix st'.terms final)
          (ensures prefix st.terms st'.terms /\
                   (eqs_ok schema p m rho (valuation schema p m rho final) st.equations ==>
                    eqs_ok schema p m rho (valuation schema p m rho final) st'.equations))

val lemma_bind_scoped (p:int) (k:nat) (st:encoding) (ps:list expr) (st':encoding)
  : Lemma (requires D.scoped_args [] st.terms /\ D.scoped_args [] ps /\
                    bind p k st ps == Some st')
          (ensures D.scoped_args [] st'.terms)


val lemma_bind (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                   (m:model base schema p)
                   (rho:V.environment base (S.signature schema) [])
                   (k:nat) (st:encoding) (ps:list expr) (st':encoding) (final:list expr)
  : Lemma (requires p >= 2 /\ D.scoped_args [] st.terms /\ D.scoped_args [] ps /\
                    D.scoped_args [] final /\ bind p k st ps == Some st' /\
                    prefix st'.terms final)
          (ensures prefix st.terms st'.terms /\
                   (eqs_ok schema p m rho (valuation schema p m rho final) st.equations ==>
                    eqs_ok schema p m rho (valuation schema p m rho final) st'.equations))


let tree_ok (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
            (m:model base schema p)
            (rho:V.environment base (S.signature schema) [])
            (v:nat -> int) (tree:IX.index_tree equation) : prop =
  forall (j:nat).
    match IX.index_get tree j with
    | Some e -> eq_ok schema p m rho v e
    | None -> True

val lemma_index_equations (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                              (m:model base schema p)
                              (rho:V.environment base (S.signature schema) [])
                              (v:nat -> int) (tree:IX.index_tree equation)
                              (k:int) (es:list equation)
  : Lemma (requires tree_ok schema p m rho v tree /\
                    eqs_ok schema p m rho v es)
          (ensures tree_ok schema p m rho v (index_equations tree k es))


let node_ok (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
            (m:model base schema p)
            (rho:V.environment base (S.signature schema) [])
            (v:nat -> int) (lits:list expr) (q:poly) : prop =
  none_true schema p m rho lits ==> peval v q % p == 0

let values_ok (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
              (m:model base schema p)
              (rho:V.environment base (S.signature schema) [])
              (v:nat -> int) (lits:list expr)
              (tree:IX.index_tree poly) : prop =
  forall (j:nat).
    match IX.index_get tree j with
    | Some q -> node_ok schema p m rho v lits q
    | None -> True

val lemma_tree_get (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                   (m:model base schema p)
                   (rho:V.environment base (S.signature schema) [])
                   (v:nat -> int) (tree:IX.index_tree equation)
                   (j:nat) (e:equation)
  : Lemma (requires tree_ok schema p m rho v tree /\
                    IX.index_get tree j == Some e)
          (ensures eq_ok schema p m rho v e)

val lemma_values_get (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                     (m:model base schema p)
                     (rho:V.environment base (S.signature schema) [])
                     (v:nat -> int) (lits:list expr)
                     (tree:IX.index_tree poly) (j:nat) (q:poly)
  : Lemma (requires values_ok schema p m rho v lits tree /\
                    IX.index_get tree j == Some q)
          (ensures node_ok schema p m rho v lits q)

val lemma_record (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                 (m:model base schema p)
                 (rho:V.environment base (S.signature schema) [])
                 (v:nat -> int) (lits:list expr) (r:replay)
                 (cost:nat) (q:poly) (used:IX.index_tree bool)
  : Lemma (requires values_ok schema p m rho v lits r.values /\
                    node_ok schema p m rho v lits q)
          (ensures values_ok schema p m rho v lits
                    (Some?.v (record p r cost q used)).values)

val lemma_step (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
               (m:model base schema p)
               (rho:V.environment base (S.signature schema) [])
               (v:nat -> int) (nvars:nat) (eqs:IX.index_tree equation)
               (sup:IX.index_tree bool) (lits:list expr)
               (r:replay) (n:pac_node) (r':replay)
  : Lemma (requires D.scoped_args [] lits /\
                    tree_ok schema p m rho v eqs /\
                    values_ok schema p m rho v lits r.values /\
                    step p nvars eqs sup lits r n == Some r')
          (ensures values_ok schema p m rho v lits r'.values)

val lemma_replay_nodes (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                           (m:model base schema p)
                           (rho:V.environment base (S.signature schema) [])
                           (v:nat -> int) (nvars:nat)
                           (eqs:IX.index_tree equation) (sup:IX.index_tree bool)
                           (lits:list expr) (r:replay) (ns:list pac_node) (r':replay)
  : Lemma (requires D.scoped_args [] lits /\
                    tree_ok schema p m rho v eqs /\
                    values_ok schema p m rho v lits r.values /\
                    replay_nodes p nvars eqs sup lits r ns == Some r')
          (ensures values_ok schema p m rho v lits r'.values)


val lemma_clause_literals_scoped (e:expr)
  : Lemma (requires D.scoped [] e)
          (ensures D.scoped_args [] (clause_literals e))

val lemma_check_sound (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                      (pmodel:model base schema p)
                      (c:certificate) (e:expr)
  : Lemma (requires find_modulus_args c.pac_premises == Some p /\
                    D.scoped_args [] c.pac_premises /\ D.scoped [] e /\
                    get_sort e == bool_sort /\ check c e)
          (ensures SS.truth_at schema pmodel.booleans pmodel.scalar_model
                    (override schema p pmodel)
                    [] (empty_environment schema) e)

let atom_poly (tbl:list expr) (e:expr) : option poly =
  match index_of e tbl with
  | Some k -> Some [([k], 1)]
  | None -> None

let rec to_poly (p:int) (tbl:list expr) (e:expr) : Tot (option poly) (decreases e) =
  match numeral e with
  | Some (q, n) -> if q = p then Some [([], n)] else None
  | None ->
    (match e with
     | App f args ->
       (match operation_at f args with
        | Some (q, op) ->
          if q <> p then None
          else (match to_polys p tbl args with
                | Some qs -> combine op qs
                | None -> None)
        | None -> if get_sort e = ff_sort p then atom_poly tbl e else None)
     | _ -> if get_sort e = ff_sort p then atom_poly tbl e else None)

and to_polys (p:int) (tbl:list expr) (args:list expr)
  : Tot (option (list poly)) (decreases args) =
  match args with
  | [] -> Some []
  | a :: rest ->
    (match to_poly p tbl a, to_polys p tbl rest with
     | Some q, Some qs -> Some (q :: qs)
     | _, _ -> None)

let rec collect (p:int) (tbl:list expr) (e:expr) : Tot (list expr) (decreases e) =
  match numeral e with
  | Some _ -> tbl
  | None ->
    (match e with
     | App f args ->
       (match operation_at f args with
        | Some (q, _) -> if q <> p then tbl else collect_args p tbl args
        | None -> if L.mem e tbl then tbl else L.append tbl [e])
     | _ -> if L.mem e tbl then tbl else L.append tbl [e])

and collect_args (p:int) (tbl:list expr) (args:list expr)
  : Tot (list expr) (decreases args) =
  match args with
  | [] -> tbl
  | a :: rest -> collect_args p (collect p tbl a) rest

let shared_modulus (a b:expr) : option int =
  match modulus_of a with
  | Some p -> Some p
  | None -> modulus_of b

let difference (p:int) (tbl:list expr) (a b:expr) : option poly =
  match to_poly p tbl a, to_poly p tbl b with
  | Some qa, Some qb -> Some (padd qa (pscale (-1) qb))
  | _, _ -> None

let rec zero_mod (p:pos) (q:poly) : Tot bool (decreases q) =
  match q with
  | [] -> true
  | (_, c) :: rest -> c % p = 0 && zero_mod p rest

let rec prune (p:pos) (q:poly) : Tot poly (decreases q) =
  match q with
  | [] -> []
  | (m, c) :: rest -> if c % p = 0 then prune p rest else (m, c) :: prune p rest

let nonzero_constant (p:pos) (d:poly) : bool =
  match prune p d with
  | [([], c)] -> c % p <> 0
  | _ -> false

let term_equivalent (a b:expr) : bool =
  match shared_modulus a b with
  | None -> false
  | Some p ->
    if p >= 2 && closed_ff p a && closed_ff p b
    then (match difference p (collect p (collect p [] a) b) a b with
          | Some d -> zero_mod p d
          | None -> false)
    else false

let atom_modulus (e:expr) : option int =
  match eq_parts e with
  | Some (s, t) -> shared_modulus s t
  | None -> None

let eq_collect (p:int) (tbl:list expr) (e:expr) : list expr =
  match eq_parts e with
  | Some (s, t) -> collect p (collect p tbl s) t
  | None -> tbl

let eq_diff (p:int) (tbl:list expr) (e:expr) : option poly =
  match eq_parts e with
  | Some (s, t) -> if closed_ff p s && closed_ff p t then difference p tbl s t else None
  | None -> None

let eq_truth_equivalent (a b:expr) : bool =
  match atom_modulus a with
  | None -> false
  | Some p ->
    if p >= 2
    then (match eq_diff p (eq_collect p [] a) a with
          | Some d -> (b = R.true_expr && zero_mod p d) ||
                      (b = R.false_expr && nonzero_constant p d)
          | None -> false)
    else false

let rec egcd (a b:nat) : Tot (int & int & int) (decreases b) =
  if b = 0 then (a, 1, 0)
  else (let (g, x, y) = egcd b (a % b) in (g, y, x - (a / b) * y))

let inverse_mod (p:pos) (c:int) : option int =
  let (g, x, _) = egcd (c % p) p in
  if g = 1 then Some (x % p) else None

let rec coeff_of (m:mono) (q:poly) : Tot int (decreases q) =
  match q with
  | [] -> 0
  | (m', c) :: rest -> if m' = m then c + coeff_of m rest else coeff_of m rest

let rec first_nonzero (p:pos) (q:poly) : Tot (option mono) (decreases q) =
  match q with
  | [] -> None
  | (m, c) :: rest -> if c % p <> 0 then Some m else first_nonzero p rest

let scale_witness (p:pos) (d1 d2:poly) : option (int & int) =
  match first_nonzero p d2 with
  | None -> None
  | Some m ->
    let c1 = coeff_of m d1 in
    let c2 = coeff_of m d2 in
    (match inverse_mod p c1, inverse_mod p c2 with
     | Some i1, Some i2 -> Some ((c1 * i2) % p, (c2 * i1) % p)
     | _, _ -> None)

let same_zero_set (p:pos) (d1 d2:poly) : bool =
  (zero_mod p d1 && zero_mod p d2) ||
  (match scale_witness p d1 d2 with
   | Some (k, w) ->
     zero_mod p (padd d1 (pscale (-k) d2)) &&
     zero_mod p (padd d2 (pscale (-w) d1))
   | None -> false)

let eq_eq_equivalent (a b:expr) : bool =
  match (match atom_modulus a with Some p -> Some p | None -> atom_modulus b) with
  | None -> false
  | Some p ->
    if p >= 2
    then (let tbl = eq_collect p (eq_collect p [] a) b in
          match eq_diff p tbl a, eq_diff p tbl b with
          | Some d1, Some d2 -> same_zero_set p d1 d2
          | _, _ -> false)
    else false

let atom_equivalent (atom x:expr) : bool =
  x = atom || eq_truth_equivalent atom x || eq_eq_equivalent atom x

let ite_eq_parts (e:expr) : option (expr & expr & expr & expr) =
  match eq_parts e with
  | Some (l, k) ->
    (match A.ite_parts l with
     | Some (c, t, u) -> Some (c, t, u, k)
     | None -> None)
  | None -> None

let conjunction_parts (e:expr) : option (expr & expr) =
  match e with
  | App f [x; y] ->
    if f = R.and_decl [x; y] && get_sort x = bool_sort && get_sort y = bool_sort
    then Some (x, y) else None
  | _ -> None

let ite_eq_equivalent (a b:expr) : bool =
  match ite_eq_parts a, conjunction_parts b with
  | Some (c, t, u, k), Some (x, y) ->
    let at = R.mk_eq_expr t k in
    let au = R.mk_eq_expr u k in
    (y = R.mk_not_expr c && eq_truth_equivalent at R.false_expr && atom_equivalent au x) ||
    (y = c && eq_truth_equivalent au R.false_expr && atom_equivalent at x)
  | _, _ -> false

let equivalent (a b:expr) : bool =
  term_equivalent a b || eq_eq_equivalent a b ||
  eq_truth_equivalent a b || eq_truth_equivalent b a || ite_eq_equivalent a b

(* ----------------------------------------------------------------- *)
(* Sort-indexed exhaustive finite-field clause checker                 *)
(* ----------------------------------------------------------------- *)

let max_assignments : nat = 4096

let leaf (p:pos) (tbl:list expr) (v:nat -> int) (e:expr) : option int =
  if get_sort e = ff_sort p
  then (match index_of e tbl with Some k -> Some (v k) | None -> None)
  else None

let rec eval_ff (p:pos) (tbl:list expr) (v:nat -> int) (e:expr)
  : Tot (option int) (decreases e) =
  match numeral e with
  | Some (q, n) -> if q = p then Some n else None
  | None ->
    (match e with
     | App f args ->
       (match operation_at f args with
        | Some (q, op) ->
          if q <> p then None
          else (match eval_ffs p tbl v args with
                | Some xs -> Some (calculate p op xs)
                | None -> None)
        | None ->
          (match args with
           | [c; t; u] ->
             if f = A.term_ite_decl (ff_sort p) && get_sort c = bool_sort &&
                get_sort t = ff_sort p && get_sort u = ff_sort p
             then (match eval_bool p tbl v c with
                   | Some true -> eval_ff p tbl v t
                   | Some false -> eval_ff p tbl v u
                   | None -> None)
             else leaf p tbl v e
           | _ -> leaf p tbl v e))
     | _ -> leaf p tbl v e)

and eval_ffs (p:pos) (tbl:list expr) (v:nat -> int) (args:list expr)
  : Tot (option (list int)) (decreases args) =
  match args with
  | [] -> Some []
  | a :: rest ->
    (match eval_ff p tbl v a, eval_ffs p tbl v rest with
     | Some x, Some xs -> Some (x :: xs)
     | _, _ -> None)

and eval_bool (p:pos) (tbl:list expr) (v:nat -> int) (e:expr)
  : Tot (option bool) (decreases e) =
  match e with
  | App f args ->
    if get_sort e <> bool_sort then None
    else if C.canonical_true f && args = [] then Some true
    else if C.canonical_false f && args = [] then Some false
    else if C.canonical_not f then
      (match args with
       | [a] -> (match eval_bool p tbl v a with Some b -> Some (not b) | None -> None)
       | _ -> None)
    else if C.canonical_or f then eval_or p tbl v args
    else if C.canonical_and f then eval_and p tbl v args
    else if C.canonical_eq f then
      (match args with
       | [a; b] ->
         if get_sort a = ff_sort p && get_sort b = ff_sort p then
           (match eval_ff p tbl v a, eval_ff p tbl v b with
            | Some x, Some y -> Some (x = y)
            | _, _ -> None)
         else if get_sort a = bool_sort && get_sort b = bool_sort then
           (match eval_bool p tbl v a, eval_bool p tbl v b with
            | Some x, Some y -> Some (x = y)
            | _, _ -> None)
         else None
       | _ -> None)
    else None
  | _ -> None

and eval_or (p:pos) (tbl:list expr) (v:nat -> int) (args:list expr)
  : Tot (option bool) (decreases args) =
  match args with
  | [] -> Some false
  | a :: rest ->
    (match eval_bool p tbl v a, eval_or p tbl v rest with
     | Some x, Some y -> Some (x || y)
     | _, _ -> None)

and eval_and (p:pos) (tbl:list expr) (v:nat -> int) (args:list expr)
  : Tot (option bool) (decreases args) =
  match args with
  | [] -> Some true
  | a :: rest ->
    (match eval_bool p tbl v a, eval_and p tbl v rest with
     | Some x, Some y -> Some (x && y)
     | _, _ -> None)

let add_leaf (tbl:list expr) (e:expr) : list expr =
  if L.mem e tbl then tbl else L.append tbl [e]

let rec leaves (p:int) (tbl:list expr) (e:expr) : Tot (list expr) (decreases e) =
  match numeral e with
  | Some _ -> tbl
  | None ->
    (match e with
     | App f args ->
       if Some? (operation_at f args) || get_sort e <> ff_sort p || Some? (A.ite_parts e)
       then leaves_args p tbl args
       else add_leaf tbl e
     | _ -> if get_sort e = ff_sort p then add_leaf tbl e else tbl)

and leaves_args (p:int) (tbl:list expr) (args:list expr)
  : Tot (list expr) (decreases args) =
  match args with
  | [] -> tbl
  | a :: rest -> leaves_args p (leaves p tbl a) rest

let rec within_budget (p:int) (n:nat) (acc:int) : Tot bool (decreases n) =
  if acc > max_assignments then false
  else if n = 0 then true
  else within_budget p (n - 1) (acc * p)

let with_head (f:list int -> bool) (x:int) (r:list int) : bool = f (x :: r)

let rec for_all_vectors (p:nat) (n:nat) (f:list int -> bool)
  : Tot bool (decreases %[n; 0; 0]) =
  if n = 0 then f [] else for_all_heads p p (n - 1) f

and for_all_heads (p:nat) (k:nat) (n:nat) (f:list int -> bool)
  : Tot bool (decreases %[n; 1; k]) =
  if k = 0 then true
  else for_all_vectors p n (with_head f (k - 1)) && for_all_heads p (k - 1) n f

let vector_value (r:list int) : nat -> int =
  fun k -> if k < L.length r then L.index r k else 0

let clause_true (p:pos) (tbl:list expr) (e:expr) (r:list int) : bool =
  eval_bool p tbl (vector_value r) e = Some true

let exhaustive_clause (e:expr) : bool =
  match find_modulus e with
  | None -> false
  | Some p ->
    if p >= 2 && D.scoped [] e && get_sort e = bool_sort then
      let tbl = leaves p [] e in
      if within_budget p (L.length tbl) 1 && L.for_all (closed_ff p) tbl
      then for_all_vectors p (L.length tbl) (clause_true p tbl e)
      else false
    else false

(* ----------------------------------------------------------------- *)
(* Polynomial translation and equality-rewrite soundness               *)
(* ----------------------------------------------------------------- *)

val lemma_diff_mod (p:pos) (x y:int)
  : Lemma (requires (x - y) % p == 0) (ensures x % p == y % p)

val lemma_zero_mod_poly (v:nat -> int) (p:pos) (q:poly)
  : Lemma (requires zero_mod p q) (ensures peval v q % p == 0)


val lemma_atom_poly_sem (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                        (m:model base schema p)
                        (rho:V.environment base (S.signature schema) [])
                        (tbl:list expr) (e:expr) (q:poly)
  : Lemma (requires D.scoped [] e /\ get_sort e == ff_sort p /\
                    D.scoped_args [] tbl /\ atom_poly tbl e == Some q)
          (ensures peval (valuation schema p m rho tbl) q % p ==
                   residue schema p m rho e)

#push-options "--fuel 4 --ifuel 2"
val lemma_to_poly_sem (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                          (m:model base schema p)
                          (rho:V.environment base (S.signature schema) [])
                          (tbl:list expr) (e:expr) (q:poly)
  : Lemma (requires D.scoped [] e /\ get_sort e == ff_sort p /\
                    D.scoped_args [] tbl /\ to_poly p tbl e == Some q)
          (ensures peval (valuation schema p m rho tbl) q % p ==
                   residue schema p m rho e)


val lemma_to_polys_sem (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                       (m:model base schema p)
                       (rho:V.environment base (S.signature schema) [])
                       (tbl:list expr) (args:list expr) (qs:list poly)
  : Lemma (requires D.scoped_args [] args /\ args_have_sort p args /\
                    D.scoped_args [] tbl /\ to_polys p tbl args == Some qs)
          (ensures match_list (valuation schema p m rho tbl) p qs
                   (expressions_residues schema p m rho args))


#pop-options

val lemma_difference_sem (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                         (m:model base schema p)
                         (rho:V.environment base (S.signature schema) [])
                         (tbl:list expr) (a b:expr) (d:poly)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == ff_sort p /\ get_sort b == ff_sort p /\
                    D.scoped_args [] tbl /\ difference p tbl a b == Some d)
          (ensures peval (valuation schema p m rho tbl) d % p ==
                   (residue schema p m rho a - residue schema p m rho b) % p)

val lemma_residues_equal (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                         (m:model base schema p) (x y:int)
  : Lemma (requires 0 <= x /\ x < p /\ 0 <= y /\ y < p)
          (ensures ((x - y) % p == 0) <==> x == y)

val lemma_collect_scoped (p:int) (tbl:list expr) (e:expr)
  : Lemma (requires D.scoped_args [] tbl /\ D.scoped [] e)
          (ensures D.scoped_args [] (collect p tbl e))


val lemma_collect_args_scoped (p:int) (tbl args:list expr)
  : Lemma (requires D.scoped_args [] tbl /\ D.scoped_args [] args)
          (ensures D.scoped_args [] (collect_args p tbl args))


val lemma_term_equivalent_sound (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                                (m:model base schema p)
                                (rho:V.environment base (S.signature schema) [])
                                (a b:expr)
  : Lemma (requires term_equivalent a b /\ shared_modulus a b == Some p)
          (ensures evaluate_at schema p m [] rho a ==
                   evaluate_at schema p m [] rho b)

val lemma_boolean_evaluations_equal (#base:sort -> Type0) (schema:S.checked_schema)
                                    (p:pos) (m:model base schema p)
                                    (rho:V.environment base (S.signature schema) [])
                                    (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == bool_sort /\ get_sort b == bool_sort /\
                    truth_at schema p m [] rho a == truth_at schema p m [] rho b)
          (ensures evaluate_at schema p m [] rho a == evaluate_at schema p m [] rho b)

val lemma_prune_mod (v:nat -> int) (p:pos) (q:poly)
  : Lemma (ensures peval v (prune p q) % p == peval v q % p)


val lemma_eq_collect_scoped (p:int) (tbl:list expr) (e:expr)
  : Lemma (requires D.scoped_args [] tbl /\ D.scoped [] e)
          (ensures D.scoped_args [] (eq_collect p tbl e))

val lemma_eq_diff_sem (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                      (m:model base schema p)
                      (rho:V.environment base (S.signature schema) [])
                      (tbl:list expr) (e:expr) (d:poly)
  : Lemma (requires D.scoped [] e /\ D.scoped_args [] tbl /\
                    eq_diff p tbl e == Some d)
          (ensures truth_at schema p m [] rho e ==
                   (peval (valuation schema p m rho tbl) d % p == 0))

val lemma_true_false_values (#base:sort -> Type0) (schema:S.checked_schema)
                            (p:pos) (m:model base schema p)
                            (rho:V.environment base (S.signature schema) [])
  : Lemma (truth_at schema p m [] rho R.true_expr == true /\
           truth_at schema p m [] rho R.false_expr == false)

val lemma_eq_truth_equivalent_sound (#base:sort -> Type0) (schema:S.checked_schema)
                                    (p:pos) (m:model base schema p)
                                    (rho:V.environment base (S.signature schema) [])
                                    (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\
                    eq_truth_equivalent a b /\ atom_modulus a == Some p)
          (ensures truth_at schema p m [] rho a == truth_at schema p m [] rho b)

val lemma_scaled_zero (p:pos) (y x k:int)
  : Lemma (requires (y - k * x) % p == 0)
          (ensures x % p == 0 ==> y % p == 0)

val lemma_same_zero_set_sound (v:nat -> int) (p:pos) (d1 d2:poly)
  : Lemma (requires same_zero_set p d1 d2)
          (ensures (peval v d1 % p == 0 <==> peval v d2 % p == 0))

val lemma_eq_eq_equivalent_sound (#base:sort -> Type0) (schema:S.checked_schema)
                                 (p:pos) (m:model base schema p)
                                 (rho:V.environment base (S.signature schema) [])
                                 (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\
                    eq_eq_equivalent a b /\
                    (match atom_modulus a with
                     | Some q -> q == p
                     | None -> atom_modulus b == Some p))
          (ensures truth_at schema p m [] rho a == truth_at schema p m [] rho b)

val lemma_eq_atom_truth (#base:sort -> Type0) (schema:S.checked_schema)
                        (p:pos) (m:model base schema p)
                        (rho:V.environment base (S.signature schema) [])
                        (e s t:expr)
  : Lemma (requires D.scoped [] e /\ D.scoped [] s /\ D.scoped [] t /\
                    get_sort s == get_sort t /\ eq_parts e == Some (s, t))
          (ensures truth_at schema p m [] rho e ==
                   (evaluate_at schema p m [] rho s ==
                    evaluate_at schema p m [] rho t))

let atom_equivalent_at_modulus (p:int) (atom x:expr) : bool =
  x = atom ||
  (match atom_modulus atom with
   | Some q -> q = p
   | None -> atom_modulus x = Some p)

val lemma_atom_equivalent_modulus (p:int) (atom x:expr)
  : Lemma (requires atom_equivalent_at_modulus p atom x)
          (ensures x == atom \/
                   (match atom_modulus atom with
                    | Some q -> q == p
                    | None -> atom_modulus x == Some p))

val lemma_atom_equivalent_truth (#base:sort -> Type0) (schema:S.checked_schema)
                                (p:pos) (m:model base schema p)
                                (rho:V.environment base (S.signature schema) [])
                                (atom x:expr)
  : Lemma (requires D.scoped [] atom /\ D.scoped [] x /\
                    atom_equivalent atom x /\
                    atom_equivalent_at_modulus p atom x)
          (ensures truth_at schema p m [] rho atom ==
                   truth_at schema p m [] rho x)

let ite_eq_sound_at_modulus (p:int) (a b:expr) : bool =
  match ite_eq_parts a, conjunction_parts b with
  | Some (c, t, u, k), Some (x, y) ->
    let at = R.mk_eq_expr t k in
    let au = R.mk_eq_expr u k in
    if y = R.mk_not_expr c then
      atom_modulus at = Some p && atom_equivalent_at_modulus p au x
    else if y = c then
      atom_modulus au = Some p && atom_equivalent_at_modulus p at x
    else false
  | _, _ -> false

val lemma_ite_eq_modulus_parts (p:int) (a b c t u k x y:expr)
  : Lemma (requires ite_eq_parts a == Some (c, t, u, k) /\
                    conjunction_parts b == Some (x, y) /\
                    ite_eq_sound_at_modulus p a b)
          (ensures
            (y == R.mk_not_expr c ==>
             atom_modulus (R.mk_eq_expr t k) == Some p /\
             atom_equivalent_at_modulus p (R.mk_eq_expr u k) x) /\
            (y == c ==>
             atom_modulus (R.mk_eq_expr u k) == Some p /\
             atom_equivalent_at_modulus p (R.mk_eq_expr t k) x))

val lemma_conjunction_parts_scoped (e x y:expr)
  : Lemma (requires D.scoped [] e /\ conjunction_parts e == Some (x, y))
          (ensures D.scoped [] x /\ D.scoped [] y)

val lemma_false_atom (#base:sort -> Type0) (schema:S.checked_schema)
                     (p:pos) (m:model base schema p)
                     (rho:V.environment base (S.signature schema) [])
                     (atom:expr)
  : Lemma (requires D.scoped [] atom /\
                    eq_truth_equivalent atom R.false_expr /\
                    atom_modulus atom == Some p)
          (ensures not (truth_at schema p m [] rho atom))

#push-options "--fuel 8 --ifuel 4"
val lemma_conjunction_truth (#base:sort -> Type0) (schema:S.checked_schema)
                            (p:pos) (m:model base schema p)
                            (rho:V.environment base (S.signature schema) [])
                            (e x y:expr)
  : Lemma (requires D.scoped [] e /\ D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == bool_sort /\ get_sort y == bool_sort /\
                    conjunction_parts e == Some (x, y))
          (ensures truth_at schema p m [] rho e ==
                   (truth_at schema p m [] rho x &&
                    truth_at schema p m [] rho y))

#pop-options

val lemma_ite_eq_equivalent_sound (#base:sort -> Type0) (schema:S.checked_schema)
                                  (p:pos) (m:model base schema p)
                                  (rho:V.environment base (S.signature schema) [])
                                  (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\
                    ite_eq_equivalent a b /\
                    ite_eq_sound_at_modulus p a b)
          (ensures truth_at schema p m [] rho a ==
                   truth_at schema p m [] rho b)

val lemma_equivalent_sound (#base:sort -> Type0) (schema:S.checked_schema)
                           (p:pos) (m:model base schema p)
                           (rho:V.environment base (S.signature schema) [])
                           (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ equivalent a b /\
                    get_sort a == get_sort b /\
                    (term_equivalent a b ==> shared_modulus a b == Some p) /\
                    (eq_truth_equivalent a b ==> atom_modulus a == Some p) /\
                    (eq_truth_equivalent b a ==> atom_modulus b == Some p) /\
                    (eq_eq_equivalent a b ==>
                      (match atom_modulus a with
                       | Some q -> q == p
                       | None -> atom_modulus b == Some p)) /\
                    (ite_eq_equivalent a b ==> ite_eq_sound_at_modulus p a b))
          (ensures evaluate_at schema p m [] rho a ==
                   evaluate_at schema p m [] rho b)

let rec residues_in_range (p:int) (xs:list int) : Tot bool (decreases xs) =
  match xs with
  | [] -> true
  | x :: rest -> 0 <= x && x < p && residues_in_range p rest

let expression_residue_at (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                           (m:model base schema p)
                           (rho:V.environment base (S.signature schema) [])
                           (tbl:list expr{D.scoped_args [] tbl}) (k:nat) : GTot int =
  let xs = expressions_residues schema p m rho tbl in
  if k < L.length xs then L.index xs k else 0

let field_agrees (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                 (m:model base schema p)
                 (rho:V.environment base (S.signature schema) [])
                 (tbl:list expr{D.scoped_args [] tbl}) (v:nat -> int) : prop =
  forall (k:nat). k < L.length tbl ==>
    v k == expression_residue_at schema p m rho tbl k

val lemma_field_leaf (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                     (m:model base schema p)
                     (rho:V.environment base (S.signature schema) [])
                     (tbl:list expr{D.scoped_args [] tbl})
                     (v:nat -> int) (e:expr) (n:int)
  : Lemma (requires field_agrees schema p m rho tbl v /\
                    D.scoped_args [] tbl /\ D.scoped [] e /\
                    leaf p tbl v e == Some n)
          (ensures residue schema p m rho e == n)

#push-options "--fuel 8 --ifuel 4"
val lemma_eval_ff (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                      (m:model base schema p)
                      (rho:V.environment base (S.signature schema) [])
                      (tbl:list expr) (v:nat -> int) (e:expr) (n:int)
  : Lemma (requires p >= 2 /\ D.scoped [] e /\
                    D.scoped_args [] tbl /\
                    field_agrees schema p m rho tbl v /\
                    eval_ff p tbl v e == Some n)
          (ensures residue schema p m rho e == n)


val lemma_eval_ffs (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                   (m:model base schema p)
                   (rho:V.environment base (S.signature schema) [])
                   (tbl:list expr) (v:nat -> int) (args:list expr) (xs:list int)
  : Lemma (requires p >= 2 /\ D.scoped_args [] args /\ D.scoped_args [] tbl /\
                    field_agrees schema p m rho tbl v /\
                    eval_ffs p tbl v args == Some xs)
          (ensures xs == expressions_residues schema p m rho args)


val lemma_eval_bool (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                    (m:model base schema p)
                    (rho:V.environment base (S.signature schema) [])
                    (tbl:list expr) (v:nat -> int) (e:expr) (b:bool)
  : Lemma (requires p >= 2 /\ D.scoped [] e /\ get_sort e == bool_sort /\
                    D.scoped_args [] tbl /\
                    field_agrees schema p m rho tbl v /\
                    eval_bool p tbl v e == Some b)
          (ensures truth_at schema p m [] rho e == b)


val lemma_eval_or (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                  (m:model base schema p)
                  (rho:V.environment base (S.signature schema) [])
                  (tbl:list expr) (v:nat -> int) (args:list expr) (b:bool)
  : Lemma (requires p >= 2 /\ D.scoped_args [] args /\ D.scoped_args [] tbl /\
                    field_agrees schema p m rho tbl v /\
                    eval_or p tbl v args == Some b)
          (ensures b == B.geval_args
                    (SS.truth_at schema m.booleans m.scalar_model
                      (override schema p m) [] rho)
                    B.Or (L.map B.Atom args))


val lemma_eval_and (#base:sort -> Type0) (schema:S.checked_schema) (p:pos)
                   (m:model base schema p)
                   (rho:V.environment base (S.signature schema) [])
                   (tbl:list expr) (v:nat -> int) (args:list expr) (b:bool)
  : Lemma (requires p >= 2 /\ D.scoped_args [] args /\ D.scoped_args [] tbl /\
                    field_agrees schema p m rho tbl v /\
                    eval_and p tbl v args == Some b)
          (ensures b == B.geval_args
                    (SS.truth_at schema m.booleans m.scalar_model
                      (override schema p m) [] rho)
                    B.And (L.map B.Atom args))


#pop-options

val lemma_leaves_args_scoped (p:int) (tbl args:list expr)
  : Lemma (requires D.scoped_args [] tbl /\ D.scoped_args [] args)
          (ensures D.scoped_args [] (leaves_args p tbl args))


val lemma_leaves_scoped (p:int) (tbl:list expr) (e:expr)
  : Lemma (requires D.scoped_args [] tbl /\ D.scoped [] e)
          (ensures D.scoped_args [] (leaves p tbl e))


val lemma_residues_range (#base:sort -> Type0) (schema:S.checked_schema)
                             (p:pos) (m:model base schema p)
                             (rho:V.environment base (S.signature schema) [])
                             (tbl:list expr)
  : Lemma (requires D.scoped_args [] tbl /\ L.for_all (closed_ff p) tbl)
          (ensures residues_in_range p
                    (expressions_residues schema p m rho tbl))


let rec power (p:int) (n:nat) : Tot int (decreases n) =
  if n = 0 then 1 else p * power p (n - 1)

val lemma_for_all_vectors (p:nat) (n:nat) (f:list int -> bool) (r:list int)
  : Lemma (requires for_all_vectors p n f /\ L.length r == n /\
                    residues_in_range p r)
          (ensures f r)


val lemma_for_all_heads (p:nat) (k:nat) (n:nat) (f:list int -> bool)
                        (x:int) (rest:list int)
  : Lemma (requires for_all_heads p k n f /\ 0 <= x /\ x < k /\
                    L.length rest == n /\ residues_in_range p rest)
          (ensures f (x :: rest))


val lemma_field_agrees_residues (#base:sort -> Type0) (schema:S.checked_schema)
                                (p:pos) (m:model base schema p)
                                (rho:V.environment base (S.signature schema) [])
                                (tbl:list expr)
  : Lemma (requires D.scoped_args [] tbl)
          (ensures field_agrees schema p m rho tbl
                    (vector_value (expressions_residues schema p m rho tbl)))

val lemma_exhaustive_clause_sound (#base:sort -> Type0) (schema:S.checked_schema)
                                  (p:pos) (m:model base schema p)
                                  (rho:V.environment base (S.signature schema) [])
                                  (e:expr)
  : Lemma (requires exhaustive_clause e /\ find_modulus e == Some p /\
                    D.scoped [] e /\ get_sort e == bool_sort)
          (ensures truth_at schema p m [] rho e)
