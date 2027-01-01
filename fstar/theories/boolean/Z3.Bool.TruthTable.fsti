module Z3.Bool.TruthTable

open FStar.List.Tot
module Ast = Z3.Ast.Syntax
module Basic = Z3.Bool.Semantics

type nary_op =
  | And
  | Or
  | Xor

type formula (a:Type) =
  | Atom : atom:a -> formula a
  | Bool : value:bool -> formula a
  | Nary : op:nary_op -> args:list (formula a) -> formula a
  | Not : arg:formula a -> formula a
  | Implies : lhs:formula a -> rhs:formula a -> formula a
  | Eq : lhs:formula a -> rhs:formula a -> formula a

type expr = Ast.expr
type skeleton = formula expr

let boolean_ite (#a:Type) (c t e:formula a) : formula a =
  match c, t, e with
  | Bool b, _, _ -> if b then t else e
  | _, Bool true, _ -> Nary Or [c; e]
  | _, Bool false, _ -> Nary And [Not c; e]
  | _, _, Bool true -> Nary Or [Not c; t]
  | _, _, Bool false -> Nary And [c; t]
  | _, _, _ -> Nary Or [Nary And [c; t]; Nary And [Not c; e]]

let neutral (op:nary_op) : bool =
  match op with And -> true | Or -> false | Xor -> false

let combine (op:nary_op) (x y:bool) : bool =
  match op with And -> x && y | Or -> x || y | Xor -> x <> y

let rec eval (#a:Type) (rho:a -> bool) (e:formula a)
  : Tot bool (decreases e)
= match e with
  | Atom a -> rho a
  | Bool b -> b
  | Nary op args -> eval_args rho op args
  | Not x -> not (eval rho x)
  | Implies x y -> not (eval rho x) || eval rho y
  | Eq x y -> eval rho x = eval rho y

and eval_args (#a:Type) (rho:a -> bool) (op:nary_op)
    (args:list (formula a)) : Tot bool (decreases args)
= match args with
  | [] -> neutral op
  | x :: xs -> combine op (eval rho x) (eval_args rho op xs)

#push-options "--fuel 6"
val lemma_boolean_ite_eval (#a:Type) (rho:a -> bool) (c t e:formula a)
  : Lemma (eval rho (boolean_ite c t e) ==
           (if eval rho c then eval rho t else eval rho e))

#pop-options

(* The ghost twin of `eval`, for valuations that are themselves ghost,
   such as the truth of an atom under `Z3.Ast.Syntax.eval`. `eval` stays the
   executable evaluator that `check_rows` runs; `lemma_geval_eval` proves
   the two agree on every executable valuation. *)
let rec geval (#a:Type) (rho:a -> GTot bool) (e:formula a)
  : GTot bool (decreases e)
= match e with
  | Atom a -> rho a
  | Bool b -> b
  | Nary op args -> geval_args rho op args
  | Not x -> not (geval rho x)
  | Implies x y -> not (geval rho x) || geval rho y
  | Eq x y -> geval rho x = geval rho y

and geval_args (#a:Type) (rho:a -> GTot bool) (op:nary_op)
    (args:list (formula a)) : GTot bool (decreases args)
= match args with
  | [] -> neutral op
  | x :: xs -> combine op (geval rho x) (geval_args rho op xs)

let rec lemma_geval_eval (#a:Type) (rho:a -> bool) (e:formula a)
  : Lemma (ensures geval rho e == eval rho e) (decreases e)
= match e with
  | Atom _ | Bool _ -> ()
  | Nary op args -> lemma_geval_eval_args rho op args
  | Not x -> lemma_geval_eval rho x
  | Implies x y | Eq x y -> lemma_geval_eval rho x; lemma_geval_eval rho y

and lemma_geval_eval_args (#a:Type) (rho:a -> bool) (op:nary_op) (args:list (formula a))
  : Lemma (ensures geval_args rho op args == eval_args rho op args) (decreases args)
= match args with
  | [] -> ()
  | x :: xs -> lemma_geval_eval rho x; lemma_geval_eval_args rho op xs

val lemma_boolean_ite_geval (#a:Type) (rho:a -> GTot bool) (c t e:formula a)
  : Lemma (geval rho (boolean_ite c t e) ==
           (if geval rho c then geval rho t else geval rho e))

type bool_op =
  | BTrue
  | BFalse
  | BNary : op:nary_op -> bool_op
  | BNot
  | BImplies
  | BEq
  | BIte
  | Opaque

let is_bool (e:expr) : bool = Ast.sort_eq (Ast.get_sort e) Ast.bool_sort

let rec bool_domain (domain:list Ast.sort)
  : Tot bool (decreases domain)
= match domain with
  | [] -> true
  | s :: tl -> Ast.sort_eq s Ast.bool_sort && bool_domain tl

let rec bool_args (args:list expr) : Tot bool (decreases args)
= match args with
  | [] -> true
  | a :: tl -> is_bool a && bool_args tl

(* Use the existing basic-family tags, never declaration names. Equality
   over non-Boolean arguments and malformed applications stay opaque. *)
let classify (f:Ast.func_decl) (arity:nat) : bool_op =
  if not (Ast.sort_eq f.range Ast.bool_sort &&
          bool_domain f.domain && length f.domain = arity &&
          f.int_params = []) then Opaque
  else if Basic.is_basic_op f Basic.Op_true && arity = 0 then BTrue
  else if Basic.is_basic_op f Basic.Op_false && arity = 0 then BFalse
  else if Basic.is_basic_op f Basic.Op_and then BNary And
  else if Basic.is_basic_op f Basic.Op_or then BNary Or
  else if Basic.is_basic_op f Basic.Op_xor then BNary Xor
  else if Basic.is_basic_op f Basic.Op_not && arity = 1 then BNot
  else if Basic.is_basic_op f Basic.Op_implies && arity = 2 then BImplies
  else if Basic.is_basic_op f Basic.Op_eq && arity = 2 then BEq
  else if Basic.is_basic_op f Basic.Op_ite && arity = 3 then BIte
  else Opaque

let classify_app (f:Ast.func_decl) (args:list expr) : bool_op =
  if Ast.sorts_match args f.domain then classify f (length args) else Opaque

(* Check shared boundaries before inspecting children, regardless of the
   remaining depth at this occurrence. *)
let rec cut_with_boundaries (boundaries:list expr) (depth:nat) (e:expr)
  : Tot skeleton (decreases e)
= if mem e boundaries then Atom e
  else match e with
  | Ast.Var _ _ -> Atom e
  | Ast.Quantifier _ _ _ _ -> Atom e
  | Ast.App f args ->
    match classify_app f args with
    | BTrue -> Bool true
    | BFalse -> Bool false
    | BNary op ->
      if depth = 0 then Atom e
      else Nary op (cut_args_with_boundaries boundaries (depth - 1) args)
    | BNot ->
      (match args with
       | [x] ->
         if depth = 0 then Atom e
         else Not (cut_with_boundaries boundaries (depth - 1) x)
       | _ -> Atom e)
    | BImplies ->
      (match args with
       | [x; y] ->
         if depth = 0 then Atom e
         else Implies (cut_with_boundaries boundaries (depth - 1) x)
                      (cut_with_boundaries boundaries (depth - 1) y)
       | _ -> Atom e)
    | BEq ->
      (match args with
       | [x; y] ->
         if depth = 0 then Atom e
         else Eq (cut_with_boundaries boundaries (depth - 1) x)
                 (cut_with_boundaries boundaries (depth - 1) y)
       | _ -> Atom e)
    | BIte ->
      (match args with
       | [c; t; f] ->
         if depth = 0 then Atom e
         else boolean_ite (cut_with_boundaries boundaries (depth - 1) c)
                          (cut_with_boundaries boundaries (depth - 1) t)
                          (cut_with_boundaries boundaries (depth - 1) f)
       | _ -> Atom e)
    | Opaque -> Atom e

and cut_args_with_boundaries (boundaries:list expr) (depth:nat) (args:list expr)
  : Tot (list skeleton) (decreases args)
= match args with
  | [] -> []
  | x :: xs ->
    cut_with_boundaries boundaries depth x ::
    cut_args_with_boundaries boundaries depth xs

let cut (depth:nat) (e:expr) : skeleton =
  cut_with_boundaries [] depth e

let cut_args (depth:nat) (args:list expr) : list skeleton =
  cut_args_with_boundaries [] depth args

(* Include nodes at the cutoff, but never descend through opaque nodes.
   Constants need no atom and are excluded from boundary discovery. *)
let rec candidate_nodes (depth:nat) (e:expr)
  : Tot (list expr) (decreases e)
= match e with
  | Ast.Var _ _ -> [e]
  | Ast.Quantifier _ _ _ _ -> [e]
  | Ast.App f args ->
    match classify_app f args with
    | BTrue -> []
    | BFalse -> []
    | Opaque -> [e]
    | _ ->
      e :: (if depth = 0 then [] else candidate_args (depth - 1) args)

and candidate_args (depth:nat) (args:list expr)
  : Tot (list expr) (decreases args)
= match args with
  | [] -> []
  | x :: xs -> append (candidate_nodes depth x) (candidate_args depth xs)

let rec support (#a:Type) (e:formula a)
  : Tot (list a) (decreases e)
= match e with
  | Atom a -> [a]
  | Bool _ -> []
  | Nary _ args -> support_args args
  | Not x -> support x
  | Implies x y -> append (support x) (support y)
  | Eq x y -> append (support x) (support y)

and support_args (#a:Type) (args:list (formula a))
  : Tot (list a) (decreases args)
= match args with
  | [] -> []
  | x :: xs -> append (support x) (support_args xs)

let rec unique (#a:eqtype) (xs:list a)
  : Tot (list a) (decreases xs)
= match xs with
  | [] -> []
  | x :: tl ->
    let rest = unique tl in
    if mem x rest then rest else x :: rest

(* The distinct atoms of a formula, collected in one pass: `unique` fused with
   `support`. Unseen atoms are consed onto the accumulator, so argument lists
   are walked by tail calls, no list of atom occurrences is built, and the
   stack depth is bounded by the nesting depth of the formula. Only
   membership matters to truth-table checking, which atoms_into preserves. *)
let rec atoms_into (#a:eqtype) (e:formula a) (acc:list a)
  : Tot (list a) (decreases e)
= match e with
  | Atom x -> if mem x acc then acc else x :: acc
  | Bool _ -> acc
  | Nary _ args -> atoms_args_into args acc
  | Not x -> atoms_into x acc
  | Implies x y -> atoms_into y (atoms_into x acc)
  | Eq x y -> atoms_into y (atoms_into x acc)

and atoms_args_into (#a:eqtype) (args:list (formula a)) (acc:list a)
  : Tot (list a) (decreases args)
= match args with
  | [] -> acc
  | x :: xs -> atoms_args_into xs (atoms_into x acc)

let atoms (#a:eqtype) (e:formula a) : list a = atoms_into e []

let atoms_pair (#a:eqtype) (s t:formula a) : list a = atoms_into t (atoms_into s [])

val lemma_atoms_into_mem (#a:eqtype) (e:formula a) (acc:list a)
  : Lemma (forall x. mem x (atoms_into e acc) <==> mem x (support e) \/ mem x acc)

val lemma_atoms_mem (#a:eqtype) (e:formula a)
  : Lemma (forall x. mem x (atoms e) <==> mem x (support e))

val lemma_atoms_pair_mem (#a:eqtype) (s t:formula a)
  : Lemma (forall x. mem x (atoms_pair s t) <==> mem x (support s) \/ mem x (support t))

let rec intersect (#a:eqtype) (xs ys:list a)
  : Tot (list a) (decreases xs)
= match xs with
  | [] -> []
  | x :: tl ->
    if mem x ys then x :: intersect tl ys else intersect tl ys

let common_boundaries (depth:nat) (s t:expr) : list expr =
  unique (intersect (candidate_nodes depth s) (candidate_nodes depth t))

let update (#a:eqtype) (rho:a -> bool) (x:a) (b:bool) : a -> bool =
  fun y -> if y = x then b else rho y

(* Stream the truth-table rows in a common variable order. No independent
   renaming or permutation of the two formulas' atoms is allowed. *)
let rec check_rows (#a:eqtype) (atoms:list a) (rho:a -> bool) (s t:formula a)
  : Tot bool (decreases atoms)
= match atoms with
  | [] -> eval rho s = eval rho t
  | a :: tl ->
    check_rows tl (update rho a false) s t &&
    check_rows tl (update rho a true) s t

let bounded_bool_equiv (depth:nat) (width:nat) (s t:expr) : bool =
  if s = t then true
  else if not (is_bool s && is_bool t) then false
  else
    let boundaries = common_boundaries depth s t in
    let cs = cut_with_boundaries boundaries depth s in
    let ct = cut_with_boundaries boundaries depth t in
    let atoms = atoms_pair cs ct in
    if length atoms > width then false
    else check_rows atoms (fun _ -> false) cs ct

val lemma_bounded_width (depth:nat) (width:nat) (s t:expr)
  : Lemma
      (requires bounded_bool_equiv depth width s t /\ s <> t)
      (ensures
        (let boundaries = common_boundaries depth s t in
        length (atoms_pair (cut_with_boundaries boundaries depth s)
                           (cut_with_boundaries boundaries depth t)) <= width))

val lemma_mem_append (#a:eqtype) (xs ys:list a)
  : Lemma
      (forall x. mem x (append xs ys) <==> mem x xs \/ mem x ys)


val lemma_unique_mem (#a:eqtype) (xs:list a)
  : Lemma (forall x. mem x (unique xs) <==> mem x xs)


val lemma_intersect_mem (#a:eqtype) (xs ys:list a)
  : Lemma
      (forall x. mem x (intersect xs ys) <==> mem x xs /\ mem x ys)


val lemma_common_boundaries (depth:nat) (s t:expr)
  : Lemma
      (forall x. mem x (common_boundaries depth s t) <==>
        mem x (candidate_nodes depth s) /\ mem x (candidate_nodes depth t))

val lemma_cut_at_boundary (boundaries:list expr) (depth:nat) (e:expr)
  : Lemma
      (requires mem e boundaries)
      (ensures cut_with_boundaries boundaries depth e == Atom e)

val lemma_eval_agree (#a:eqtype) (rho sigma:a -> bool) (e:formula a)
  : Lemma
      (requires forall x. mem x (support e) ==> rho x == sigma x)
      (ensures eval rho e == eval sigma e)


val lemma_eval_args_agree (#a:eqtype) (rho sigma:a -> bool)
    (op:nary_op) (args:list (formula a))
  : Lemma
      (requires forall x. mem x (support_args args) ==> rho x == sigma x)
      (ensures eval_args rho op args == eval_args sigma op args)


val lemma_geval_agree (#a:eqtype) (rho:a -> bool) (sigma:a -> GTot bool) (e:formula a)
  : Lemma
      (requires forall x. mem x (support e) ==> rho x == sigma x)
      (ensures eval rho e == geval sigma e)


val lemma_geval_args_agree (#a:eqtype) (rho:a -> bool) (sigma:a -> GTot bool)
    (op:nary_op) (args:list (formula a))
  : Lemma
      (requires forall x. mem x (support_args args) ==> rho x == sigma x)
      (ensures eval_args rho op args == geval_args sigma op args)


let rec lookup (#a:eqtype) (table:list (a & bool)) (x:a) : Tot bool (decreases table) =
  match table with
  | [] -> false
  | (y, b) :: rest -> if y = x then b else lookup rest x

let rec tabulate (#a:eqtype) (sigma:a -> GTot bool) (atoms:list a)
  : GTot (list (a & bool)) (decreases atoms) =
  match atoms with
  | [] -> []
  | x :: rest -> (x, sigma x) :: tabulate sigma rest

let freeze (#a:eqtype) (sigma:a -> GTot bool) (atoms:list a) : GTot (a -> bool) =
  let table = tabulate sigma atoms in
  fun x -> lookup table x

val lemma_tabulate (#a:eqtype) (sigma:a -> GTot bool) (atoms:list a) (x:a)
  : Lemma (requires mem x atoms) (ensures lookup (tabulate sigma atoms) x == sigma x)


val lemma_freeze (#a:eqtype) (sigma:a -> GTot bool) (atoms:list a) (e:formula a)
  : Lemma (requires forall x. mem x (support e) ==> mem x atoms)
          (ensures eval (freeze sigma atoms) e == geval sigma e)

val lemma_freeze_pair (#a:eqtype) (sigma:a -> GTot bool) (s t:formula a)
  : Lemma (eval (freeze sigma (append (support s) (support t))) s == geval sigma s /\
           eval (freeze sigma (append (support s) (support t))) t == geval sigma t)

let agree_outside (#a:eqtype) (atoms:list a) (rho:a -> bool) (sigma:a -> GTot bool)
    (s t:formula a) : prop =
  forall x.
    (mem x (support s) \/ mem x (support t)) /\ not (mem x atoms)
    ==> rho x == sigma x

val lemma_check_rows_sound (#a:eqtype) (atoms:list a) (rho sigma:a -> bool)
    (s t:formula a)
  : Lemma
      (requires check_rows atoms rho s t /\ agree_outside atoms rho sigma s t)
      (ensures eval sigma s == eval sigma t)


val lemma_check_rows_sound_ghost (#a:eqtype) (atoms:list a) (rho:a -> bool) (sigma:a -> GTot bool)
    (s t:formula a)
  : Lemma
      (requires check_rows atoms rho s t /\ agree_outside atoms rho sigma s t)
      (ensures geval sigma s == geval sigma t)


let ast_valuation (#value:Type) (i:Ast.interpretation value)
    (decode:value -> bool) (rho:Ast.env value) : expr -> GTot bool =
  fun a -> decode (Ast.eval i a rho)

let boolean_semantics (#value:Type) (i:Ast.interpretation value)
    (encode:bool -> value) (decode:value -> bool) (rho:Ast.env value) : prop =
  (forall b. decode (encode b) == b) /\
  (forall (e:expr).
    is_bool e ==>
    Ast.eval i e rho ==
      encode (geval (ast_valuation i decode rho) (cut 1 e)))

val lemma_sorted_bool_args (args:list expr) (domain:list Ast.sort)
  : Lemma
      (requires Ast.sorts_match args domain /\ bool_domain domain)
      (ensures bool_args args)


val lemma_classified_args (f:Ast.func_decl) (args:list expr)
  : Lemma
      (requires classify_app f args <> Opaque)
      (ensures bool_args args)

let rec lemma_cut_with_boundaries_sound (#value:Type)
    (boundaries:list expr) (depth:nat)
    (i:Ast.interpretation value) (encode:bool -> value)
    (decode:value -> bool) (rho:Ast.env value) (e:expr)
  : Lemma
      (requires boolean_semantics i encode decode rho /\ is_bool e)
      (ensures
        geval (ast_valuation i decode rho)
          (cut_with_boundaries boundaries depth e) ==
        decode (Ast.eval i e rho))
      (decreases e)
= if mem e boundaries then ()
  else
  let sigma = ast_valuation i decode rho in
  assert (Ast.eval i e rho == encode (geval sigma (cut 1 e)));
  match e with
  | Ast.Var _ _ -> ()
  | Ast.Quantifier _ _ _ _ -> ()
  | Ast.App f args ->
    match classify_app f args with
    | BTrue -> ()
    | BFalse -> ()
    | BNary op ->
      if depth = 0 then ()
      else (
        lemma_classified_args f args;
        lemma_cut_args_with_boundaries_sound boundaries (depth - 1)
          i encode decode rho op args
      )
    | BNot ->
      (match args with
       | [x] ->
         if depth = 0 then ()
         else (
           lemma_classified_args f args;
           lemma_cut_with_boundaries_sound boundaries (depth - 1)
             i encode decode rho x;
           lemma_cut_with_boundaries_sound [] 0 i encode decode rho x
         )
       | _ -> ())
    | BImplies ->
      (match args with
       | [x; y] ->
         if depth = 0 then ()
         else (
           lemma_classified_args f args;
           lemma_cut_with_boundaries_sound boundaries (depth - 1)
             i encode decode rho x;
           lemma_cut_with_boundaries_sound [] 0 i encode decode rho x;
           lemma_cut_with_boundaries_sound boundaries (depth - 1)
             i encode decode rho y;
           lemma_cut_with_boundaries_sound [] 0 i encode decode rho y
         )
       | _ -> ())
    | BEq ->
      (match args with
       | [x; y] ->
         if depth = 0 then ()
         else (
           lemma_classified_args f args;
           lemma_cut_with_boundaries_sound boundaries (depth - 1)
             i encode decode rho x;
           lemma_cut_with_boundaries_sound [] 0 i encode decode rho x;
           lemma_cut_with_boundaries_sound boundaries (depth - 1)
             i encode decode rho y;
           lemma_cut_with_boundaries_sound [] 0 i encode decode rho y
         )
       | _ -> ())
    | BIte ->
      (match args with
       | [c; t; fe] ->
         if depth > 0 then (
           lemma_classified_args f args;
           lemma_cut_with_boundaries_sound boundaries (depth - 1)
             i encode decode rho c;
           lemma_cut_with_boundaries_sound [] 0 i encode decode rho c;
           lemma_cut_with_boundaries_sound boundaries (depth - 1)
             i encode decode rho t;
           lemma_cut_with_boundaries_sound [] 0 i encode decode rho t;
           lemma_cut_with_boundaries_sound boundaries (depth - 1)
             i encode decode rho fe;
           lemma_cut_with_boundaries_sound [] 0 i encode decode rho fe;
           lemma_boolean_ite_geval sigma
             (cut_with_boundaries boundaries (depth - 1) c)
             (cut_with_boundaries boundaries (depth - 1) t)
             (cut_with_boundaries boundaries (depth - 1) fe);
           lemma_boolean_ite_geval sigma (cut 0 c) (cut 0 t) (cut 0 fe)
         )
       | _ -> ())
    | Opaque -> ()

and lemma_cut_args_with_boundaries_sound (#value:Type)
    (boundaries:list expr) (depth:nat)
    (i:Ast.interpretation value) (encode:bool -> value)
    (decode:value -> bool) (rho:Ast.env value) (op:nary_op) (args:list expr)
  : Lemma
      (requires boolean_semantics i encode decode rho /\ bool_args args)
      (ensures
        geval_args (ast_valuation i decode rho) op
          (cut_args_with_boundaries boundaries depth args) ==
        geval_args (ast_valuation i decode rho) op (cut_args 0 args))
      (decreases args)
= match args with
  | [] -> ()
  | x :: xs ->
    lemma_cut_with_boundaries_sound boundaries depth i encode decode rho x;
    lemma_cut_with_boundaries_sound [] 0 i encode decode rho x;
    lemma_cut_args_with_boundaries_sound boundaries depth i encode decode rho op xs

val lemma_cut_sound (#value:Type) (depth:nat)
    (i:Ast.interpretation value) (encode:bool -> value)
    (decode:value -> bool) (rho:Ast.env value) (e:expr)
  : Lemma
      (requires boolean_semantics i encode decode rho /\ is_bool e)
      (ensures
        geval (ast_valuation i decode rho) (cut depth e) ==
        decode (Ast.eval i e rho))

val lemma_bounded_bool_equiv_sound (#value:Type) (depth:nat) (width:nat)
    (s t:expr) (i:Ast.interpretation value)
    (encode:bool -> value) (decode:value -> bool) (rho:Ast.env value)
  : Lemma
      (requires boolean_semantics i encode decode rho /\
                bounded_bool_equiv depth width s t)
      (ensures Ast.eval i s rho == Ast.eval i t rho)

let rec fold_values (op:nary_op) (vs:list bool)
  : Tot bool (decreases vs)
= match vs with
  | [] -> neutral op
  | v :: tl -> combine op v (fold_values op tl)

(* A concrete family of native interpretations witnesses the semantic
   contract. All non-Boolean operators and quantifiers keep their fallback. *)
let boolean_interp_app (fallback:Ast.interpretation bool)
    (f:Ast.func_decl{Some? f.interp}) (vs:list bool) : GTot bool =
  match classify f (length vs) with
  | BTrue -> true
  | BFalse -> false
  | BNary op -> fold_values op vs
  | BNot ->
    (match vs with [x] -> not x | _ -> fallback.interp_app f vs)
  | BImplies ->
    (match vs with [x; y] -> not x || y | _ -> fallback.interp_app f vs)
  | BEq ->
    (match vs with [x; y] -> x = y | _ -> fallback.interp_app f vs)
  | BIte ->
    (match vs with [c; t; e] -> if c then t else e | _ -> fallback.interp_app f vs)
  | Opaque -> fallback.interp_app f vs

let boolean_interpretation (fallback:Ast.interpretation bool)
  : Ast.interpretation bool =
  { interp_app = boolean_interp_app fallback;
    uninterp_app = fallback.uninterp_app;
    interp_quant = fallback.interp_quant }

let id_bool (b:bool) : bool = b

val lemma_ast_args_length (#value:Type) (i:Ast.interpretation value)
    (rho:Ast.env value) (args:list expr)
  : Lemma (length (Ast.eval_args i args rho) == length args)


val lemma_native_cut_zero (fallback:Ast.interpretation bool)
    (rho:Ast.env bool) (e:expr)
  : Lemma
      (geval (ast_valuation (boolean_interpretation fallback) id_bool rho)
        (cut 0 e) == Ast.eval (boolean_interpretation fallback) e rho)

val lemma_native_cut_args (fallback:Ast.interpretation bool)
    (rho:Ast.env bool) (op:nary_op) (args:list expr)
  : Lemma
      (geval_args
        (ast_valuation (boolean_interpretation fallback) id_bool rho)
        op (cut_args 0 args) ==
       fold_values op (Ast.eval_args (boolean_interpretation fallback) args rho))


val lemma_native_boolean_step (fallback:Ast.interpretation bool)
    (rho:Ast.env bool) (e:expr)
  : Lemma
      (Ast.eval (boolean_interpretation fallback) e rho ==
       geval (ast_valuation (boolean_interpretation fallback) id_bool rho)
         (cut 1 e))

val lemma_boolean_interpretation_semantics (fallback:Ast.interpretation bool)
    (rho:Ast.env bool)
  : Lemma
      (boolean_semantics (boolean_interpretation fallback) id_bool id_bool rho)

val lemma_bounded_bool_equiv_boolean_sound (depth:nat) (width:nat)
    (s t:expr) (fallback:Ast.interpretation bool) (rho:Ast.env bool)
  : Lemma
      (requires bounded_bool_equiv depth width s t)
      (ensures
        Ast.eval (boolean_interpretation fallback) s rho ==
        Ast.eval (boolean_interpretation fallback) t rho)
