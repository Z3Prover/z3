module Z3.Bool.TruthTable

open FStar.List.Tot
module Ast = Z3.Ast.Syntax
module Basic = Z3.Bool.Semantics

#push-options "--fuel 6"
let lemma_boolean_ite_eval (#a:Type) (rho:a -> bool) (c t e:formula a)
  : Lemma (eval rho (boolean_ite c t e) ==
           (if eval rho c then eval rho t else eval rho e))
  = ()
#pop-options

(* The ghost twin of `eval`, for valuations that are themselves ghost,
   such as the truth of an atom under `Z3.Ast.Syntax.eval`. `eval` stays the
   executable evaluator that `check_rows` runs; `lemma_geval_eval` proves
   the two agree on every executable valuation. *)
let lemma_boolean_ite_geval (#a:Type) (rho:a -> GTot bool) (c t e:formula a)
  : Lemma (geval rho (boolean_ite c t e) ==
           (if geval rho c then geval rho t else geval rho e))
  = match c, t, e with
    | Bool _, _, _ -> ()
    | _, Bool true, _ -> assert (geval rho (Nary Or [c; e]) == (geval rho c || geval_args rho Or [e]))
    | _, Bool false, _ -> assert (geval rho (Nary And [Not c; e]) == (not (geval rho c) && geval_args rho And [e]))
    | _, _, Bool true -> assert (geval rho (Nary Or [Not c; t]) == (not (geval rho c) || geval_args rho Or [t]))
    | _, _, Bool false -> assert (geval rho (Nary And [c; t]) == (geval rho c && geval_args rho And [t]))
    | _, _, _ ->
      assert (geval rho (Nary And [c; t]) == (geval rho c && geval_args rho And [t]));
      assert (geval rho (Nary And [Not c; e]) == (not (geval rho c) && geval_args rho And [e]));
      assert (geval rho (Nary Or [Nary And [c; t]; Nary And [Not c; e]]) ==
              (geval rho (Nary And [c; t]) || geval_args rho Or [Nary And [Not c; e]]))

let rec lemma_atoms_into_mem_aux (#a:eqtype) (e:formula a) (acc:list a)
  : Lemma (ensures forall x. mem x (atoms_into e acc) <==> mem x (support e) \/ mem x acc)
          (decreases e)
= match e with
  | Atom _ -> ()
  | Bool _ -> ()
  | Nary _ args -> lemma_atoms_args_into_mem args acc
  | Not x -> lemma_atoms_into_mem_aux x acc
  | Implies x y ->
    lemma_atoms_into_mem_aux x acc;
    lemma_atoms_into_mem_aux y (atoms_into x acc);
    FStar.List.Tot.Properties.append_mem_forall (support x) (support y)
  | Eq x y ->
    lemma_atoms_into_mem_aux x acc;
    lemma_atoms_into_mem_aux y (atoms_into x acc);
    FStar.List.Tot.Properties.append_mem_forall (support x) (support y)

and lemma_atoms_args_into_mem (#a:eqtype) (args:list (formula a)) (acc:list a)
  : Lemma (ensures forall x. mem x (atoms_args_into args acc) <==> mem x (support_args args) \/ mem x acc)
          (decreases args)
= match args with
  | [] -> ()
  | x :: xs ->
    lemma_atoms_into_mem_aux x acc;
    lemma_atoms_args_into_mem xs (atoms_into x acc);
    FStar.List.Tot.Properties.append_mem_forall (support x) (support_args xs)

let lemma_atoms_into_mem e acc = lemma_atoms_into_mem_aux e acc

let lemma_atoms_mem e = lemma_atoms_into_mem_aux e []

let lemma_atoms_pair_mem s t =
  lemma_atoms_into_mem_aux s [];
  lemma_atoms_into_mem_aux t (atoms_into s [])

let lemma_bounded_width (depth:nat) (width:nat) (s t:expr)
  : Lemma
      (requires bounded_bool_equiv depth width s t /\ s <> t)
      (ensures
        (let boundaries = common_boundaries depth s t in
        length (atoms_pair (cut_with_boundaries boundaries depth s)
                           (cut_with_boundaries boundaries depth t)) <= width))
= ()

let rec lemma_mem_append (#a:eqtype) (xs ys:list a)
  : Lemma
      (forall x. mem x (append xs ys) <==> mem x xs \/ mem x ys)
      (decreases xs)
= match xs with
  | [] -> ()
  | _ :: tl -> lemma_mem_append tl ys

let rec lemma_unique_mem (#a:eqtype) (xs:list a)
  : Lemma (forall x. mem x (unique xs) <==> mem x xs)
      (decreases xs)
= match xs with
  | [] -> ()
  | _ :: tl -> lemma_unique_mem tl

let rec lemma_intersect_mem (#a:eqtype) (xs ys:list a)
  : Lemma
      (forall x. mem x (intersect xs ys) <==> mem x xs /\ mem x ys)
      (decreases xs)
= match xs with
  | [] -> ()
  | _ :: tl -> lemma_intersect_mem tl ys

let lemma_common_boundaries (depth:nat) (s t:expr)
  : Lemma
      (forall x. mem x (common_boundaries depth s t) <==>
        mem x (candidate_nodes depth s) /\ mem x (candidate_nodes depth t))
= lemma_intersect_mem (candidate_nodes depth s) (candidate_nodes depth t);
  lemma_unique_mem (intersect (candidate_nodes depth s) (candidate_nodes depth t))

let lemma_cut_at_boundary (boundaries:list expr) (depth:nat) (e:expr)
  : Lemma
      (requires mem e boundaries)
      (ensures cut_with_boundaries boundaries depth e == Atom e)
= ()

let rec lemma_eval_agree (#a:eqtype) (rho sigma:a -> bool) (e:formula a)
  : Lemma
      (requires forall x. mem x (support e) ==> rho x == sigma x)
      (ensures eval rho e == eval sigma e)
      (decreases e)
= match e with
  | Atom _ -> ()
  | Bool _ -> ()
  | Nary op args -> lemma_eval_args_agree rho sigma op args
  | Not x -> lemma_eval_agree rho sigma x
  | Implies x y ->
    lemma_mem_append (support x) (support y);
    lemma_eval_agree rho sigma x;
    lemma_eval_agree rho sigma y
  | Eq x y ->
    lemma_mem_append (support x) (support y);
    lemma_eval_agree rho sigma x;
    lemma_eval_agree rho sigma y

and lemma_eval_args_agree (#a:eqtype) (rho sigma:a -> bool)
    (op:nary_op) (args:list (formula a))
  : Lemma
      (requires forall x. mem x (support_args args) ==> rho x == sigma x)
      (ensures eval_args rho op args == eval_args sigma op args)
      (decreases args)
= match args with
  | [] -> ()
  | x :: xs ->
    lemma_mem_append (support x) (support_args xs);
    lemma_eval_agree rho sigma x;
    lemma_eval_args_agree rho sigma op xs

(* An executable valuation and a ghost one that agree on the support. *)
let rec lemma_geval_agree (#a:eqtype) (rho:a -> bool) (sigma:a -> GTot bool) (e:formula a)
  : Lemma
      (requires forall x. mem x (support e) ==> rho x == sigma x)
      (ensures eval rho e == geval sigma e)
      (decreases e)
= match e with
  | Atom _ -> ()
  | Bool _ -> ()
  | Nary op args -> lemma_geval_args_agree rho sigma op args
  | Not x -> lemma_geval_agree rho sigma x
  | Implies x y ->
    lemma_mem_append (support x) (support y);
    lemma_geval_agree rho sigma x;
    lemma_geval_agree rho sigma y
  | Eq x y ->
    lemma_mem_append (support x) (support y);
    lemma_geval_agree rho sigma x;
    lemma_geval_agree rho sigma y

and lemma_geval_args_agree (#a:eqtype) (rho:a -> bool) (sigma:a -> GTot bool)
    (op:nary_op) (args:list (formula a))
  : Lemma
      (requires forall x. mem x (support_args args) ==> rho x == sigma x)
      (ensures eval_args rho op args == geval_args sigma op args)
      (decreases args)
= match args with
  | [] -> ()
  | x :: xs ->
    lemma_mem_append (support x) (support_args xs);
    lemma_geval_agree rho sigma x;
    lemma_geval_args_agree rho sigma op xs

(* An executable valuation that agrees with a ghost one on finitely many
   atoms: the ghost truth values are tabulated once, and the result looks
   them up. It is computed in a ghost context (proofs only), so that the
   lemmas about the executable `eval` apply to a ghost valuation. *)
let rec lemma_tabulate (#a:eqtype) (sigma:a -> GTot bool) (atoms:list a) (x:a)
  : Lemma (requires mem x atoms) (ensures lookup (tabulate sigma atoms) x == sigma x)
          (decreases atoms)
= match atoms with
  | y :: rest -> if y = x then () else lemma_tabulate sigma rest x

let lemma_freeze (#a:eqtype) (sigma:a -> GTot bool) (atoms:list a) (e:formula a)
  : Lemma (requires forall x. mem x (support e) ==> mem x atoms)
          (ensures eval (freeze sigma atoms) e == geval sigma e)
= let rho = freeze sigma atoms in
  let aux (x:a) : Lemma (mem x (support e) ==> rho x == sigma x) =
    if mem x (support e) then lemma_tabulate sigma atoms x in
  FStar.Classical.forall_intro aux;
  lemma_geval_agree rho sigma e

(* The usual instance: one executable valuation for two formulas. *)
let lemma_freeze_pair (#a:eqtype) (sigma:a -> GTot bool) (s t:formula a)
  : Lemma (eval (freeze sigma (append (support s) (support t))) s == geval sigma s /\
           eval (freeze sigma (append (support s) (support t))) t == geval sigma t)
= lemma_mem_append (support s) (support t);
  lemma_freeze sigma (append (support s) (support t)) s;
  lemma_freeze sigma (append (support s) (support t)) t

let rec lemma_check_rows_sound (#a:eqtype) (atoms:list a) (rho sigma:a -> bool)
    (s t:formula a)
  : Lemma
      (requires check_rows atoms rho s t /\ agree_outside atoms rho sigma s t)
      (ensures eval sigma s == eval sigma t)
      (decreases atoms)
= match atoms with
  | [] ->
    lemma_eval_agree rho sigma s;
    lemma_eval_agree rho sigma t
  | a :: tl ->
    let next = update rho a (sigma a) in
    assert (agree_outside tl next sigma s t);
    if sigma a then lemma_check_rows_sound tl next sigma s t
    else lemma_check_rows_sound tl next sigma s t

(* The executable row check, for a ghost valuation. *)
let rec lemma_check_rows_sound_ghost (#a:eqtype) (atoms:list a) (rho:a -> bool) (sigma:a -> GTot bool)
    (s t:formula a)
  : Lemma
      (requires check_rows atoms rho s t /\ agree_outside atoms rho sigma s t)
      (ensures geval sigma s == geval sigma t)
      (decreases atoms)
= match atoms with
  | [] ->
    lemma_geval_agree rho sigma s;
    lemma_geval_agree rho sigma t
  | a :: tl ->
    let next = update rho a (sigma a) in
    assert (agree_outside tl next sigma s t);
    if sigma a then lemma_check_rows_sound_ghost tl next sigma s t
    else lemma_check_rows_sound_ghost tl next sigma s t

(* Z3.Ast.Syntax intentionally leaves all operators' meanings abstract.
   This contract supplies Boolean representation and the usual one-layer
   connective laws, not equivalence of the inputs or correctness of the checker. *)
let rec lemma_sorted_bool_args (args:list expr) (domain:list Ast.sort)
  : Lemma
      (requires Ast.sorts_match args domain /\ bool_domain domain)
      (ensures bool_args args)
      (decreases args)
= match args, domain with
  | [], _ -> ()
  | _ :: tl, _ :: rest -> lemma_sorted_bool_args tl rest

let lemma_classified_args (f:Ast.func_decl) (args:list expr)
  : Lemma
      (requires classify_app f args <> Opaque)
      (ensures bool_args args)
= lemma_sorted_bool_args args f.domain

let lemma_cut_sound (#value:Type) (depth:nat)
    (i:Ast.interpretation value) (encode:bool -> value)
    (decode:value -> bool) (rho:Ast.env value) (e:expr)
  : Lemma
      (requires boolean_semantics i encode decode rho /\ is_bool e)
      (ensures
        geval (ast_valuation i decode rho) (cut depth e) ==
        decode (Ast.eval i e rho))
= lemma_cut_with_boundaries_sound [] depth i encode decode rho e

(* The interpretation and variable environment are arbitrary, subject only
   to Boolean semantics. False still means "not established". *)
let lemma_bounded_bool_equiv_sound (#value:Type) (depth:nat) (width:nat)
    (s t:expr) (i:Ast.interpretation value)
    (encode:bool -> value) (decode:value -> bool) (rho:Ast.env value)
  : Lemma
      (requires boolean_semantics i encode decode rho /\
                bounded_bool_equiv depth width s t)
      (ensures Ast.eval i s rho == Ast.eval i t rho)
= if s = t then ()
  else (
    let boundaries = common_boundaries depth s t in
    let cs = cut_with_boundaries boundaries depth s in
    let ct = cut_with_boundaries boundaries depth t in
    let atoms = atoms_pair cs ct in
    let sigma = ast_valuation i decode rho in
    lemma_atoms_pair_mem cs ct;
    assert (agree_outside atoms (fun _ -> false) sigma cs ct);
    lemma_check_rows_sound_ghost atoms (fun _ -> false) sigma cs ct;
    lemma_cut_with_boundaries_sound boundaries depth i encode decode rho s;
    lemma_cut_with_boundaries_sound boundaries depth i encode decode rho t;
    assert (Ast.eval i s rho == encode (geval sigma (cut 1 s)));
    assert (Ast.eval i t rho == encode (geval sigma (cut 1 t)));
    lemma_cut_sound 1 i encode decode rho s;
    lemma_cut_sound 1 i encode decode rho t
  )

let rec lemma_ast_args_length (#value:Type) (i:Ast.interpretation value)
    (rho:Ast.env value) (args:list expr)
  : Lemma (length (Ast.eval_args i args rho) == length args)
      (decreases args)
= match args with
  | [] -> ()
  | _ :: tl -> lemma_ast_args_length i rho tl

let lemma_native_cut_zero (fallback:Ast.interpretation bool)
    (rho:Ast.env bool) (e:expr)
  : Lemma
      (geval (ast_valuation (boolean_interpretation fallback) id_bool rho)
        (cut 0 e) == Ast.eval (boolean_interpretation fallback) e rho)
= match e with
  | Ast.Var _ _ -> ()
  | Ast.Quantifier _ _ _ _ -> ()
  | Ast.App f args ->
    lemma_ast_args_length (boolean_interpretation fallback) rho args;
    match classify_app f args with
    | BTrue -> ()
    | BFalse -> ()
    | _ -> ()

let rec lemma_native_cut_args (fallback:Ast.interpretation bool)
    (rho:Ast.env bool) (op:nary_op) (args:list expr)
  : Lemma
      (geval_args
        (ast_valuation (boolean_interpretation fallback) id_bool rho)
        op (cut_args 0 args) ==
       fold_values op (Ast.eval_args (boolean_interpretation fallback) args rho))
      (decreases args)
= match args with
  | [] -> ()
  | x :: xs ->
    lemma_native_cut_zero fallback rho x;
    lemma_native_cut_args fallback rho op xs

let lemma_native_boolean_step (fallback:Ast.interpretation bool)
    (rho:Ast.env bool) (e:expr)
  : Lemma
      (Ast.eval (boolean_interpretation fallback) e rho ==
       geval (ast_valuation (boolean_interpretation fallback) id_bool rho)
         (cut 1 e))
= match e with
  | Ast.Var _ _ -> ()
  | Ast.Quantifier _ _ _ _ -> ()
  | Ast.App f args ->
    lemma_ast_args_length (boolean_interpretation fallback) rho args;
    match classify_app f args with
    | BTrue -> ()
    | BFalse -> ()
    | BNary op -> lemma_native_cut_args fallback rho op args
    | BNot ->
      (match args with [x] -> lemma_native_cut_zero fallback rho x | _ -> ())
    | BImplies ->
      (match args with
       | [x; y] ->
         lemma_native_cut_zero fallback rho x;
         lemma_native_cut_zero fallback rho y
       | _ -> ())
    | BEq ->
      (match args with
       | [x; y] ->
         lemma_native_cut_zero fallback rho x;
         lemma_native_cut_zero fallback rho y
       | _ -> ())
    | BIte ->
      (match args with
       | [c; t; e] ->
         lemma_native_cut_zero fallback rho c;
         lemma_native_cut_zero fallback rho t;
         lemma_native_cut_zero fallback rho e;
         lemma_boolean_ite_geval
           (ast_valuation (boolean_interpretation fallback) id_bool rho)
           (cut 0 c) (cut 0 t) (cut 0 e)
       | _ -> ())
    | Opaque -> ()

let lemma_boolean_interpretation_semantics (fallback:Ast.interpretation bool)
    (rho:Ast.env bool)
  : Lemma
      (boolean_semantics (boolean_interpretation fallback) id_bool id_bool rho)
= FStar.Classical.forall_intro (lemma_native_boolean_step fallback rho)

let lemma_bounded_bool_equiv_boolean_sound (depth:nat) (width:nat)
    (s t:expr) (fallback:Ast.interpretation bool) (rho:Ast.env bool)
  : Lemma
      (requires bounded_bool_equiv depth width s t)
      (ensures
        Ast.eval (boolean_interpretation fallback) s rho ==
        Ast.eval (boolean_interpretation fallback) t rho)
= lemma_boolean_interpretation_semantics fallback rho;
  lemma_bounded_bool_equiv_sound depth width s t
    (boolean_interpretation fallback) id_bool id_bool rho
