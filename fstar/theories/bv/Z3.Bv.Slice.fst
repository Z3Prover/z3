module Z3.Bv.Slice

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module K = Z3.Bv.Bitwise
module Q = Z3.Bool.TruthTable
module L = FStar.List.Tot
module M = FStar.Math.Lemmas
module R = Z3.Proof.Clause
module BS = Z3.Bool.Syntax

let lemma_guard_not (projection:guard_projection) (fuel:pos) (x:expr)
  : Lemma (requires get_sort x == bool_sort)
          (ensures normalize_guard projection fuel (App R.not_decl [x]) ==
            Q.Not (normalize_guard projection (fuel - 1) x)) = ()

let lemma_guard_boolean_equality (projection:guard_projection) (fuel:pos) (x y:expr)
  : Lemma (requires get_sort x == bool_sort /\ get_sort y == bool_sort)
          (ensures normalize_guard projection fuel (App (R.eq_decl bool_sort) [x; y]) ==
            Q.Eq (normalize_guard projection (fuel - 1) x)
                 (normalize_guard projection (fuel - 1) y)) = ()

private let lemma_guard_ite (projection:guard_projection) (fuel:pos) (c t u:expr)
  : Lemma (requires get_sort c == bool_sort /\ get_sort t == bool_sort /\ get_sort u == bool_sort)
          (ensures normalize_guard projection fuel (App BS.boolean_ite_decl [c; t; u]) ==
            Q.boolean_ite (normalize_guard projection (fuel - 1) c)
              (normalize_guard projection (fuel - 1) t) (normalize_guard projection (fuel - 1) u)) = ()

private let lemma_guard_atom (number:expr -> GTot int) (truth:expr -> GTot bool)
                            (projection:guard_projection) (fuel:nat) (e:expr)
  : Lemma (requires normalize_guard projection fuel e == Q.Atom (Condition e))
          (ensures Q.geval (value number truth) (normalize_guard projection fuel e) == truth e) = ()

let rec lemma_operands (args:list expr) (ws:list int) (acc ps:list (pos & expr))
  : Lemma (requires D.scoped_args [] args /\ valid_operands acc /\ operands args ws acc == Some ps)
          (ensures valid_operands ps)
          (decreases args) =
  match args, ws with
  | x :: rest, w :: tail -> lemma_operands rest tail ((w, x) :: acc) ps
  | _, _ -> ()

let rec lemma_select (k:nat) (ps:list (pos & expr)) (a:address)
  : Lemma (requires valid_operands ps /\ select k ps == Some a)
          (ensures D.scoped [] a.argument /\ get_sort a.argument == B.bv_sort a.width /\ a.index < a.width)
          (decreases ps) =
  match ps with [] -> () | (w, _) :: rest -> if k < w then () else lemma_select (k - w) rest a

let lemma_classify (e:expr) (w:pos) (v:view)
  : Lemma (requires D.scoped [] e /\ classify e == Some (w, v))
          (ensures get_sort e == B.bv_sort w /\ valid_view v) =
  match e with
  | App f args ->
    if f.interp = Some B.op_concat then (
      let ps = Some?.v (operands args f.int_params []) in
      lemma_operands args f.int_params [] ps)
  | _ -> ()

let lemma_bit_test (e:expr) (a:address)
  : Lemma (requires D.scoped [] e /\ bit_test e == Some a)
          (ensures D.scoped [] a.argument /\ get_sort a.argument == B.bv_sort a.width /\
                   a.index < a.width /\ get_sort e == bool_sort) =
  match e with App _ _ -> () | _ -> ()

let lemma_one_bit_equal (a b:int)
  : Lemma (requires 0 <= a /\ a < 2 /\ 0 <= b /\ b < 2)
          (ensures (K.bit a 0 = K.bit b 0) == (a = b)) =
  assert_norm (pow2 0 == 1);
  BV.lemma_div_one a;
  BV.lemma_div_one b;
  M.small_mod a 2;
  M.small_mod b 2

let lemma_guard_equality (number:expr -> GTot int) (truth:expr -> GTot bool) (x y:expr)
  : Lemma (requires BV.order_model number truth /\ D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == B.bv_sort 1 /\ get_sort y == B.bv_sort 1)
          (ensures truth (R.mk_eq_expr x y) == (K.bit (number x) 0 = K.bit (number y) 0)) =
  assert_norm (pow2 1 == 2);
  assert (0 <= number x /\ number x < 2 /\ 0 <= number y /\ number y < 2);
  assert (truth (R.mk_eq_expr x y) == (number x = number y));
  lemma_one_bit_equal (number x) (number y)

let rec lemma_packed_bit (truth:expr -> GTot bool) (args:list expr) (k:nat)
  : Lemma (requires D.scoped_args [] args /\ L.for_all (fun e -> get_sort e = bool_sort) args /\
                    k < L.length args)
          (ensures D.scoped [] (L.index args k) /\ get_sort (L.index args k) == bool_sort /\
                   K.bit (B.bits_number (BV.bit_values truth args)) k == truth (L.index args k))
          (decreases args) =
  match args with
  | [] -> ()
  | x :: rest ->
    let b = if truth x then 1 else 0 in
    let tail = B.bits_number (BV.bit_values truth rest) in
    if k = 0 then (
      assert_norm (pow2 0 == 1);
      BV.lemma_div_one (b + 2 * tail);
      M.lemma_mod_plus b tail 2;
      M.small_mod b 2)
    else (
      lemma_packed_bit truth rest (k - 1);
      M.lemma_div_plus b tail 2;
      M.small_div b 2;
      M.pow2_plus (k - 1) 1;
      assert_norm (pow2 1 == 2);
      M.division_multiplication_lemma (b + 2 * tail) 2 (pow2 (k - 1)))

let lemma_packed_word (number:expr -> GTot int) (truth:expr -> GTot bool)
                      (e:expr) (w:pos) (args:list expr) (k:nat)
  : Lemma (requires BV.word_model number truth /\ D.scoped [] e /\
                    B.word_parts e == Some (w, args) /\ k < w)
          (ensures k < L.length args /\ D.scoped [] (L.index args k) /\
                   get_sort (L.index args k) == bool_sort /\
                   K.bit (number e) k == truth (L.index args k)) =
  assert (B.parts e == Some (w, args));
  BV.lemma_parts number truth e w args;
  lemma_packed_bit truth args k

#push-options "--fuel 6"
let lemma_binary_guard (rho:cell -> GTot bool) (op:Q.nary_op) (p q:Q.formula cell)
  : Lemma (Q.geval rho (Q.Nary op [p; q]) == Q.combine op (Q.geval rho p) (Q.geval rho q)) = ()

let lemma_guard_junction (project_guards:guard_projection) (fuel:pos) (args:list expr) (conjunction:bool)
  : Lemma (requires L.for_all (fun x -> get_sort x = bool_sort) args /\
                    (conjunction \/ project_guards = NaryGuards))
          (ensures normalize_guard project_guards fuel (App (if conjunction then R.and_decl args else R.or_decl args) args) ==
                   Q.Nary (if conjunction then Q.And else Q.Or) (normalize_guards project_guards (fuel - 1) args)) =
  let e = App (if conjunction then R.and_decl args else R.or_decl args) args in
  assert (get_sort e == bool_sort);
  assert (e <> R.true_expr /\ e <> R.false_expr);
  assert (bit_test e == None) by
    (FStar.Tactics.V2.norm [delta_only [`%bit_test; `%R.and_decl; `%R.or_decl]]; FStar.Tactics.V2.smt ())
#pop-options

#push-options "--fuel 1 --ifuel 0 --z3rlimit 10 --using_facts_from 'Prims FStar.Math.Lemmas Z3.Bv.Bitwise.bit'"
private let lemma_zero_bit (k:nat) : Lemma (K.bit 0 k == false) =
  M.small_div 0 (pow2 k)
#pop-options

private let lemma_complement_form (projection:guard_projection) (fuel:nat) (w:pos) (k:nat)
                                  (f:func_decl) (x:expr) (c:Q.formula cell)
  : Lemma (requires B.numeral (App f [x]) == None /\
                    K.classify f [x] == Some (w, K.Complement) /\
                    normalize_bit projection fuel w k (App f [x]) == Some c)
          (ensures Some? (normalize_bit projection (fuel - 1) w k x) /\
                   c == Q.Not (Some?.v (normalize_bit projection (fuel - 1) w k x))) = ()

private let lemma_slice_choice_form (projection:guard_projection) (fuel:pos) (w:pos) (k:nat)
                                    (e guard t u:expr)
  : Lemma (requires classify e == None /\ B.word_parts e == None /\
                    B.ite_parts e == Some (guard, t, u))
          (ensures normalize_slice projection fuel w k e ==
            (match normalize_bit projection (fuel - 1) w k t,
                   normalize_bit projection (fuel - 1) w k u with
             | Some p, Some q ->
               Some (Q.boolean_ite
                 (if projection <> OpaqueGuards then normalize_guard projection (fuel - 1) guard
                  else Q.Atom (Condition guard)) p q)
             | _, _ -> Some (Q.Atom (Source e k)))) = ()

private let lemma_guard_binary_form (projection:guard_projection) (fuel:pos)
                                    (f:func_decl) (x y:expr)
  : Lemma (requires get_sort x == bool_sort /\ get_sort y == bool_sort /\
                    (f == R.or_decl [x; y] \/ f == BS.boolean_xor_decl))
          (ensures normalize_guard projection fuel (App f [x; y]) ==
            Q.Nary (if f = BS.boolean_xor_decl then Q.Xor else Q.Or)
              [normalize_guard projection (fuel - 1) x;
               normalize_guard projection (fuel - 1) y]) =
  assert (get_sort (App f [x; y]) == bool_sort);
  assert (App f [x; y] <> R.true_expr /\ App f [x; y] <> R.false_expr);
  assert (f <> R.and_decl [x; y] /\ f <> R.eq_decl bool_sort);
  assert (L.for_all (fun e -> get_sort e = bool_sort) []);
  assert (L.for_all (fun e -> get_sort e = bool_sort) [y]);
  assert (L.for_all (fun e -> get_sort e = bool_sort) [x; y]);
  assert (normalize_guards projection (fuel - 1) [] == []);
  assert (normalize_guards projection (fuel - 1) [y] ==
    [normalize_guard projection (fuel - 1) y]);
  assert (normalize_guards projection (fuel - 1) [x; y] ==
    [normalize_guard projection (fuel - 1) x; normalize_guard projection (fuel - 1) y]);
  assert (bit_test (App f [x; y]) == None) by
    (FStar.Tactics.V2.norm [delta_only [`%bit_test; `%R.or_decl; `%BS.boolean_xor_decl]];
     FStar.Tactics.V2.smt ())

private let lemma_guard_binary_value (truth:expr -> GTot bool) (f:func_decl) (x y:expr)
  : Lemma (requires BV.boolean_model truth /\ D.scoped [] x /\ D.scoped [] y /\
                    get_sort x == bool_sort /\ get_sort y == bool_sort /\
                    (f == R.or_decl [x; y] \/ f == BS.boolean_xor_decl))
          (ensures truth (App f [x; y]) ==
            Q.combine (if f = BS.boolean_xor_decl then Q.Xor else Q.Or) (truth x) (truth y)) =
  if f = BS.boolean_xor_decl then (
    let law : squash (forall (a b:expr).
      D.scoped [] a /\ D.scoped [] b /\ get_sort a == bool_sort /\ get_sort b == bool_sort ==>
      truth (R.mk_eq_expr a b) == (truth a = truth b) /\
      truth (App BS.boolean_xor_decl [a; b]) == (truth a <> truth b) /\
      truth (App BS.boolean_implies_decl [a; b]) == (not (truth a) || truth b)) = () in
    let at_x = FStar.Classical.Sugar.forall_elim x law in
    let _ = FStar.Classical.Sugar.forall_elim y at_x in ())
  else (
    assert (D.scoped_args [] [x; y]);
    assert (L.for_all (fun e -> get_sort e = bool_sort) [x; y]);
    BV.lemma_boolean_junction truth [x; y];
    assert_norm (BV.truth_any truth [x; y] == (truth x || truth y)))

private let lemma_fuel_decreases (fuel:pos) : Lemma (fuel - 1 << fuel) = ()

let rec lemma_normalize_bit (number:expr -> GTot int) (truth:expr -> GTot bool)
                           (project_guards:guard_projection) (fuel:nat) (w:pos) (k:nat) (e:expr) (c:Q.formula cell)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    D.scoped [] e /\ normalize_bit project_guards fuel w k e == Some c)
          (ensures get_sort e == B.bv_sort w /\ k < w /\ Q.geval (value number truth) c == K.bit (number e) k)
          (decreases %[fuel; 1]) =
  assert (fuel > 0);
  lemma_fuel_decreases fuel;
  match B.numeral e with
  | Some _ -> ()
  | None ->
    (match e with
     | App f args ->
       (match K.classify f args with
        | Some (q, K.Nary op) ->
          assert (q == w);
          let ps = Some?.v (normalize_args project_guards (fuel - 1) w k args) in
          lemma_normalize_args number truth project_guards (fuel - 1) w k op args ps;
          assert (K.bit (number e) k == K.calculate (K.Nary op) (K.bits number k args))
        | Some (q, K.Complement) ->
          assert (q == w);
          assert (K.bit (number e) k == K.calculate K.Complement (K.bits number k args));
          (match args with
           | [x] ->
             lemma_complement_form project_guards fuel w k f x c;
             let p = Some?.v (normalize_bit project_guards (fuel - 1) w k x) in
             lemma_normalize_bit number truth project_guards (fuel - 1) w k x p;
             assert (K.bits number k [x] == [K.bit (number x) k]);
             assert (K.calculate K.Complement (K.bits number k [x]) == not (K.bit (number x) k));
             assert (Q.geval (value number truth) c == not (Q.geval (value number truth) p))
           | _ -> ())
        | None -> lemma_normalize_slice number truth project_guards fuel w k e c)
     | _ -> lemma_normalize_slice number truth project_guards fuel w k e c)

and lemma_normalize_slice (number:expr -> GTot int) (truth:expr -> GTot bool)
                          (project_guards:guard_projection) (fuel:nat) (w:pos) (k:nat) (e:expr)
                          (c:Q.formula cell)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    D.scoped [] e /\ get_sort e == B.bv_sort w /\ k < w /\
                    normalize_slice project_guards fuel w k e == Some c)
          (ensures Q.geval (value number truth) c == K.bit (number e) k)
          (decreases %[fuel; 0]) =
    assert (fuel > 0);
    lemma_fuel_decreases fuel;
    match classify e with
     | None ->
       (match B.word_parts e with
        | Some (q, args) ->
          if project_guards <> OpaqueGuards && q = w && k < L.length args then (
            assert (BV.word_model number truth);
            lemma_packed_word number truth e q args k;
            lemma_normalize_guard number truth project_guards (fuel - 1) (L.index args k))
        | None -> (match B.ite_parts e with
        | Some (guard, t, u) ->
          BV.lemma_ite_parts e guard t u;
          lemma_slice_choice_form project_guards fuel w k e guard t u;
          (match normalize_bit project_guards (fuel - 1) w k t, normalize_bit project_guards (fuel - 1) w k u with
           | Some p, Some q ->
             lemma_normalize_bit number truth project_guards (fuel - 1) w k t p;
             lemma_normalize_bit number truth project_guards (fuel - 1) w k u q;
             assert (number e == (if truth guard then number t else number u));
             if project_guards <> OpaqueGuards then lemma_normalize_guard number truth project_guards (fuel - 1) guard;
             Q.lemma_boolean_ite_geval (value number truth)
               (if project_guards <> OpaqueGuards then normalize_guard project_guards (fuel - 1) guard else Q.Atom (Condition guard)) p q
           | _, _ -> ())
        | None -> ()))
     | Some (q, v) ->
       assert (q == w);
       lemma_classify e w v;
       assert (K.bit (number e) k == primitive number k v);
       (match v with
        | Extract s low x ->
          lemma_normalize_bit number truth project_guards (fuel - 1) s (low + k) x c
        | Repeat s x ->
          lemma_normalize_bit number truth project_guards (fuel - 1) s (k % s) x c
        | Rotate left s amount x ->
          lemma_normalize_bit number truth project_guards (fuel - 1) s (rotation_index left s amount k) x c
        | Shift op s amount x ->
          (match shift_index op s amount k with
           | Some j -> lemma_normalize_bit number truth project_guards (fuel - 1) s j x c
           | None -> ())
        | VariableShift op s amount x ->
          if B.numeral x = Some (s, 0) then (
            BV.lemma_numeral_parts number truth x s 0;
            match shift_index op s (FStar.UInt.to_uint_t s (number amount)) k with
            | Some j -> lemma_zero_bit j
            | None -> ())
        | Concat ps ->
          let a = Some?.v (select k ps) in
          lemma_select k ps a;
          lemma_normalize_bit number truth project_guards (fuel - 1) a.width a.index a.argument c
        | Extend signed s x ->
          if k < s then lemma_normalize_bit number truth project_guards (fuel - 1) s k x c
          else if signed then lemma_normalize_bit number truth project_guards (fuel - 1) s (s - 1) x c)

and lemma_normalize_args (number:expr -> GTot int) (truth:expr -> GTot bool)
                         (project_guards:guard_projection) (fuel:nat) (w:pos) (k:nat) (op:Q.nary_op)
                         (args:list expr) (ps:list (Q.formula cell))
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    D.scoped_args [] args /\ normalize_args project_guards fuel w k args == Some ps)
          (ensures Q.geval_args (value number truth) op ps == K.calculate_nary op (K.bits number k args))
          (decreases %[fuel; 2; args]) =
  match args with
  | [] -> ()
  | e :: rest ->
    let p = Some?.v (normalize_bit project_guards fuel w k e) in
    let tail = Some?.v (normalize_args project_guards fuel w k rest) in
    lemma_normalize_bit number truth project_guards fuel w k e p;
    lemma_normalize_args number truth project_guards fuel w k op rest tail

and lemma_normalize_guard (number:expr -> GTot int) (truth:expr -> GTot bool)
                          (project_guards:guard_projection) (fuel:nat) (e:expr)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    D.scoped [] e /\ get_sort e == bool_sort)
          (ensures Q.geval (value number truth) (normalize_guard project_guards fuel e) == truth e)
          (decreases %[fuel; 3]) =
  assert (BV.order_model number truth);
  assert (BV.boolean_model truth);
  if fuel = 0 then ()
  else if e = R.true_expr || e = R.false_expr then ()
  else (
  assert (fuel > 0);
  lemma_fuel_decreases fuel;
  match bit_test e with
  | Some a ->
    lemma_bit_test e a;
    (match normalize_bit project_guards (fuel - 1) a.width a.index a.argument with
     | Some p -> lemma_normalize_bit number truth project_guards (fuel - 1) a.width a.index a.argument p
     | None -> ())
  | None ->
    (match e with
     | App f args ->
       if (f = R.and_decl args || (project_guards = NaryGuards && f = R.or_decl args)) &&
          L.for_all (fun x -> get_sort x = bool_sort) args then (
         lemma_normalize_guards number truth project_guards (fuel - 1) args;
         assert (truth e == (if f = R.and_decl args then BV.truth_all truth args else BV.truth_any truth args));
         lemma_guard_junction project_guards fuel args (f = R.and_decl args))
       else (match args with
     | [x] ->
       if f = R.not_decl && get_sort x = bool_sort
       then (
         assert (truth e == not (truth x));
         lemma_guard_not project_guards fuel x;
         lemma_normalize_guard number truth project_guards (fuel - 1) x;
         assert_norm (Q.geval (value number truth) (Q.Not (normalize_guard project_guards (fuel - 1) x)) ==
                      not (Q.geval (value number truth) (normalize_guard project_guards (fuel - 1) x)));
         assert (Q.geval (value number truth) (normalize_guard project_guards fuel e) == truth e)
           by (FStar.Tactics.V2.smt_sync' 0 0))
       else lemma_guard_atom number truth project_guards fuel e
     | [x; y] ->
       if f = R.eq_decl bool_sort && get_sort x = bool_sort && get_sort y = bool_sort then (
         assert (truth e == (truth x = truth y));
         lemma_guard_boolean_equality project_guards fuel x y;
         lemma_normalize_guard number truth project_guards (fuel - 1) x;
         lemma_normalize_guard number truth project_guards (fuel - 1) y;
         assert_norm (Q.geval (value number truth)
           (Q.Eq (normalize_guard project_guards (fuel - 1) x)
                 (normalize_guard project_guards (fuel - 1) y)) ==
           (Q.geval (value number truth) (normalize_guard project_guards (fuel - 1) x) =
            Q.geval (value number truth) (normalize_guard project_guards (fuel - 1) y)));
         assert (Q.geval (value number truth) (normalize_guard project_guards fuel e) == truth e)
           by (FStar.Tactics.V2.smt_sync' 0 0))
       else if (f = R.or_decl [x; y] || f = BS.boolean_xor_decl) &&
               get_sort x = bool_sort && get_sort y = bool_sort then (
         lemma_guard_binary_form project_guards fuel f x y;
         lemma_guard_binary_value truth f x y;
         lemma_normalize_guard number truth project_guards (fuel - 1) x;
         lemma_normalize_guard number truth project_guards (fuel - 1) y;
         lemma_binary_guard (value number truth) (if f = BS.boolean_xor_decl then Q.Xor else Q.Or)
           (normalize_guard project_guards (fuel - 1) x) (normalize_guard project_guards (fuel - 1) y))
       else if f = R.eq_decl (B.bv_sort 1) && get_sort x = B.bv_sort 1 && get_sort y = B.bv_sort 1
       then (match normalize_bit project_guards (fuel - 1) 1 0 x, normalize_bit project_guards (fuel - 1) 1 0 y with
             | Some p, Some q ->
               lemma_guard_equality number truth x y;
               lemma_normalize_bit number truth project_guards (fuel - 1) 1 0 x p;
               lemma_normalize_bit number truth project_guards (fuel - 1) 1 0 y q;
               assert (truth e == (K.bit (number x) 0 = K.bit (number y) 0));
               assert_norm (normalize_guard project_guards fuel e == Q.Eq p q);
               assert_norm (Q.geval (value number truth) (Q.Eq p q) ==
                            (Q.geval (value number truth) p = Q.geval (value number truth) q));
               assert (Q.geval (value number truth) (normalize_guard project_guards fuel e) == truth e)
                 by (FStar.Tactics.V2.smt_sync' 0 0)
             | _, _ -> lemma_guard_atom number truth project_guards fuel e)
       else lemma_guard_atom number truth project_guards fuel e
     | [c; t; u] ->
       if f = BS.boolean_ite_decl && get_sort c = bool_sort &&
          get_sort t = bool_sort && get_sort u = bool_sort then (
         assert (truth e == (if truth c then truth t else truth u));
         lemma_guard_ite project_guards fuel c t u;
         lemma_normalize_guard number truth project_guards (fuel - 1) c;
         lemma_normalize_guard number truth project_guards (fuel - 1) t;
         lemma_normalize_guard number truth project_guards (fuel - 1) u;
         Q.lemma_boolean_ite_geval (value number truth) (normalize_guard project_guards (fuel - 1) c)
           (normalize_guard project_guards (fuel - 1) t) (normalize_guard project_guards (fuel - 1) u);
         assert (Q.geval (value number truth) (normalize_guard project_guards fuel e) == truth e)
           by (FStar.Tactics.V2.smt_sync' 0 0))
       else lemma_guard_atom number truth project_guards fuel e
     | _ -> lemma_guard_atom number truth project_guards fuel e)
     | _ -> lemma_guard_atom number truth project_guards fuel e))

and lemma_normalize_guards (number:expr -> GTot int) (truth:expr -> GTot bool)
                           (project_guards:guard_projection) (fuel:nat) (args:list expr)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    D.scoped_args [] args /\ L.for_all (fun e -> get_sort e = bool_sort) args)
          (ensures Q.geval_args (value number truth) Q.And
                     (normalize_guards project_guards fuel args) == BV.truth_all truth args /\
                   Q.geval_args (value number truth) Q.Or
                     (normalize_guards project_guards fuel args) == BV.truth_any truth args)
          (decreases %[fuel; 4; args]) =
  match args with
  | [] -> ()
  | x :: rest ->
    lemma_normalize_guard number truth project_guards fuel x;
    lemma_normalize_guards number truth project_guards fuel rest

let lemma_equivalent (rho:cell -> GTot bool) (w:pos) (p q:Q.formula cell)
  : Lemma (requires equivalent w p q) (ensures Q.geval rho p == Q.geval rho q) =
  if p <> q then (
    let atoms = Q.unique (L.append (Q.support p) (Q.support q)) in
    Q.lemma_mem_append (Q.support p) (Q.support q);
    Q.lemma_unique_mem (L.append (Q.support p) (Q.support q));
    Q.lemma_check_rows_sound_ghost atoms (fun _ -> false) rho p q)

let lemma_check_boolean (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    check_boolean a b)
          (ensures D.scoped [] a /\ D.scoped [] b /\ get_sort a == bool_sort /\
                   get_sort b == bool_sort /\ truth a == truth b) =
  let project_guards =
    if equivalent 1 (normalize_guard BooleanGuards 64 a) (normalize_guard BooleanGuards 64 b)
    then BooleanGuards else NaryGuards in
  lemma_normalize_guard number truth project_guards 64 a;
  lemma_normalize_guard number truth project_guards 64 b;
  lemma_equivalent (value number truth) 1 (normalize_guard project_guards 64 a) (normalize_guard project_guards 64 b)

let lemma_check_bit_mode (number:expr -> GTot int) (truth:expr -> GTot bool)
                         (project_guards:guard_projection) (w:pos) (k:nat) (a b:expr)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    D.scoped [] a /\ D.scoped [] b /\ check_bit_mode project_guards w k a b)
          (ensures K.bit (number a) k == K.bit (number b) k) =
  let p = Some?.v (normalize_bit project_guards 64 w k a) in
  let q = Some?.v (normalize_bit project_guards 64 w k b) in
  lemma_normalize_bit number truth project_guards 64 w k a p;
  lemma_normalize_bit number truth project_guards 64 w k b q;
  lemma_equivalent (value number truth) w p q

let lemma_check_bit (number:expr -> GTot int) (truth:expr -> GTot bool) (w:pos) (k:nat) (a b:expr)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    D.scoped [] a /\ D.scoped [] b /\ check_bit w k a b)
          (ensures K.bit (number a) k == K.bit (number b) k) =
  if check_bit_mode OpaqueGuards w k a b then lemma_check_bit_mode number truth OpaqueGuards w k a b
  else if check_bit_mode BooleanGuards w k a b then lemma_check_bit_mode number truth BooleanGuards w k a b
  else lemma_check_bit_mode number truth NaryGuards w k a b

#push-options "--fuel 0 --ifuel 0 --using_facts_from 'Prims'"
private let lemma_slice_step (w:pos) (start count:nat)
  : Lemma (requires count > 0 /\ start + count == w)
          (ensures count - 1 >= 0 /\ count - 1 < count /\ start + 1 + (count - 1) == w) = ()
#pop-options

let rec lemma_check_bits (number:expr -> GTot int) (truth:expr -> GTot bool)
                        (w:pos) (start count:nat) (a b:expr)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\
                    D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w /\
                    start + count == w /\ check_bits w start count a b)
          (ensures number a / pow2 start == number b / pow2 start)
          (decreases count) =
  assert (BV.add_model number);
  if count = 0 then (
    M.small_div (number a) (pow2 w);
    M.small_div (number b) (pow2 w))
  else (
    lemma_slice_step w start count;
    lemma_check_bit number truth w start a b;
    lemma_check_bits number truth w (start + 1) (count - 1) a b;
    M.small_div 0 (pow2 (start + 1));
    M.lemma_div_le 0 (number a) (pow2 (start + 1));
    M.lemma_div_le 0 (number b) (pow2 (start + 1));
    BV.lemma_projection_step (number a) start (K.bit (number a) start) (number a / pow2 (start + 1));
    BV.lemma_projection_step (number b) start (K.bit (number b) start) (number b / pow2 (start + 1));
    assert (number a / pow2 start == number b / pow2 start) by (FStar.Tactics.V2.smt_sync' 0 0))

let lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model number /\ BV.choice_model number truth /\ guard_model number truth /\ check a b)
          (ensures get_sort a == get_sort b /\ number a == number b) =
  match get_sort a with
  | SortApp (BvSymbol w) [] ->
    lemma_check_bits number truth w 0 w a b;
    assert_norm (pow2 0 == 1);
    BV.lemma_div_one (number a);
    BV.lemma_div_one (number b)
  | _ -> ()
