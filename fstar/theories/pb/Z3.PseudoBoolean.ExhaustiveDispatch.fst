module Z3.PseudoBoolean.ExhaustiveDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

open Z3.Ast.Syntax
module L = FStar.List.Tot

#push-options "--z3rlimit 10"
let rec lemma_environment (atoms:list expr) (e:expr) (left right:assignment)
  : Lemma (requires covered atoms e /\
                    (forall (a:expr). L.mem a atoms ==> left a == right a))
          (ensures evaluate left e == evaluate right e)
          (decreases e) =
  match e with
  | App f args ->
    let op = opcode f args in
    if op = 1 then
      (match args with [a] -> lemma_environment atoms a left right | _ -> ())
    else if op = 7 then
      (match args with
       | [a; b] ->
         assert (covered_args atoms [a; b]);
         assert (covered_args atoms [b]);
         lemma_environment atoms a left right;
         lemma_environment atoms b left right
       | _ -> ())
    else if op = 13 || op = 14 then lemma_environment_args atoms args left right op
    else if op = 550 || op = 551 || op = 552 then
      (match pb_parameters f args with
       | _ :: coefficients -> lemma_environment_weighted atoms args coefficients left right
       | _ -> ())
    else if op = 560 || op = 561 || op = 562 then
      (match f.int_params with
       | _ :: _ :: coefficients ->
         lemma_environment_rational atoms args coefficients left right
       | _ -> ())
    else ()
  | _ -> ()
and lemma_environment_args (atoms:list expr) (args:list expr)
                           (left right:assignment) (op:nat)
  : Lemma (requires covered_args atoms args /\
                    (forall (a:expr). L.mem a atoms ==> left a == right a))
          (ensures evaluate_args left op args == evaluate_args right op args)
          (decreases args) =
  match args with
  | [] -> ()
  | a :: rest ->
    lemma_environment atoms a left right;
    lemma_environment_args atoms rest left right op
and lemma_environment_weighted (atoms:list expr) (args:list expr) (coefficients:list int)
                               (left right:assignment)
  : Lemma (requires covered_args atoms args /\
                    (forall (a:expr). L.mem a atoms ==> left a == right a))
          (ensures weighted left coefficients args == weighted right coefficients args)
          (decreases args) =
  match args, coefficients with
  | a :: rest, _ :: coefficients' ->
    lemma_environment atoms a left right;
    lemma_environment_weighted atoms rest coefficients' left right
  | _ -> ()
and lemma_environment_rational (atoms:list expr) (args:list expr) (coefficients:list int)
                               (left right:assignment)
  : Lemma (requires covered_args atoms args /\
                    (forall (a:expr). L.mem a atoms ==> left a == right a))
          (ensures rational_weighted left coefficients args ==
                   rational_weighted right coefficients args)
          (decreases args) =
  match args, coefficients with
  | a :: rest, _ :: _ :: coefficients' ->
    lemma_environment atoms a left right;
    lemma_environment_rational atoms rest coefficients' left right
  | _ -> ()
#pop-options

let lemma_lookup (atoms:list expr) (env:assignment) (a:expr)
  : Lemma (requires L.length atoms <= 3 /\ L.mem a atoms)
          (ensures lookup atoms (env (sample atoms 0)) (env (sample atoms 1))
                                (env (sample atoms 2)) a == env a) =
  match atoms with
  | [] -> ()
  | first :: rest ->
    assert (L.length rest <= 2);
    assert (sample atoms 0 == first);
    (match rest with
     | [] -> ()
     | second :: rest' ->
       assert (L.length rest' <= 1);
       assert (L.nth rest 0 == Some second);
       assert (sample atoms 1 == second);
       (match rest' with
        | [] ->
          assert (L.mem a rest ==> a == second);
          assert (a == first \/ a == second)
        | third :: tail ->
          assert (L.length tail == 0);
          assert (tail == []);
          assert (L.nth rest' 0 == Some third);
          assert (L.nth rest 1 == Some third);
          assert (L.nth atoms 2 == Some third);
          assert (sample atoms 2 == third);
          assert (L.mem a rest' ==> a == third);
          assert (L.mem a rest ==> a == second \/ a == third);
          assert (a == first \/ a == second \/ a == third)))

#push-options "--fuel 0 --ifuel 0"
let lemma_cube (atoms:list expr) (a b:expr) (x y z:bool)
  : Lemma (requires cube atoms a b) (ensures agrees atoms a b x y z) =
  if x then
    (if y then (if z then () else ()) else (if z then () else ()))
  else
    (if y then (if z then () else ()) else (if z then () else ()))
#pop-options

let lemma_check a b env =
  let atoms = collect b (collect a []) in
  let x, y, z = env (sample atoms 0), env (sample atoms 1), env (sample atoms 2) in
  let local = lookup atoms x y z in
  lemma_cube atoms a b x y z;
  let point (e:expr) : Lemma (L.mem e atoms ==> local e == env e) =
    if L.mem e atoms then lemma_lookup atoms env e else () in
  FStar.Classical.forall_intro point;
  lemma_environment atoms a local env;
  lemma_environment atoms b local env

#push-options "--z3rlimit 10"
let rec lemma_rational_denominator env coefficients args =
  match args, coefficients with
  | _ :: rest, _ :: d :: coefficients' ->
    lemma_rational_denominator env coefficients' rest;
    let _, denominator = rational_weighted env coefficients' rest in
    assert (d > 0 /\ denominator > 0);
    assert (d * denominator > 0)
  | _, _ -> ()
#pop-options
