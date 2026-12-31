module Z3.FiniteField.RewriteDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

open Z3.Ast.Syntax
module U = FStar.UInt32
module L = FStar.List.Tot

let rec lemma_environment (p:modulus) (atoms:list expr) (e:expr)
                          (left right:assignment p)
  : Lemma (requires covered p atoms e /\
                    (forall (a:expr). L.mem a atoms ==> left a == right a))
          (ensures evaluate p left e == evaluate p right e)
          (decreases e) =
  match e with
  | App f args ->
    let op = opcode p f args in
    if op = 501 || op = 502 || op = 504 then
      lemma_environment_args p atoms args left right op
    else if op = 503 then
      (match args with [a] -> lemma_environment p atoms a left right | _ -> ())
    else if op = 7 then
      (match args with
       | [a; b] ->
         assert (covered_args p atoms [a; b]);
         assert (covered_args p atoms [b]);
         lemma_environment p atoms a left right;
         lemma_environment p atoms b left right
       | _ -> ())
    else ()
  | _ -> ()
and lemma_environment_args (p:modulus) (atoms:list expr) (args:list expr)
                          (left right:assignment p) (op:nat)
  : Lemma (requires covered_args p atoms args /\
                    (forall (a:expr). L.mem a atoms ==> left a == right a))
          (ensures evaluate_args p left op args == evaluate_args p right op args)
          (decreases args) =
  match args with
  | [] -> ()
  | a :: rest ->
    lemma_environment p atoms a left right;
    lemma_environment_args p atoms rest left right op

#push-options "--fuel 0 --ifuel 0"
let rec check_z (p:modulus) (atoms:list expr) (a b:expr) (x y:residue p)
                (z:U.t{U.v z <= U.v p})
  : Tot (ok:bool{ok ==> (forall (k:residue p). U.v z <= U.v k ==>
      evaluate p (lookup p atoms x y k) a == evaluate p (lookup p atoms x y k) b)})
  (decreases (U.v p - U.v z)) =
  if z = p then true
  else if evaluate p (lookup p atoms x y z) a <> evaluate p (lookup p atoms x y z) b then false
  else if not (check_z p atoms a b x y (U.add z 1ul)) then false
  else (
    let point (k:residue p) : Lemma (U.v z <= U.v k ==>
        evaluate p (lookup p atoms x y k) a == evaluate p (lookup p atoms x y k) b) =
      if U.v k = U.v z then U.v_inj k z else () in
    FStar.Classical.forall_intro point;
    true)

let rec check_y (p:modulus) (atoms:list expr) (a b:expr) (x:residue p)
                (y:U.t{U.v y <= U.v p})
  : Tot (ok:bool{ok ==> (forall (j k:residue p). U.v y <= U.v j ==>
      evaluate p (lookup p atoms x j k) a == evaluate p (lookup p atoms x j k) b)})
  (decreases (U.v p - U.v y)) =
  if y = p then true
  else if not (check_z p atoms a b x y 0ul) then false
  else if not (check_y p atoms a b x (U.add y 1ul)) then false
  else (
    let point (j:residue p) : Lemma (forall (k:residue p). U.v y <= U.v j ==>
        evaluate p (lookup p atoms x j k) a == evaluate p (lookup p atoms x j k) b) =
      if U.v j = U.v y then U.v_inj j y else () in
    FStar.Classical.forall_intro point;
    true)

let rec check_x (p:modulus) (atoms:list expr) (a b:expr) (x:U.t{U.v x <= U.v p})
  : Tot (ok:bool{ok ==> (forall (i j k:residue p). U.v x <= U.v i ==>
      evaluate p (lookup p atoms i j k) a == evaluate p (lookup p atoms i j k) b)})
  (decreases (U.v p - U.v x)) =
  if x = p then true
  else if not (check_y p atoms a b x 0ul) then false
  else if not (check_x p atoms a b (U.add x 1ul)) then false
  else (
    let point (i:residue p) : Lemma (forall (j k:residue p). U.v x <= U.v i ==>
        evaluate p (lookup p atoms i j k) a == evaluate p (lookup p atoms i j k) b) =
      if U.v i = U.v x then U.v_inj i x else () in
    FStar.Classical.forall_intro point;
    true)
#pop-options

let lemma_lookup (p:modulus) (atoms:list expr) (env:assignment p)
                 (a:expr)
  : Lemma (requires L.length atoms <= 3 /\ L.mem a atoms)
          (ensures lookup p atoms (env (sample atoms 0)) (env (sample atoms 1))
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

let lemma_check p a b env =
  let atoms = collect p b (collect p a []) in
  let x, y, z = env (sample atoms 0), env (sample atoms 1), env (sample atoms 2) in
  let local = lookup p atoms x y z in
  let point (e:expr) : Lemma (L.mem e atoms ==> local e == env e) =
    if L.mem e atoms then lemma_lookup p atoms env e else () in
  FStar.Classical.forall_intro point;
  lemma_environment p atoms a local env;
  lemma_environment p atoms b local env
