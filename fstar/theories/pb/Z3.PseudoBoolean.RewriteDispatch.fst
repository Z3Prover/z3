module Z3.PseudoBoolean.RewriteDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module L = FStar.List.Tot
module T = Z3.Bool.TruthTable
module D = Z3.Ast.Scope

let rec lemma_weighted (rho:expr -> GTot bool) (op:comparison) (k:int)
    (cs:list int) (args:list T.skeleton) (values:list formula)
  : Lemma
      (requires args == compile_args values /\
                (forall x. L.mem x values ==> T.geval rho (compile x) == eval rho x))
      (ensures T.geval rho (weighted op k cs args) == compare op (sum rho cs values) k)
      (decreases cs)
  = match cs, values with
    | c :: rest, x :: xs ->
      lemma_weighted rho op (k - c) rest (compile_args xs) xs;
      lemma_weighted rho op k rest (compile_args xs) xs;
      T.lemma_boolean_ite_geval rho (compile x)
        (weighted op (k - c) rest (compile_args xs))
        (weighted op k rest (compile_args xs));
      if eval rho x then () else ()
    | _, _ -> ()

let rec lemma_compile (rho:expr -> GTot bool) (e:formula)
  : Lemma (T.geval rho (compile e) == eval rho e) (decreases e)
  = match e with
    | Atom _ | Constant _ -> ()
    | Negate x -> lemma_compile rho x
    | Nary op args -> lemma_compile_args rho op args
    | Equal x y | Implies x y -> lemma_compile rho x; lemma_compile rho y
    | Choose c t u ->
      lemma_compile rho c;
      lemma_compile rho t;
      lemma_compile rho u;
      T.lemma_boolean_ite_geval rho (compile c) (compile t) (compile u)
    | Weighted op k cs args ->
      lemma_compile_values rho args;
      lemma_weighted rho op k cs (compile_args args) args
and lemma_compile_args (rho:expr -> GTot bool) (op:T.nary_op) (args:list formula)
  : Lemma (T.geval_args rho op (compile_args args) == eval_args rho op args)
      (decreases args)
  = match args with
    | [] -> ()
    | x :: xs -> lemma_compile rho x; lemma_compile_args rho op xs
and lemma_compile_values (rho:expr -> GTot bool) (args:list formula)
  : Lemma (forall x. L.mem x args ==> T.geval rho (compile x) == eval rho x)
      (decreases args)
  = match args with
    | [] -> ()
    | x :: xs -> lemma_compile rho x; lemma_compile_values rho xs

let lemma_check (rho:expr -> GTot bool) (s t:expr)
  : Lemma (requires check s t)
          (ensures D.scoped [] s /\ D.scoped [] t /\
                   eval rho (parse s) == eval rho (parse t))
  = let a = compile (parse s) in
    let b = compile (parse t) in
    let support = L.append (T.support a) (T.support b) in
    T.lemma_unique_mem support;
    T.lemma_mem_append (T.support a) (T.support b);
    T.lemma_check_rows_sound_ghost (T.unique support) (fun _ -> false) rho a b;
    lemma_compile rho (parse s);
    lemma_compile rho (parse t)
