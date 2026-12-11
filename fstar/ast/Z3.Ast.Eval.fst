module Z3.Ast.Eval

open Z3.Ast.Syntax
module B = Z3.Bool.Semantics

let rec lemma_teval_bool_lift (#value:eqtype) (i:tot_interpretation value)
    (q:quantifier_kind -> list sort -> (list value -> GTot value) -> GTot value)
    (to_bool:value -> bool) (e:expr) (rho:env value)
  : Lemma (requires quantifier_free e)
          (ensures teval_bool i to_bool e rho == B.eval_bool (lift i q) to_bool e rho)
          (decreases e)
  = lemma_teval_lift i q e rho;
    match e with
    | Var _ _ -> ()
    | App f args ->
      lemma_teval_lift_args i q args rho;
      lemma_teval_and_lift i q to_bool args rho;
      lemma_teval_or_lift i q to_bool args rho;
      (match args with
       | [a] -> lemma_teval_bool_lift i q to_bool a rho
       | [a; b] ->
         lemma_teval_bool_lift i q to_bool a rho;
         lemma_teval_bool_lift i q to_bool b rho;
         lemma_teval_lift i q a rho;
         lemma_teval_lift i q b rho
       | [c; t; fe] ->
         lemma_teval_bool_lift i q to_bool c rho;
         lemma_teval_bool_lift i q to_bool t rho;
         lemma_teval_bool_lift i q to_bool fe rho
       | _ -> ())

and lemma_teval_and_lift (#value:eqtype) (i:tot_interpretation value)
    (q:quantifier_kind -> list sort -> (list value -> GTot value) -> GTot value)
    (to_bool:value -> bool) (args:list expr) (rho:env value)
  : Lemma (requires quantifier_free_args args)
          (ensures teval_and i to_bool args rho == B.eval_and (lift i q) to_bool args rho)
          (decreases args)
  = match args with
    | [] -> ()
    | a :: rest -> lemma_teval_bool_lift i q to_bool a rho; lemma_teval_and_lift i q to_bool rest rho

and lemma_teval_or_lift (#value:eqtype) (i:tot_interpretation value)
    (q:quantifier_kind -> list sort -> (list value -> GTot value) -> GTot value)
    (to_bool:value -> bool) (args:list expr) (rho:env value)
  : Lemma (requires quantifier_free_args args)
          (ensures teval_or i to_bool args rho == B.eval_or (lift i q) to_bool args rho)
          (decreases args)
  = match args with
    | [] -> ()
    | a :: rest -> lemma_teval_bool_lift i q to_bool a rho; lemma_teval_or_lift i q to_bool rest rho
