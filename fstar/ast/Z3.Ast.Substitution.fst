module Z3.Ast.Substitution

open Z3.Ast.Syntax
open FStar.List.Tot
module B = Z3.Ast.Binding
module L = FStar.List.Tot

let lemma_under (#value:Type) (i:interpretation value) (theta:substitution)
                (rho sigma:env value) (vs:list value)
  : Lemma (requires quant_extensional i /\ environments i theta rho sigma)
          (ensures environments i (under (L.length vs) theta) (shift vs rho) (shift vs sigma))
  = let indices (n:nat) (s:sort) (e:expr)
      : Lemma (under (L.length vs) theta n s == Some e ==>
               shift vs rho n == eval i e (shift vs sigma))
      = if n < L.length vs then ()
        else match theta (n - L.length vs) s with
        | Some t -> B.lemma_lift_under i t sigma vs
        | None -> () in
    FStar.Classical.forall_intro_3 indices

let rec lemma_eval_length (#value:Type) (i:interpretation value)
                         (args:list expr) (rho:env value)
  : Lemma (L.length (eval_args i args rho) == L.length args) (decreases args)
  = match args with [] -> () | _ :: rest -> lemma_eval_length i rest rho

let rec lemma_eval_index (#value:Type) (i:interpretation value) (args:list expr) (rho:env value)
                        (n:nat{n < L.length args})
  : Lemma (requires n < L.length (eval_args i args rho))
          (ensures L.index (eval_args i args rho) n == eval i (L.index args n) rho)
          (decreases args)
  = match args with
    | [] -> ()
    | _ :: rest -> if n = 0 then () else lemma_eval_index i rest rho (n - 1)

let lemma_substitute (#value:Type) (i:interpretation value) (rho:env value)
                     (args:list expr) (body result:expr)
  : Lemma (requires quant_extensional i /\ substitute args body == Some result)
          (ensures eval i body (shift (eval_args i args rho) rho) == eval i result rho)
  = lemma_eval_length i args rho;
    let indices (n:nat) (s:sort) (e:expr)
      : Lemma (arguments args n s == Some e ==>
               shift (eval_args i args rho) rho n == eval i e rho)
      = if n < L.length args then lemma_eval_index i args rho n else () in
    FStar.Classical.forall_intro_3 indices;
    lemma_apply i (arguments args) (shift (eval_args i args rho) rho) rho body result
