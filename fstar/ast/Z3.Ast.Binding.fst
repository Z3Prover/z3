module Z3.Ast.Binding

open Z3.Ast.Syntax
open FStar.List.Tot
module L = FStar.List.Tot

let lemma_lift_under (#value:Type) (i:interpretation value) (e:expr)
                     (rho:env value) (vs:list value)
  : Lemma (requires quant_extensional i)
          (ensures eval i (lift (L.length vs) 0 e) (shift vs rho) == eval i e rho)
  = let indices (n:nat)
      : Lemma (shift vs rho (n + L.length vs) == rho n) = () in
    FStar.Classical.forall_intro indices;
    lemma_lift i e (L.length vs) 0 rho (shift vs rho)
