module Z3.Quantifier.Skolem

open Z3.Ast.Syntax
open Z3.Proof.Clause
open Z3.Proof.Index
module L = FStar.List.Tot
open FStar.List.Tot

let lemma_substitute_sort (depth count:nat) (deps:list dependency)
                            (ws:list witness) (e result:expr)
    : Lemma (requires substitute depth count deps ws e == Some result)
            (ensures get_sort e == get_sort result) =
    match e with Var _ _ | App _ _ | Quantifier _ _ _ _ -> ()

let rec lemma_witness_lookup (sorts:list sort) (deps:list dependency) (ws:list witness)
                             (n:nat) (f:func_decl)
  : Lemma (requires valid_witnesses sorts deps ws /\ lookup n ws == Some f)
          (ensures n < L.length sorts /\ f.interp == None /\ component f ws == Some n)
          (decreases ws) =
  match ws with
  | [] -> ()
  | (m, _) :: rest ->
    if n <> m then lemma_witness_lookup sorts deps rest n f
