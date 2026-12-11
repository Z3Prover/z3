module Z3.Array.EqualitySyntax

open Z3.Ast.Syntax
open Z3.Proof.Clause
module A = Z3.Array.Syntax
module LA = Z3.Arith.Linear.Syntax
module AR = Z3.Arith.Syntax

let rec lemma_default_sort (fuel:nat) (e d:expr)
  : Lemma (requires default_term fuel e == Some d)
          (ensures get_sort d == LA.int_s)
          (decreases fuel) =
  if fuel = 0 then ()
  else match e with
  | App _ [_] -> ()
  | App _ [a; _; _] -> lemma_default_sort (fuel - 1) a d
  | _ -> ()
