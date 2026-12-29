module Z3.Bv.ShiftProduct

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module D = Z3.Ast.Scope
module L = Z3.Bv.Linear
module S = Z3.Bv.Slice

type reduction = {
  width:pos;
  shifted:expr;
  amount:expr;
  first:expr;
  second:expr;
  product:expr
}

let parts (a b:expr) : option reduction =
  match a with
  | App f [shifted; y] ->
    (match L.classify f [shifted; y], S.classify shifted, S.classify b with
     | Some (w, L.Mul), Some (ws, S.VariableShift S.Left vs count x),
       Some (wt, S.VariableShift S.Left vt amount product) ->
       (match product with
        | App h [p; q] ->
          if ws = w && vs = w && wt = w && vt = w && count = amount &&
             L.classify h [p; q] = Some (w, L.Mul) &&
             ((p = x && q = y) || (p = y && q = x))
          then Some {width = w; shifted = shifted; amount = amount; first = x;
                     second = y; product = product}
          else None
        | _ -> None)
     | _ -> None)
  | _ -> None

let check (a b:expr) : bool =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b && (Some? (parts a b) || Some? (parts b a))

val lemma_width (a b:expr)
  : Lemma (requires check a b)
          (ensures (match get_sort a with
                   | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096 /\ get_sort b == get_sort a
                   | _ -> False))

val lemma_check (number:expr -> GTot int) (a b:expr)
  : Lemma (requires L.model number /\ S.model number /\ check a b)
          (ensures get_sort a == get_sort b /\ number a == number b)
