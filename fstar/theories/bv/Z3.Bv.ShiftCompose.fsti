module Z3.Bv.ShiftCompose

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module L = Z3.Bv.Linear
module S = Z3.Bv.Slice

type reduction = {
  width:pos;
  first:expr;
  second:expr;
  operand:expr;
  inner:expr;
  sum:expr;
  shifted:expr;
  condition:expr
}

let parts (a b:expr) : option reduction =
  match S.classify a with
  | Some (w, S.VariableShift S.Left v second inner) ->
    (match S.classify inner, B.ite_parts b with
     | Some (wi, S.VariableShift S.Left vi first operand), Some (condition, shifted, zero) ->
       (match S.classify shifted with
        | Some (wt, S.VariableShift S.Left vt sum source) ->
          (match sum with
           | App f [left; right] ->
             if w <= 4096 && v = w && wi = w && vi = w && wt = w && vt = w &&
                source = operand && left = first && right = second &&
                L.classify f [left; right] = Some (w, L.Add) &&
                condition = B.unsigned w B.op_ule first sum && zero = B.literal w 0
             then Some {width = w; first = first; second = second; operand = operand;
                        inner = inner; sum = sum; shifted = shifted; condition = condition}
             else None
           | _ -> None)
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

val lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires BV.order_model number truth /\ BV.choice_model number truth /\
                    L.model number /\ S.model number /\ check a b)
          (ensures get_sort a == get_sort b /\ number a == number b)
