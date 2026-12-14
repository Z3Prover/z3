module Z3.Bv.RemainderBound

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open Z3.Bv.Syntax
module B = Z3.Bv.Syntax
module D = Z3.Ast.Scope
module G = Z3.Bv.Division
module L = Z3.Bv.Linear
module S = Z3.Bv.Signed

type reduction = { word_width:pos; divisor:pos; cutoff:pos }

let parts (a b:expr) : option reduction =
  match S.comparison a, S.comparison b with
  | Some (c:B.unsigned_comparison), Some (target:B.unsigned_comparison) ->
    if c.width <> target.width || c.relation <> B.op_sle ||
       target.relation <> B.op_sle then None
    else (match c.lhs with
      | App add [x; product] ->
        (match product with
        | App mul [minus; r] ->
         (match G.binary r, B.numeral c.rhs, B.numeral target.rhs with
         | Some (rem:B.unsigned_comparison), Some (wc, cutoff), Some (wt, threshold) ->
           (match B.numeral rem.rhs with
            | Some (wd, divisor) ->
              let w = c.width in
              if L.classify add [x; product] = Some (w, L.Add) &&
                 L.classify mul [minus; r] = Some (w, L.Mul) &&
                 B.numeral minus = Some (w, pow2 w - 1) &&
                 rem.width = w && rem.relation = B.op_srem_i && rem.lhs = x &&
                 target.lhs = x && wc = w && wt = w && wd = w &&
                 divisor > 0 && cutoff > 0 && divisor < pow2 (w - 1) &&
                 cutoff % divisor = 0 && threshold = divisor + cutoff - 1 &&
                 threshold < pow2 (w - 1)
              then Some { word_width = w; divisor = divisor; cutoff = cutoff }
              else None
            | None -> None)
          | _, _, _ -> None)
        | _ -> None)
      | _ -> None)
  | _, _ -> None

let check (a b:expr) : bool =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b && (Some? (parts a b) || Some? (parts b a))

val lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires G.context number truth /\ L.model number /\ check a b)
          (ensures get_sort a == bool_sort /\ get_sort b == bool_sort /\ truth a == truth b)
