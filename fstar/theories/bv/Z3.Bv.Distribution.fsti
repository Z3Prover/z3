module Z3.Bv.Distribution

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module L = Z3.Bv.Linear

let term (w:pos) (op:L.operation) (args:list expr) : expr =
  App { decl_name = if op = L.Add then "bvadd" else "bvmul";
        domain = L.width_sorts w args; range = B.bv_sort w;
        interp = Some (if op = L.Add then B.op_add else B.op_mul);
        int_params = [w] } args

let addends (w:pos) (e:expr) : option (expr & expr) =
  match e with
  | App f [x; y] -> if L.classify f [x; y] = Some (w, L.Add) then Some (x, y) else None
  | _ -> None

let strip_zero (e:expr) : expr =
  match e with
  | App f [x; y] ->
    (match L.classify f [x; y] with
     | Some (w, L.Add) ->
       if B.numeral y = Some (w, 0) then x else if B.numeral x = Some (w, 0) then y else e
     | _ -> e)
  | _ -> e

let expand (e:expr) : option expr =
  match e with
  | App f [x; y] ->
    (match L.classify f [x; y] with
     | Some (w, L.Mul) ->
       (match addends w x, addends w y with
        | Some (a, b), Some (c, d) ->
          Some (term w L.Add [term w L.Mul [a; c]; term w L.Mul [b; c];
                               term w L.Mul [a; d]; term w L.Mul [b; d]])
        | Some (a, b), None ->
          Some (term w L.Add [term w L.Mul [a; y]; term w L.Mul [b; y]])
        | None, Some (c, d) ->
          Some (term w L.Add [term w L.Mul [x; c]; term w L.Mul [x; d]])
        | _, _ -> None)
     | _ -> None)
  | _ -> None

let direction (a b:expr) : bool =
  let root = strip_zero a in
  match expand root with
  | Some result -> L.check a root && L.check result b
  | None -> false

let check (a b:expr) : bool =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  (match get_sort a with SortApp (BvSymbol w) [] -> w > 0 && w <= 4096 | _ -> false) &&
  D.scoped [] a && D.scoped [] b && (direction a b || direction b a)

val lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires BV.word_model number truth /\ L.model number /\ check a b)
          (ensures get_sort a == get_sort b /\ number a == number b)
