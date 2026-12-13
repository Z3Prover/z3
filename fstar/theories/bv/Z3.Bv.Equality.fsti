module Z3.Bv.Equality

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module C = Z3.Bool.Conjunction
module D = Z3.Ast.Scope
module K = Z3.Bv.Bitwise
module L = FStar.List.Tot
module Q = Z3.Bool.TruthTable
module R = Z3.Proof.Clause
module S = Z3.Bv.Slice

type word_equality = { width:pos; left:expr; right:expr }

let equality_parts (e:expr) : option word_equality =
  match e with
  | App f [a; b] ->
    (match get_sort a with
     | SortApp (BvSymbol w) [] ->
       if w > 0 && w <= 256 && get_sort b = B.bv_sort w && f = R.eq_decl (B.bv_sort w)
       then Some { width = w; left = a; right = b } else None
     | _ -> None)
  | _ -> None

let rec equal_bits (w:pos) (start count:nat) (a b:expr)
  : Tot (option (list (Q.formula S.cell))) (decreases count) =
  if count = 0 then Some []
  else match S.normalize_bit S.NaryGuards 64 w start a,
             S.normalize_bit S.NaryGuards 64 w start b,
             equal_bits w (start + 1) (count - 1) a b with
       | Some p, Some q, Some rest -> Some (Q.Eq p q :: rest)
       | _, _, _ -> None

let normalize_equality (e:expr) : Q.formula S.cell =
  match equality_parts e with
  | Some p ->
    (match equal_bits p.width 0 p.width p.left p.right with
     | Some ps -> Q.Nary Q.And ps
     | None -> S.normalize_guard S.NaryGuards 64 e)
  | None -> S.normalize_guard S.NaryGuards 64 e

let rec normalize (e:expr) : Tot (Q.formula S.cell) (decreases e) =
  match e with
  | App f args ->
    if f = R.and_decl args && L.for_all (fun x -> get_sort x = bool_sort) args
    then Q.Nary Q.And (normalize_args args)
    else normalize_equality e
  | _ -> normalize_equality e

and normalize_args (args:list expr) : Tot (list (Q.formula S.cell)) (decreases args) =
  match args with [] -> [] | e :: rest -> normalize e :: normalize_args rest

let check (a b:expr) : bool =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b && get_sort a = bool_sort && get_sort b = bool_sort &&
  C.equivalent (normalize a) (normalize b)

val lemma_equal_bits (number:expr -> GTot int) (truth:expr -> GTot bool)
                     (w:pos) (start count:nat) (a b:expr) (ps:list (Q.formula S.cell))
  : Lemma (requires S.model number /\ BV.choice_model number truth /\ S.guard_model number truth /\
                    D.scoped [] a /\ D.scoped [] b /\ get_sort a == B.bv_sort w /\
                    get_sort b == B.bv_sort w /\ start + count == w /\
                    equal_bits w start count a b == Some ps)
          (ensures Q.geval_args (S.value number truth) Q.And ps ==
                   (number a / pow2 start = number b / pow2 start))

val lemma_normalize (number:expr -> GTot int) (truth:expr -> GTot bool) (e:expr)
  : Lemma (requires S.model number /\ BV.choice_model number truth /\ S.guard_model number truth /\
                    D.scoped [] e /\ get_sort e == bool_sort)
          (ensures Q.geval (S.value number truth) (normalize e) == truth e)

val lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires S.model number /\ BV.choice_model number truth /\ S.guard_model number truth /\
                    check a b)
          (ensures D.scoped [] a /\ D.scoped [] b /\ get_sort a == bool_sort /\
                   get_sort b == bool_sort /\ truth a == truth b)
