module Z3.Bv.SymbolicRotate

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module K = Z3.Bv.Bitwise
module L = Z3.Bv.Linear

type rotation = { width:pos; left:bool; word:expr; amount:expr }

let parts (e:expr) : option rotation =
  match e with
  | App f [x; n] ->
    (match f.int_params with
     | [w] ->
       if w > 0 && w <= 4096 &&
          (f.interp = Some B.op_ext_rotate_left || f.interp = Some B.op_ext_rotate_right) &&
          f.domain = [B.bv_sort w; B.bv_sort w] && f.range = B.bv_sort w &&
          get_sort x = B.bv_sort w && get_sort n = B.bv_sort w
       then Some { width = w; left = f.interp = Some B.op_ext_rotate_left; word = x; amount = n }
       else None
     | _ -> None)
  | _ -> None

let delta (left:bool) (n:int) : int = if left then -n else n
let index (w:pos) (left:bool) (n k:int) : nat = (k + delta left n) % w

let composition (a b:expr) : bool =
  match parts a with
  | Some outer ->
    (match parts outer.word with
     | Some inner ->
       outer.width = inner.width &&
       ((outer.left <> inner.left && outer.amount = inner.amount && b = inner.word) ||
        (match parts b with
         | Some target ->
           target.width = outer.width && target.left = outer.left && target.word = inner.word &&
           pow2 outer.width % outer.width = 0 &&
           (match target.amount with
            | App f [x; y] ->
              if outer.left = inner.left then
                L.classify f [x; y] = Some (outer.width, L.Add) &&
                ((x = outer.amount && y = inner.amount) ||
                 (y = outer.amount && x = inner.amount))
              else L.classify f [x; y] = Some (outer.width, L.Sub) &&
                   x = outer.amount && y = inner.amount
            | _ -> false)
         | None -> false))
     | None -> false)
  | None -> false

let check (a b:expr) : bool =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b && (composition a b || composition b a)

(* Primitive bit-address semantics, with no restriction to numeral counts. *)
let model (number:expr -> GTot int) : prop =
  forall (e:expr) (r:rotation) (k:nat).
    D.scoped [] e /\ parts e == Some r /\ k < r.width ==>
    K.bit (number e) k ==
      K.bit (number r.word) (index r.width r.left (number r.amount) k)

val lemma_check (number:expr -> GTot int) (a b:expr)
  : Lemma (requires BV.range_model number /\ L.model number /\ model number /\ check a b)
          (ensures D.scoped [] a /\ D.scoped [] b /\ get_sort a == get_sort b /\
                   (match get_sort a with
                    | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096
                    | _ -> False) /\ number a == number b)
