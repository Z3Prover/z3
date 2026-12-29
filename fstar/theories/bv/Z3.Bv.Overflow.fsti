module Z3.Bv.Overflow

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module C = Z3.Bv.Conversion
module D = Z3.Ast.Scope
module K = Z3.Bv.Bitwise
module L = FStar.List.Tot
module Linear = Z3.Bv.Linear
module R = Z3.Proof.Clause
module S = Z3.Bv.Signed
module Slice = Z3.Bv.Slice

type predicate = { width:pos; operation:decl_kind; left:expr; right:expr }

let binary_tag (op:decl_kind) : bool =
  op = B.op_sdivo || op = B.op_uaddo || op = B.op_usubo ||
  op = B.op_saddo || op = B.op_ssubo || op = B.op_umulo ||
  op = B.op_smulo || op = B.op_umul_noovfl ||
  op = B.op_smul_noovfl || op = B.op_smul_noudfl

let classify (e:expr) : option predicate =
  match e with
  | App f args ->
    (match f.int_params, f.interp, args with
     | [w], Some op, x :: rest ->
       if w > 0 && w <= 4096 && f.range = bool_sort &&
          f.domain = L.map (fun _ -> B.bv_sort w) args &&
          sorts_match args f.domain
       then
         (match rest with
          | [] -> if op = B.op_nego then
              Some { width = w; operation = op; left = x; right = x } else None
          | [y] -> if binary_tag op then
              Some { width = w; operation = op; left = x; right = y } else None
          | _ -> None)
       else None
     | _, _, _ -> None)
  | _ -> None

let value (w:pos) (op:decl_kind) (x y:int) : bool =
  let low = -pow2 (w - 1) in
  let high = pow2 (w - 1) - 1 in
  let sx = S.signed w x in
  let sy = S.signed w y in
  if op = B.op_nego then sx = low
  else if op = B.op_sdivo then sx = low && sy = -1
  else if op = B.op_uaddo then x + y >= pow2 w
  else if op = B.op_usubo then x < y
  else if op = B.op_saddo then sx + sy < low || sx + sy > high
  else if op = B.op_ssubo then sx - sy < low || sx - sy > high
  else if op = B.op_umulo then x * y >= pow2 w
  else if op = B.op_smulo then sx * sy < low || sx * sy > high
  else if op = B.op_umul_noovfl then x * y < pow2 w
  else if op = B.op_smul_noovfl then sx * sy <= high
  else low <= sx * sy

(* Primitive arithmetic meanings, independent of rewrite acceptance. *)
let model (number:expr -> GTot int) (truth:expr -> GTot bool) : prop =
  forall (e:expr) (p:predicate).
    D.scoped [] e /\ classify e == Some p ==>
    truth e == value p.width p.operation (number p.left) (number p.right)

let context (number:expr -> GTot int) (truth:expr -> GTot bool) : prop =
  BV.order_model number truth /\ Linear.model number /\
  C.model number truth /\ Slice.guard_model number truth /\
  S.model number truth /\ model number truth

let application (w:pos) (op:decl_kind) (args:list expr) : expr =
  App { decl_name =
          if op = B.op_nego then "bvnego" else if op = B.op_sdivo then "bvsdivo"
          else if op = B.op_uaddo then "bvuaddo" else if op = B.op_usubo then "bvusubo"
          else if op = B.op_saddo then "bvsaddo" else if op = B.op_ssubo then "bvssubo"
          else if op = B.op_umulo then "bvumulo" else if op = B.op_smulo then "bvsmulo"
          else if op = B.op_umul_noovfl then "bvumul_noovfl"
          else if op = B.op_smul_noovfl then "bvsmul_noovfl" else "bvsmul_noudfl";
        domain = L.map (fun _ -> B.bv_sort w) args; range = bool_sort;
        interp = Some op; int_params = [w] } args

let arithmetic (w:pos) (op:decl_kind) (x y:expr) : expr =
  App { decl_name = if op = B.op_add then "bvadd" else if op = B.op_sub then "bvsub" else "bvmul";
        domain = [B.bv_sort w; B.bv_sort w]; range = B.bv_sort w;
        interp = Some op; int_params = [w] } [x; y]

let extension (signed:bool) (w:pos) (x:expr) : expr =
  App { decl_name = if signed then "sign_extend" else "zero_extend";
        domain = [B.bv_sort w]; range = B.bv_sort (w + w);
        interp = Some (if signed then B.op_sign_extend else B.op_zero_extend);
        int_params = [w; w] } [x]

let sign (w:pos) (x:expr) : expr =
  App { decl_name = "bit2bool"; domain = [B.bv_sort w]; range = bool_sort;
        interp = Some B.op_bit2bool; int_params = [w; w - 1] } [x]

let conjunction (a b:expr) : expr = App (R.and_decl [a; b]) [a; b]

let formula (p:predicate) : expr =
  let w = p.width in
  let op = p.operation in
  let x = p.left in
  let y = p.right in
  let minimum = B.literal w (pow2 (w - 1)) in
  if op = B.op_nego then R.mk_eq_expr x minimum
  else if op = B.op_sdivo then
    conjunction (R.mk_eq_expr x minimum) (R.mk_eq_expr y (B.literal w (pow2 w - 1)))
  else if op = B.op_uaddo then B.unsigned w B.op_ult (arithmetic w B.op_add x y) x
  else if op = B.op_usubo then B.unsigned w B.op_ult x y
  else if op = B.op_saddo || op = B.op_ssubo then
    let same_sign = R.mk_eq_expr (sign w x) (sign w y) in
    let result = arithmetic w (if op = B.op_saddo then B.op_add else B.op_sub) x y in
    conjunction (if op = B.op_saddo then same_sign else R.mk_not_expr same_sign)
      (R.mk_not_expr (R.mk_eq_expr (sign w x) (sign w result)))
  else if op = B.op_umulo then R.mk_not_expr (application w B.op_umul_noovfl [x; y])
  else if op = B.op_smulo then
    R.mk_not_expr (conjunction (application w B.op_smul_noovfl [x; y])
                               (application w B.op_smul_noudfl [x; y]))
  else
    let signed = op <> B.op_umul_noovfl in
    let product = arithmetic (w + w) B.op_mul (extension signed w x) (extension signed w y) in
    if not signed then R.mk_eq_expr (B.order_slice (w + w) (w + w - 1) w product) (B.literal w 0)
    else if op = B.op_smul_noovfl then
      S.compare (w + w) B.op_sle product (B.literal (w + w) (pow2 (w - 1) - 1))
    else S.compare (w + w) B.op_sle
      (B.literal (w + w) (pow2 (w + w) - pow2 (w - 1))) product

let constant (b:bool) : expr = if b then R.true_expr else R.false_expr

let definition (e:expr) : option expr =
  match classify e with
  | None -> None
  | Some p ->
    if (p.operation = B.op_umulo || p.operation = B.op_smulo ||
        p.operation = B.op_umul_noovfl || p.operation = B.op_smul_noovfl ||
        p.operation = B.op_smul_noudfl) && p.width + p.width > 4096
    then None
    else if p.operation = B.op_umulo then
      Some (R.mk_not_expr (formula { p with operation = B.op_umul_noovfl }))
    else if p.operation = B.op_smulo then
      Some (R.mk_not_expr (conjunction
        (formula { p with operation = B.op_smul_noovfl })
        (formula { p with operation = B.op_smul_noudfl })))
    else Some (formula p)

let rewrite (e:expr) : option expr =
  match classify e with
  | None -> None
  | Some p ->
    let w = p.width in
    let op = p.operation in
    match B.numeral p.left, B.numeral p.right with
    | Some (a, x), Some (b, y) ->
      if a = w && b = w then Some (constant (value w op x y)) else None
    | _, _ ->
      let zero = B.numeral p.left = Some (w, 0) || B.numeral p.right = Some (w, 0) in
      let one = B.numeral p.left = Some (w, 1) || B.numeral p.right = Some (w, 1) in
      if (op = B.op_umul_noovfl && (zero || one)) ||
         ((op = B.op_smul_noovfl || op = B.op_smul_noudfl) && (zero || (w > 1 && one)))
      then Some R.true_expr
      else if (op = B.op_umul_noovfl || op = B.op_smul_noovfl || op = B.op_smul_noudfl) && w + w > 4096
      then None
      else Some (formula p)

let check (a b:expr) : bool =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped [] a && D.scoped [] b &&
  (rewrite a = Some b || rewrite b = Some a ||
   definition a = Some b || definition b = Some a)

val lemma_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires context number truth /\ D.scoped [] e /\ rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == bool_sort /\
                   get_sort result == bool_sort /\ truth e == truth result)

val lemma_check (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires context number truth /\ check a b)
          (ensures get_sort a == bool_sort /\ get_sort b == bool_sort /\ truth a == truth b)
