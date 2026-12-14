module Z3.Bv.ScopedConcat

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module R = Z3.Proof.Clause

let projection (c:B.concatenation) (v:expr) (high:bool) : expr =
  let w = c.left_width + c.right_width in
  let h = if high then w - 1 else c.right_width - 1 in
  let l = if high then c.right_width else 0 in
  App { decl_name = "extract"; domain = [B.bv_sort w];
        range = B.bv_sort (if high then c.left_width else c.right_width);
        interp = Some B.op_extract; int_params = [w; h; l] } [v]

let rewrite (e:expr) : option expr =
  match e with
  | App f [word; v] ->
    (match B.concat_parts word with
     | Some c ->
       if f <> R.eq_decl (get_sort word) || get_sort v <> get_sort word then None
       else let eqs = [R.mk_eq_expr c.left (projection c v true);
                       R.mk_eq_expr c.right (projection c v false)] in
            Some (App (R.and_decl eqs) eqs)
     | None -> None)
  | _ -> None

let check (scope:list sort) (a b:expr) : bool =
  Some? (expression_budget 512 a) && Some? (expression_budget 512 b) &&
  D.scoped scope a && D.scoped scope b && (rewrite a = Some b || rewrite b = Some a)

(* The usual primitive meanings, evaluated in the current binder environment. *)
let model (scope:list sort) (number:expr -> GTot int) (truth:expr -> GTot bool) : prop =
  (forall (w:pos) (e:expr).
    D.scoped scope e /\ get_sort e == B.bv_sort w ==> 0 <= number e /\ number e < pow2 w) /\
  (forall (e:expr).
    D.scoped scope e ==>
    (match B.concat_parts e with
     | Some c -> number e == number c.left * pow2 c.right_width + number c.right
     | None -> True)) /\
  (forall (e:expr).
    D.scoped scope e ==>
    (match B.extract_parts e with
     | Some s -> number e == (number s.operand / pow2 s.low) % pow2 (s.high - s.low + 1)
     | None -> True)) /\
  (forall (w:pos) (x y:expr).
    D.scoped scope x /\ D.scoped scope y /\
    get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w ==>
    truth (R.mk_eq_expr x y) == (number x = number y)) /\
  (forall (args:list expr).
    D.scoped_args scope args /\ FStar.List.Tot.for_all (fun e -> get_sort e = bool_sort) args ==>
    truth (App (R.and_decl args) args) == BV.truth_all truth args)

val lemma_check (scope:list sort) (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires model scope number truth /\ check scope a b)
          (ensures D.scoped scope a /\ D.scoped scope b /\
                   get_sort a == bool_sort /\ get_sort b == bool_sort /\ truth a == truth b)
