module Z3.Arith.Integer.RewriteModularTests

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module D = Z3.Arith.Integer.DivisionSoundness
module R = Z3.Arith.Integer.RewriteModular

let variable (name:string) : expr =
  App { decl_name = name; domain = []; range = A.int_s; interp = None; int_params = [] } []
let num (n:int) : expr =
  App { decl_name = "numeral"; domain = []; range = A.int_s;
        interp = Some op_num_rational; int_params = [n; 1] } []
let binary (product:bool) (x y:expr) : expr =
  App { decl_name = (if product then "*" else "+"); domain = [A.int_s; A.int_s];
        range = A.int_s; int_params = [];
        interp = Some (if product then op_mul else op_plus) } [x; y]
let modulo (x d:expr) : expr = App D.remainder_decl [x; d]
let x, y = variable "x", variable "y"
let source = binary false (binary true (num 7) x) (num 8)
let reduced = binary false (binary true (num 2) x) (num 3)

let lemma_cases () : Lemma True =
  assert_norm (R.check (modulo source (num 5)) (modulo reduced (num 5)));
  assert_norm (R.check (modulo source (num (-5))) (modulo reduced (num (-5))));
  assert_norm (R.check (modulo (binary false x (binary true (num 4) y)) y) (modulo x y));
  assert_norm (R.check (modulo x (binary true (num (-1)) y)) (modulo x y));
  assert_norm (R.check (modulo (binary false x (binary true (num 0) y)) (num 0))
                      (modulo x (num 0)))

let lemma_refusals () : Lemma True =
  assert_norm (not (R.check (modulo source (num 5)) (modulo reduced (num 3))));
  assert_norm (not (R.check (modulo source (num 5))
    (modulo (binary false (binary true (num 3) x) (num 3)) (num 5))));
  assert_norm (not (R.check (modulo source (num 5))
    (modulo (binary false (binary true (num 2) x) (num 2)) (num 5))));
  assert_norm (not (R.check (modulo (binary false x (num 1)) (num 0)) (modulo x (num 0))));
  assert_norm (not (R.check (modulo x (binary true (num (-2)) y)) (modulo x y)));
  assert_norm (not (R.check (App { D.remainder_decl with interp = None } [source; num 5])
    (modulo reduced (num 5))))
