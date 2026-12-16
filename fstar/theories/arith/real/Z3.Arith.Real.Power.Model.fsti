module Z3.Arith.Real.Power.Model

open FStar.Real
module R = Z3.Arith.Real.Power
open Z3.Ast.Syntax

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10"

let declaration : func_decl = {
  decl_name = "^";
  domain = [SortApp RealSymbol []; SortApp RealSymbol []];
  range = SortApp RealSymbol [];
  interp = Some Z3.Ast.Tags.op_power;
  int_params = [];
}

val classifier (_:unit) : GTot R.classifier

[@@"opaque_to_smt"]
let value (x y:real) : GTot real = R.power (classifier ()) x y

val zero_exponent (x:real) : Lemma (value x zero == one)
val one_exponent (x:real) : Lemma (value x one == x)
val one_base (y:real) : Lemma (value one y == one)
val zero_base (y:real) : Lemma (value zero y == (if y == zero then one else zero))
val positive_base (x:real{x >. zero}) (y:real) : Lemma (value x y >. zero)
val natural (x:real) (n:nat)
  : Lemma (value x (of_int n) == Z3.Arith.Rewriter.Power.ipow x n)
