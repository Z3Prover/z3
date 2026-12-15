module ArenaScopedArithmeticTests

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module A = Z3.Arith.Linear.Syntax
module C = Z3.Arith.Integer.ScopedComparison
module L = FStar.List.Tot

let app (name:string) (tag:int) (result:sort) (xs:list expr) =
  App { decl_name=name; interp=Some tag; range=result;
        domain=L.map get_sort xs; int_params=[] } xs
let numeral (s:sort) (n:int) =
  App { decl_name="Int"; interp=Some 22; range=s; domain=[]; int_params=[n; 1] } []
let x = App { decl_name="scoped.x"; interp=None; range=A.int_s; domain=[]; int_params=[] } []
let bound = Var 0 A.int_s
let source = app ">" 30 bool_sort [bound; x]
let negative = app "*" 17 A.int_s [numeral A.int_s (-1); x]
let difference = app "+" 2 A.int_s [bound; negative]
let target (n:int) = app ">=" 29 bool_sort [difference; numeral A.int_s n]

let lemma_native_scoped_lowering () : Lemma True =
  assert_norm (C.check [A.int_s] source (target 1));
  assert_norm (C.check [A.int_s] (target 1) source);
  assert_norm (not (C.check [A.int_s] source (target 0)));
  assert_norm (not (C.check [A.int_s] source (target 2)));
  assert_norm (not (C.check [] source (target 1)));
  assert_norm (not (C.check [bool_sort] source (target 1)));
  assert_norm (not (C.check [A.int_s] source
    (app ">=" 30 bool_sort [difference; numeral A.int_s 1])));
  assert_norm (not (C.check [A.int_s] source
    (app ">=" 29 bool_sort [difference; numeral A.real_s 1])))
