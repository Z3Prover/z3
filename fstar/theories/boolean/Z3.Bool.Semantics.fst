module Z3.Bool.Semantics

open Z3.Ast.Syntax
module Classical = FStar.Classical

(* ----------------------------------------------------------------- *)
(* `basic_op_kind` (src/ast/ast.h), expression-level subset            *)
(* ----------------------------------------------------------------- *)

let lemma_decl_kind_of_injective (op1 op2:basic_op)
  : Lemma (requires decl_kind_of op1 = decl_kind_of op2) (ensures op1 == op2)
  = ()

(* `f` is (the declaration of) an application of `op`. *)
let rec lemma_all_distinct_from_spec (#a:eqtype) (x:a) (xs:list a)
  : Lemma (all_distinct_from x xs <==> distinct_from x xs)
          (decreases xs) =
  match xs with
  | [] -> ()
  | _ :: rest -> lemma_all_distinct_from_spec x rest

let rec lemma_all_distinct_spec (#a:eqtype) (xs:list a)
  : Lemma (all_distinct xs <==> distinct_values xs)
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_all_distinct_from_spec x rest;
    lemma_all_distinct_spec rest

(* ----------------------------------------------------------------- *)
(* Boolean evaluation                                                   *)
(* ----------------------------------------------------------------- *)

(* `eval_bool i to_bool e rho` gives a Bool-sorted `e` a concrete
   truth value: the propositional connectives and `ite` recurse
   structurally; `=`/`distinct` compare the generic `value`
   denotations of their (possibly non-Boolean-sorted) arguments via
   `Z3.Ast.Syntax.eval`, hence requiring `value:eqtype`; any other node
   (an uninterpreted Boolean atom, or an application from a different
   family entirely, e.g. a string/arithmetic predicate this theory
   does not recognize) falls back to `to_bool` applied to its generic
   `eval`uation -- the one place genuine model-dependence enters for
   atoms this module does not itself interpret. `and`/`or` are
   modeled as Z3 actually represents them, n-ary (not fixed arity 2),
   via the sibling `eval_and`/`eval_or`. *)
let lemma_eval_bool_double_negation (#value:eqtype) (i:interpretation value) (to_bool:value -> bool)
    (f_not:func_decl{is_basic_op f_not Op_not}) (a:expr) (rho:env value)
  : Lemma (eval_bool i to_bool (App f_not [App f_not [a]]) rho == eval_bool i to_bool a rho)
  = ()

(* `distinct` really does demand pairwise difference: two arguments
   that are `distinct` cannot have equal `eval`uations. *)
let lemma_eval_bool_distinct_pairwise (#value:eqtype) (i:interpretation value) (to_bool:value -> bool)
    (f_di:func_decl{is_basic_op f_di Op_distinct}) (a b:expr) (rho:env value)
  : Lemma (requires eval_bool i to_bool (App f_di [a; b]) rho)
          (ensures eval i a rho <> eval i b rho)
  = ()
