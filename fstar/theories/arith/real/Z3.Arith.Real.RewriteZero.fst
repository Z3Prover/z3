module Z3.Arith.Real.RewriteZero

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

open Z3.Ast.Syntax
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module B = Z3.Bool.TruthTable
module D = Z3.Ast.Scope
module E = Z3.Arith.Polynomial
module L = FStar.List.Tot
module LIN = Z3.Arith.Real.Linear
module PW = Z3.Arith.RewritePolynomial
module RL = Z3.Arith.Real.Semantics
module S = Z3.Datatype.Signature
module SG = Z3.Arith.RewriteSign
module T = Z3.Semantics.Core
module V = Z3.Datatype.Value

let lemma_binary (scope:list sort) (v:expr -> real) (name:string) (tag:decl_kind) (x y:expr)
  : Lemma (requires PW.faithful scope v /\ D.scoped scope x /\ D.scoped scope y /\
                    A.numeric_sort (get_sort x) /\ get_sort x == get_sort y /\
                    ((name == "*" /\ tag == Z3.Ast.Tags.op_arith_mul) \/
                     (name == "+" /\ tag == Z3.Ast.Tags.op_arith_add)))
          (ensures D.scoped scope (binary name tag x y) /\
                   get_sort (binary name tag x y) == get_sort x /\
                   v (binary name tag x y) ==
                     (if name = "*" then v x *. v y else v x +. v y)) =
  match binary name tag x y with
  | App f args ->
    assert (args == [x; y]);
    assert (sort_eq (get_sort x) (get_sort x));
    assert (sorts_match [y] [get_sort y]);
    assert (sorts_match args f.domain);
    assert (D.scoped_args scope [y]);
    assert (D.scoped_args scope args);
    assert (D.scoped scope (App f args));
    assert (L.map get_sort ([] <: list expr) == []);
    assert (L.map get_sort [y] == [get_sort y]);
    assert (L.map get_sort args == f.domain);
    assert (A.same_sort f.range []);
    assert (A.same_sort f.range [y]);
    assert (A.same_sort f.range args);
    assert (L.map v [] == []);
    assert (L.map v [y] == [v y]);
    assert (L.map v args == [v x; v y]);
    if name = "*" then (
      assert (A.operation_of f args == Some A.Mul);
      assert (PW.primitive (App f args) v);
      assert (E.numeric_product [v y] == v y);
      assert (PW.calculate A.Mul [v x; v y] == v x *. v y))
    else (
      assert (A.operation_of f args == Some A.Add);
      assert (PW.primitive (App f args) v);
      assert (E.numeric_sum [v y] == v y);
      assert (PW.calculate A.Add [v x; v y] == v x +. v y))
  | _ -> ()

let lemma_zero (scope:list sort) (v:expr -> real) (e:expr)
  : Lemma (requires PW.faithful scope v /\ D.scoped scope e /\ A.numeral e == Some (0, 1))
          (ensures v e == 0.0R) =
  assert (PW.primitive e v)

let lemma_zero_operand (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (reals:RL.carrier base) (scope:list sort)
                       (rho:V.environment base (S.signature s) scope) (e x:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\
                    zero_operand e == Some x)
          (ensures D.scoped scope x /\ A.numeric_sort (get_sort x) /\ get_sort e == bool_sort /\
                   (T.truth_at s bc model other scope rho e <==>
                    RL.numeric_at s bc model other reals scope rho x == 0.0R)) =
  match A.comparison e with
  | Some (r, a, c) ->
    LIN.lemma_comparison s bc model other reals scope rho e a c r;
    LIN.lemma_polynomial_primitive s bc model other reals scope rho c;
    assert (PW.primitive c (RL.numeric_valuation s bc model other reals scope rho))
  | _ -> ()

let lemma_endpoint_declaration (f:func_decl) (a b x y:expr) (conjunction:bool)
  : Lemma (requires endpoints (App f [a; b]) == Some (conjunction, x, y))
          (ensures f.domain == [bool_sort; bool_sort] /\
                   T.classify f == T.Nary (if conjunction then B.And else B.Or)) =
  assert (T.boolean_sorts []);
  assert (T.boolean_sorts [bool_sort]);
  assert (T.boolean_sorts [bool_sort; bool_sort]);
  if conjunction then (
    assert (f.decl_name == "and");
    assert (f.interp == Some Z3.Ast.Tags.op_and))
  else (
    assert (f.decl_name == "or");
    assert (f.interp == Some Z3.Ast.Tags.op_or))

let lemma_endpoints (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (reals:RL.carrier base) (scope:list sort)
                    (rho:V.environment base (S.signature s) scope)
                    (e:expr) (conjunction:bool) (x y:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope e /\
                    endpoints e == Some (conjunction, x, y))
          (ensures D.scoped scope x /\ D.scoped scope y /\
                   A.numeric_sort (get_sort x) /\ A.numeric_sort (get_sort y) /\
                   get_sort e == bool_sort /\
                   (T.truth_at s bc model other scope rho e <==>
                    (if conjunction
                     then RL.numeric_at s bc model other reals scope rho x == 0.0R /\
                          RL.numeric_at s bc model other reals scope rho y == 0.0R
                     else RL.numeric_at s bc model other reals scope rho x == 0.0R \/
                          RL.numeric_at s bc model other reals scope rho y == 0.0R))) =
  match e with
  | App f [a; b] ->
    lemma_endpoint_declaration f a b x y conjunction;
    assert (D.scoped_args scope [a; b]);
    assert (D.scoped_args scope [b]);
    assert (D.scoped scope b);
    lemma_zero_operand s bc model other reals scope rho a x;
    lemma_zero_operand s bc model other reals scope rho b y;
    let op = if conjunction then B.And else B.Or in
    T.lemma_evaluate_core_at s bc model other scope rho f [a; b];
    T.lemma_boolean_arguments_at s bc model other scope rho [a; b] f.domain op;
    let truth = T.truth_at s bc model other scope rho in
    assert (B.geval_args truth op [] == B.neutral op);
    assert (B.geval_args truth op [B.Atom b] == truth b);
    assert (L.map B.Atom ([] <: list expr) == []);
    assert (L.map B.Atom [b] == [B.Atom b]);
    assert (L.map B.Atom [a; b] == [B.Atom a; B.Atom b]);
    assert (B.geval_args truth op [B.Atom a; B.Atom b] == B.combine op (truth a) (truth b));
    T.lemma_truth_boolean s bc (B.combine op (truth a) (truth b))
  | _ -> ()

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (reals:RL.carrier base) (scope:list sort)
                (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires RL.real_laws s bc model other reals /\ D.scoped scope a /\ D.scoped scope b /\
                    check a b)
          (ensures T.evaluate_at s bc model other scope rho a == T.evaluate_at s bc model other scope rho b) =
  let v = RL.numeric_valuation s bc model other reals scope rho in
  let primitive (term:expr)
    : Lemma (D.scoped scope term /\ A.numeric_sort (get_sort term) ==> PW.primitive term v) =
    if D.scoped scope term && A.numeric_sort (get_sort term) then
      LIN.lemma_polynomial_primitive s bc model other reals scope rho term in
  FStar.Classical.forall_intro primitive;
  match A.comparison a, endpoints b with
  | Some (r, e, c), Some (conjunction, x, y) ->
    LIN.lemma_comparison s bc model other reals scope rho a e c r;
    lemma_zero scope v c;
    lemma_endpoints s bc model other reals scope rho b conjunction x y;
    lemma_binary scope v "*" Z3.Ast.Tags.op_arith_mul x x;
    lemma_binary scope v "*" Z3.Ast.Tags.op_arith_mul y y;
    if conjunction then (
      lemma_binary scope v "+" Z3.Ast.Tags.op_arith_add (product x x) (product y y);
      PW.lemma_check scope v e (squares x y);
      SG.lemma_square (v x);
      SG.lemma_square (v y);
      SG.lemma_square_zero (v x);
      SG.lemma_square_zero (v y);
      SG.lemma_sum_zero (v x *. v x) (v y *. v y);
      assert (v e == v x *. v x +. v y *. v y))
    else (
      lemma_binary scope v "*" Z3.Ast.Tags.op_arith_mul x y;
      PW.lemma_check scope v e (product x y);
      SG.lemma_product_zero (v x) (v y));
    T.lemma_boolean_equality_at s bc model other scope rho a b;
    T.lemma_equality_at s bc model other scope rho a b
  | _, _ -> ()
