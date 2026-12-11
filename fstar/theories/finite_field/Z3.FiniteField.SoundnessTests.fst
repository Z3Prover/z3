(* Focused regressions for the sort-indexed PAC replay checker.  These use
   the producer's unit-ideal certificate at large and composite moduli, plus
   representative mutations of the existing replay gates. *)
module Z3.FiniteField.SoundnessTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Clause
module FF = Z3.FiniteField.Soundness
module V = Z3.Datatype.Value
module IX = Z3.Proof.Index
module A = Z3.Array.Syntax
module C = Z3.Ast.Operators
module D = Z3.Ast.Scope
module FE = FStar.FunctionalExtensionality
module L = FStar.List.Tot
module M = FStar.Math.Lemmas

let num (p n:int) : expr =
  App { decl_name = "ff"; domain = []; range = FF.ff_sort p;
        interp = Some FF.op_ff_num; int_params = [p; n] } []

let const (p:int) (name:string) : expr =
  App { decl_name = name; domain = []; range = FF.ff_sort p;
        interp = None; int_params = [] } []

let field (p:int) (name:string) (tag:decl_kind) (args:list expr) : expr =
  App { decl_name = name; domain = FF.repeat_sort p (L.length args);
        range = FF.ff_sort p; interp = Some tag; int_params = [p] } args

let add (p:int) (args:list expr) : expr = field p "ff.add" FF.op_ff_add args
let mul (p:int) (args:list expr) : expr = field p "ff.mul" FF.op_ff_mul args
let eq (a b:expr) : expr = mk_eq_expr a b

let disj (args:list expr) : expr =
  App { decl_name = "or"; domain = L.map (fun _ -> bool_sort) args;
        range = bool_sort; interp = Some op_or; int_params = [] } args

let premise0 (p:int) : expr =
  eq (mul p [const p "x"; const p "y"]) (num p 1)

let premise1 (p:int) : expr =
  eq (mul p [const p "x"; add p [num p 1; const p "y"]])
     (add p [num p 2; const p "x"])

let clause (p:int) : expr =
  disj [mk_not_expr (premise0 p); mk_not_expr (premise1 p)]

let later_nodes (m:expr) : list FF.pac_node = [
  FF.PacInput 5; FF.PacInput 3; FF.PacMul 2 m [];
  FF.PacAdd 1 3; FF.PacAdd 0 4; FF.PacInput 2; FF.PacMul 6 m [1];
  FF.PacAdd 5 7; FF.PacInput 1; FF.PacInput 0; FF.PacMul 10 m [];
  FF.PacAdd 9 11; FF.PacMul 12 m []; FF.PacAdd 8 13; FF.PacMul 14 m []
]

let nodes (p:int) (m:expr) : list FF.pac_node =
  FF.PacInput 4 :: later_nodes m

let certificate (p:int) : FF.certificate = {
  pac_premises = [premise0 p; premise1 p];
  pac_nodes = nodes p (num p (p - 1));
  pac_root = 15;
  pac_support = [0; 1];
}

let p31 : int = 2147483647
let p127 : int = 170141183460469231731687303715884105727

let test_accepted_unit_ideal_certificates () : Lemma (
  FF.check (certificate p31) (clause p31) /\
  FF.check (certificate p127) (clause p127) /\
  FF.check (certificate 4) (clause 4)) =
  assert_norm (
    FF.check (certificate p31) (clause p31) /\
    FF.check (certificate p127) (clause p127) /\
    FF.check (certificate 4) (clause 4))

let with_nodes (c:FF.certificate) (ns:list FF.pac_node) : FF.certificate =
  { c with pac_nodes = ns }

let with_support (c:FF.certificate) (support:list int) : FF.certificate =
  { c with pac_support = support }

let with_root (c:FF.certificate) (root:int) : FF.certificate =
  { c with pac_root = root }

let test_replay_gate_mutations () : Lemma (
  not (FF.check (with_nodes (certificate p31)
            (nodes p31 (num p31 2))) (clause p31)) /\
  not (FF.check (with_support (certificate p31) [0]) (clause p31)) /\
  not (FF.check (with_support (certificate p31) [1; 0]) (clause p31)) /\
  not (FF.check (with_root (certificate p31) 14) (clause p31)) /\
  not (FF.check (with_root (certificate p31) 16) (clause p31)) /\
  not (FF.check (with_nodes (certificate p31)
            [FF.PacInput 4; FF.PacAdd 0 2]) (clause p31))) =
  assert_norm (
    not (FF.check (with_nodes (certificate p31)
              (nodes p31 (num p31 2))) (clause p31)) /\
    not (FF.check (with_support (certificate p31) [0]) (clause p31)) /\
    not (FF.check (with_support (certificate p31) [1; 0]) (clause p31)) /\
    not (FF.check (with_root (certificate p31) 14) (clause p31)) /\
    not (FF.check (with_root (certificate p31) 16) (clause p31)) /\
    not (FF.check (with_nodes (certificate p31)
              [FF.PacInput 4; FF.PacAdd 0 2]) (clause p31)))

let square (p:int) : expr =
  eq (num p 0) (mul p [const p "x"; const p "x"])

let nonzero (p:int) : expr =
  mk_not_expr (eq (const p "x") (num p 0))

let inverse_witness_certificate (p:int) : FF.certificate = {
  pac_premises = [square p; nonzero p];
  pac_nodes = [
    FF.PacInput 0; FF.PacInput 1; FF.PacAdd 0 1; FF.PacMul 2 (num p (p - 1)) [];
    FF.PacMul 3 (num p 1) [2]; FF.PacInput 2; FF.PacMul 5 (num p 1) [0];
    FF.PacMul 6 (num p (p - 1)) []; FF.PacAdd 4 7; FF.PacMul 8 (num p 1) [2];
    FF.PacInput 2; FF.PacMul 10 (num p (p - 1)) []; FF.PacAdd 9 11
  ];
  pac_root = 12;
  pac_support = [0; 1];
}

let inverse_witness_clause (p:int) : expr =
  disj [mk_not_expr (square p); eq (const p "x") (num p 0)]

let test_negative_premise_witness_remains_unsupported () : Lemma (
  not (FF.check (inverse_witness_certificate p31) (inverse_witness_clause p31)) /\
  not (FF.check (inverse_witness_certificate 4) (inverse_witness_clause 4))) =
  assert_norm (
    not (FF.check (inverse_witness_certificate p31) (inverse_witness_clause p31)) /\
    not (FF.check (inverse_witness_certificate 4) (inverse_witness_clause 4)))

let test_original_limits () : Lemma (
  FF.max_premises == 4096 /\ FF.max_variables == 4096 /\
  FF.max_equations == 8192 /\ FF.max_nodes == 100000 /\
  FF.max_poly_size == 16384 /\ FF.max_work == 4000000) =
  assert_norm (
    FF.max_premises == 4096 /\ FF.max_variables == 4096 /\
    FF.max_equations == 8192 /\ FF.max_nodes == 100000 /\
    FF.max_poly_size == 16384 /\ FF.max_work == 4000000)

let malformed_add_decl (p:int) : func_decl =
  { decl_name = "ff.add"; domain = [FF.ff_sort p; FF.ff_sort p];
    range = FF.ff_sort p; interp = Some FF.op_ff_add; int_params = [p] }

let malformed_add_arity (p:int) (x:expr) : expr =
  App (malformed_add_decl p) [x]

let ite (c t u:expr) : expr =
  App (A.term_ite_decl (get_sort t)) [c; t; u]

let and2 (x y:expr) : expr =
  App (and_decl [x; y]) [x; y]

let test_rewrite_acceptance_composite_modulus () : Lemma (
  FF.term_equivalent
    (add 4 [const 4 "x"; num 4 0]) (const 4 "x") /\
  FF.eq_truth_equivalent
    (eq (add 4 [const 4 "x"; num 4 1]) (const 4 "x")) false_expr /\
  FF.eq_eq_equivalent
    (eq (const 4 "x") (num 4 0))
    (eq (mul 4 [num 4 3; const 4 "x"]) (num 4 0))) =
  assert_norm (
    FF.term_equivalent
      (add 4 [const 4 "x"; num 4 0]) (const 4 "x") /\
    FF.eq_truth_equivalent
      (eq (add 4 [const 4 "x"; num 4 1]) (const 4 "x")) false_expr /\
    FF.eq_eq_equivalent
      (eq (const 4 "x") (num 4 0))
      (eq (mul 4 [num 4 3; const 4 "x"]) (num 4 0)))

let test_conditional_rewrite_gate () : Lemma (
  FF.ite_eq_equivalent
    (eq (ite (eq (const 4 "x") (num 4 0)) (num 4 1) (num 4 0))
        (num 4 0))
    (and2 (eq (num 4 0) (num 4 0))
          (mk_not_expr (eq (const 4 "x") (num 4 0))))) =
  assert_norm (
    FF.ite_eq_equivalent
      (eq (ite (eq (const 4 "x") (num 4 0)) (num 4 1) (num 4 0))
          (num 4 0))
      (and2 (eq (num 4 0) (num 4 0))
            (mk_not_expr (eq (const 4 "x") (num 4 0)))))

let test_exhaustive_clause_regressions () : Lemma (
  FF.exhaustive_clause
    (disj [eq (add 4 [const 4 "x"; num 4 0]) (const 4 "x");
           mk_not_expr (eq (add 4 [const 4 "x"; num 4 0]) (const 4 "x"))]) /\
  not (FF.exhaustive_clause
         (eq (num 1 0) (num 1 0))) /\
  not (FF.exhaustive_clause (Var 0 bool_sort)) /\
  FF.max_assignments == 4096 /\
  FF.within_budget 2 12 1 /\ not (FF.within_budget 2 13 1)) =
  assert_norm (FF.exhaustive_clause
    (disj [eq (add 4 [const 4 "x"; num 4 0]) (const 4 "x");
           mk_not_expr (eq (add 4 [const 4 "x"; num 4 0]) (const 4 "x"))]));
  assert_norm (not (FF.exhaustive_clause (eq (num 1 0) (num 1 0))));
  assert_norm (not (FF.exhaustive_clause (Var 0 bool_sort)));
  assert_norm (FF.max_assignments == 4096);
  assert_norm (FF.within_budget 2 12 1);
  assert_norm (not (FF.within_budget 2 13 1))

let test_operation_gate_rejects_malformed_arity () : Lemma (
  FF.operation_at (malformed_add_decl 4) [const 4 "x"] == None) =
  assert_norm (
    FF.operation_at (malformed_add_decl 4) [const 4 "x"] == None)

let test_visit_rejects_non_application () : Lemma (
  FF.visit p31 FF.empty_encoding (Var 0 (FF.ff_sort p31)) == None) =
  assert_norm (FF.visit p31 FF.empty_encoding (Var 0 (FF.ff_sort p31)) == None)
