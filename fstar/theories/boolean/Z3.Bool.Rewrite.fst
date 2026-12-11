module Z3.Bool.Rewrite

open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Clause
open FStar.List.Tot
module B = Z3.Bool.TruthTable
module N = Z3.Bool.NormalForm
module C = Z3.Ast.Operators
module Syntax = Z3.Proof.Clause
module BS = Z3.Bool.Syntax

let rec lemma_boolean_domain (args:list expr)
  : Lemma (ensures C.boolean_sorts (boolean_domain args)) (decreases args)
  = match args with
    | [] -> ()
    | _ :: rest -> lemma_boolean_domain rest

(* The connective declarations built here are the canonical `and`/`or`. *)
let lemma_connective_decl (op:connective) (args:list expr)
  : Lemma (ensures (op = Conjunction ==> C.canonical_and (connective_decl op args)) /\
                   (op = Disjunction ==> C.canonical_or (connective_decl op args)))
          [SMTPat (connective_decl op args)]
  = lemma_boolean_domain args

let lemma_connective_app (op:connective) (f:func_decl) (args:list expr)
  : Lemma (requires connective_app op f args)
          (ensures (op = Conjunction ==> C.canonical_and f) /\ (op = Disjunction ==> C.canonical_or f))
          [SMTPat (connective_app op f args)]
  = lemma_boolean_domain args

let lemma_native_bool_op (f:func_decl) (args:list expr)
  : Lemma (match native_bool_op f args with
           | B.BNary B.And -> C.canonical_and f
           | B.BNary B.Or -> C.canonical_or f
           | B.BNot -> C.canonical_not f
           | B.BImplies -> C.canonical_implies f
           | B.BEq -> C.canonical_eq f
           | B.BTrue -> C.canonical_true f
           | B.BFalse -> C.canonical_false f
           | _ -> True)
  = lemma_boolean_domain args
