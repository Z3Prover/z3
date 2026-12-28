module Z3.Native.Proof
open FStar.All
open FStar.List.Tot

open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Syntax
open Z3.Proof.Index
module N = Z3.Native.Api
module P = Z3.Document.Syntax
module L = FStar.List.Tot
module C = Z3.Arith.Linear.Certificate
module IL = Z3.Arith.Integer.Lattice
module BV = Z3.Bv.Syntax
module FF = Z3.FiniteField.Tags
module FP = Z3.FiniteField.Certificate
module DT = Z3.Datatype.Syntax
module CP = Z3.Proof.ClauseSoundness
module R = Z3.Proof.Clause

let rec lemma_parameter_expressions_acc (ps:list N.parameter_view) (acc:list N.ast)
  : Lemma (ensures parameter_expressions_acc ps acc ==
                   L.append (L.rev acc) (parameter_expressions_spec ps))
          (decreases ps) =
  match ps with
  | [] -> L.append_l_nil (L.rev acc)
  | N.ParameterExpression e :: rest ->
    lemma_parameter_expressions_acc rest (e :: acc);
    Z3.Util.List.lemma_rev_cons e acc;
    L.append_assoc (L.rev acc) [e] (parameter_expressions_spec rest)
  | _ :: rest -> lemma_parameter_expressions_acc rest acc

let lemma_parameter_expressions (ps:list N.parameter_view)
  : Lemma (parameter_expressions ps == parameter_expressions_spec ps)
          [SMTPat (parameter_expressions ps)] =
  lemma_parameter_expressions_acc ps []

(* The raw parameter of one native parameter. An expression parameter must have
   been marshaled: [cached_expression] fails otherwise. *)
