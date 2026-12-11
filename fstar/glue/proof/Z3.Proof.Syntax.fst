module Z3.Proof.Syntax

open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Clause
open Z3.Proof.ClausalSemantics
open Z3.Proof.Observation.Syntax
module LA = Z3.Arith.Linear.Syntax
module GS = Z3.Arith.Linear.GomorySyntax
module FC = Z3.FiniteField.Certificate
module SK = Z3.Quantifier.Skolem
module L = FStar.List.Tot

let rec lemma_arguments_match_cons (r:relation) (xs ys:list expr) (js:list judgment) (j:judgment)
  : Lemma (requires arguments_match r xs ys js)
          (ensures arguments_match r xs ys (j :: js))
          (decreases xs)
  = match xs, ys with
    | x :: rest, y :: remaining -> lemma_arguments_match_cons r rest remaining js j
    | _, _ -> ()

let rec lemma_ordered_arguments_match (r:relation) (xs ys:list expr) (js:list judgment)
  : Lemma (requires ordered_arguments_match r xs ys js)
          (ensures arguments_match r xs ys js)
          (decreases xs)
  = match xs, ys with
    | x :: rest, y :: remaining ->
      if x = y then lemma_ordered_arguments_match r rest remaining js
      else (match js with
            | j :: facts ->
              lemma_ordered_arguments_match r rest remaining facts;
              lemma_arguments_match_cons r rest remaining facts j
            | [] -> ())
    | _, _ -> ()

let lemma_fast_arguments_match (r:relation) (xs ys:list expr) (js:list judgment)
  : Lemma (fast_arguments_match r xs ys js == arguments_match r xs ys js)
  = if ordered_arguments_match r xs ys js then lemma_ordered_arguments_match r xs ys js
