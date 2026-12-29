module Z3.Proof.BasicRewrite

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module R = Z3.Proof.Clause
module Distinct = Z3.Proof.Distinct
module Values = Z3.Bool.Semantics
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10"

private let rec lemma_domain_values_range (rank:expr -> GTot int) (truth:expr -> GTot bool)
                                        (s:sort) (size:nat) (args:list expr)
  : Lemma (requires finite_domain_model rank truth /\ finite_domain_size s == Some size /\
                    D.scoped_args [] args /\ distinct_arguments s args)
          (ensures L.length (domain_values rank args) == L.length args /\
                   L.for_all (fun x -> 0 <= x && x < size) (domain_values rank args))
          (decreases args) =
  match args with
  | [] -> ()
  | x :: rest ->
    V.lemma_sort_eq (get_sort x) s;
    lemma_domain_values_range rank truth s size rest

let lemma_distinct_rewrite (rank:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires finite_domain_model rank truth /\ D.scoped [] e /\
                    distinct_rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == bool_sort /\
                   get_sort result == bool_sort /\ truth e == truth result) =
  match e with
  | App _ args ->
    let s, _ = Some?.v (distinct_parts e) in
    let size = Some?.v (finite_domain_size s) in
    assert (distinct_parts e == Some (s, args));
    assert (D.scoped_args [] args /\ distinct_arguments s args);
    lemma_domain_values_range rank truth s size args;
    assert (truth e == Values.all_distinct (domain_values rank args));
    if L.length args <= 1 then (match args with [] | [_] -> () | _ -> ())
    else if Values.all_distinct (domain_values rank args) then
      Distinct.lemma_bounded_distinct size (domain_values rank args)
  | _ -> ()

let lemma_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (rank:expr -> GTot int) (e result:expr)
  : Lemma (requires D.scoped [] e /\ rewrite e == Some result /\
                    finite_domain_model rank (T.truth s bc eq other))
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\
                   T.evaluate s bc eq other e == T.evaluate s bc eq other result) =
  if Some? (distinct_rewrite e) then (
    lemma_distinct_rewrite rank (T.truth s bc eq other) e result;
    T.lemma_boolean_equality s bc eq other e result;
    T.lemma_equality s bc eq other e result)
  else if Some? (equality_rewrite e) then (
    match e with
    | App _ [a; b] ->
      T.lemma_equality s bc eq other a b;
      T.lemma_boolean_equality s bc eq other e result;
      T.lemma_equality s bc eq other e result
    | _ -> ())
  else (match e with
    | App f [c; a; b] ->
      T.lemma_choice_at s bc eq other [] (T.empty_environment (S.signature s)) f c a b
    | _ -> ())

let lemma_check (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (rank:expr -> GTot int) (a b:expr)
  : Lemma (requires check a b /\ finite_domain_model rank (T.truth s bc eq other))
          (ensures T.evaluate s bc eq other a == T.evaluate s bc eq other b) =
  if rewrite a = Some b then lemma_rewrite s bc eq other rank a b
  else lemma_rewrite s bc eq other rank b a
