module Z3.Proof.Distinct

(* Native declarations use Z3.Ast.Tags' namespace, not the older
   basic-family decl_kind_of numbering in Z3.Bool.Semantics. *)
open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Clause
open Z3.Bool.Rewrite
open FStar.List.Tot
module L = FStar.List.Tot
module Values = Z3.Bool.Semantics

#push-options "--fuel 3 --ifuel 1 --z3rlimit 10"
let lemma_boolean_pigeonhole (xs:list bool)
  : Lemma (requires L.length xs > 2)
          (ensures not (Values.all_distinct xs)) =
  match xs with
  | a :: b :: c :: _ ->
    Z3.Bool.Rewriter.distinct3_bool_false a b c
  | _ -> ()

private let compress (pivot x:int) : int =
  if x < pivot then x else x - 1

private let lemma_compress_injective (pivot x y:int)
  : Lemma (requires x <> pivot /\ y <> pivot)
          (ensures (compress pivot x = compress pivot y) == (x = y)) = ()

private let rec lemma_compress_from (pivot x:int) (xs:list int)
  : Lemma (requires x <> pivot /\ Values.all_distinct_from pivot xs /\
                    Values.all_distinct_from x xs)
          (ensures Values.all_distinct_from (compress pivot x) (L.map (compress pivot) xs))
          (decreases xs) =
  match xs with
  | [] -> ()
  | y :: rest ->
    lemma_compress_injective pivot x y;
    lemma_compress_from pivot x rest

private let rec lemma_compress (bound:pos) (pivot:int) (xs:list int)
  : Lemma (requires 0 <= pivot /\ pivot < bound /\
                    Values.all_distinct_from pivot xs /\ Values.all_distinct xs /\
                    L.for_all (fun x -> 0 <= x && x < bound) xs)
          (ensures Values.all_distinct (L.map (compress pivot) xs) /\
                   L.for_all (fun x -> 0 <= x && x < bound - 1) (L.map (compress pivot) xs) /\
                   L.length (L.map (compress pivot) xs) == L.length xs)
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_compress_from pivot x rest;
    lemma_compress bound pivot rest

let rec lemma_bounded_distinct (bound:nat) (xs:list int)
  : Lemma (requires Values.all_distinct xs /\
                    L.for_all (fun x -> 0 <= x && x < bound) xs)
          (ensures L.length xs <= bound)
          (decreases L.length xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_compress bound x rest;
    lemma_bounded_distinct (bound - 1) (L.map (compress x) rest)
#pop-options

let rec lemma_sorts_match_length (args:list expr) (dom:list sort)
  : Lemma (requires sorts_match args dom)
          (ensures L.length args == L.length dom)
          (decreases args) =
  match args, dom with
  | _ :: args', _ :: dom' -> lemma_sorts_match_length args' dom'
  | [], [] -> ()
  | _, _ -> FStar.Pervasives.false_elim ()

let lemma_expanded_sort (args:list expr) : Lemma (get_sort (expanded args) == bool_sort) =
  match args with [] | [_] | [_; _] -> () | _ -> ()
