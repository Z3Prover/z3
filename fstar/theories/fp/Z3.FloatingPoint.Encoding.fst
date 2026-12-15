module Z3.FloatingPoint.Encoding

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let lemma_candidate (e p:int) (q:rational) (exponent:nat)
  : Lemma (match candidate e p q exponent with
           | Some value -> ratio e p value == Some q
           | None -> True) =
  ()

let rec lemma_search (fuel:nat) (e p:int) (q:rational) (exponent:nat)
  : Lemma (match exact_search fuel e p q exponent with
           | Some value -> ratio e p value == Some q
           | None -> True)
    (decreases fuel) =
  if fuel <> 0 then (
    lemma_candidate e p q exponent;
    match candidate e p q exponent with
    | Some _ -> ()
    | None -> lemma_search (fuel - 1) e p q (exponent + 1))

let lemma_exact (e p:int) (q:rational)
  : Lemma (match exact e p q with
           | Some value -> ratio e p value == Some q
           | None -> True) =
  if format e p && q <> (0, 1) then
    lemma_search (pow2 e - 1) e p q 0
