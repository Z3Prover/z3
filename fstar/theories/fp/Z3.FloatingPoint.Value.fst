module Z3.FloatingPoint.Value

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let lemma_neg_twice (x:value) : Lemma (neg (neg x) == x) =
  match x with NaN -> () | Zero _ -> () | Infinity _ -> () | Finite _ _ _ -> ()

let lemma_absolute_twice (x:value) : Lemma (absolute (absolute x) == absolute x) =
  match x with NaN -> () | Zero _ -> () | Infinity _ -> () | Finite _ _ _ -> ()

let lemma_less_self (x:value) : Lemma (less x x == false) =
  match x with NaN -> () | Zero _ -> () | Infinity _ -> () | Finite _ _ _ -> ()

let lemma_nan_comparison (op:nat) (x:value)
  : Lemma (comparison op NaN x == false /\ comparison op x NaN == false) =
  ()
