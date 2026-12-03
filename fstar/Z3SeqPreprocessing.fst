module Z3SeqPreprocessing

module M = FStar.Math.Lemmas

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

(* PR #11950: a semantic model of the changed arithmetic normalization and
   optional inversion, not an extraction or verification of the C++ runtime.
   A rational coefficient is covered by clearing positive denominators.
   Regex inversion relies on the unchanged searcher's certified-witness
   contract; its derivative/cofactor engine is outside this module's scope. *)

type comparison = | Eq | Ne | Le | Ge | Lt | Gt

let compare (op:comparison) (x y:int) : bool =
  match op with
  | Eq -> x = y
  | Ne -> x <> y
  | Le -> x <= y
  | Ge -> x >= y
  | Lt -> x < y
  | Gt -> x > y

let reverse (op:comparison) : comparison =
  match op with
  | Le -> Ge | Ge -> Le | Lt -> Gt | Gt -> Lt | _ -> op

let floor (n:int) (d:pos) : int = n / d
let ceil (n:int) (d:pos) : int = -((-n) / d)

let threshold (op:comparison) (n:int) (d:pos) : option int =
  match op with
  | Le | Gt -> Some (floor n d)
  | Lt | Ge -> Some (ceil n d)
  | Eq | Ne -> if n % d = 0 then Some (floor n d) else None

let normalize (op:comparison) (coefficient constant:int)
  : option (comparison & int) =
  if coefficient = 0 then None
  else
    let negative = coefficient < 0 in
    let op = if negative then reverse op else op in
    let numerator = if negative then constant else -constant in
    let denominator = if negative then -coefficient else coefficient in
    match threshold op numerator denominator with
    | None -> None
    | Some bound -> Some (op, bound)

let floor_order (n:int) (d:pos) (x:int)
  : Lemma ((d*x <= n <==> x <= floor n d) /\
           (d*x > n <==> x > floor n d)) =
  M.euclidean_div_axiom n d;
  let q = n / d in
  if x <= q then M.lemma_mult_le_left d x q
  else M.lemma_mult_le_left d (q+1) x

let ceil_order (n:int) (d:pos) (x:int)
  : Lemma ((d*x >= n <==> x >= ceil n d) /\
           (d*x < n <==> x < ceil n d)) =
  floor_order (-n) d (-x)

let exact_order (n:int) (d:pos) (x:int)
  : Lemma (requires n % d = 0)
          (ensures (d*x = n <==> x = floor n d)) =
  M.lemma_div_mod n d;
  let q = n / d in
  if x < q then M.lemma_mult_lt_left d x q
  else if x > q then M.lemma_mult_lt_left d q x

let threshold_sound (op:comparison) (n:int) (d:pos) (x:int)
  : Lemma (match threshold op n d with
           | None -> True
           | Some bound -> compare op (d*x) n == compare op x bound) =
  match op with
  | Le | Gt -> floor_order n d x
  | Lt | Ge -> ceil_order n d x
  | Eq | Ne -> if n % d = 0 then exact_order n d x

let signed_affine (op:comparison) (c:int{c <> 0}) (k x:int)
  : Lemma (compare op (c*x+k) 0 ==
    compare (if c < 0 then reverse op else op)
      ((if c < 0 then -c else c)*x) (if c < 0 then k else -k)) =
  match op with Eq | Ne | Le | Ge | Lt | Gt -> ()

let normalization_sound (op:comparison) (c k x:int)
  : Lemma (match normalize op c k with
           | None -> True
           | Some (op', bound) ->
             compare op (c*x+k) 0 == compare op' x bound) =
  if c <> 0 then begin
    signed_affine op c k x;
    threshold_sound (if c < 0 then reverse op else op)
      (if c < 0 then k else -k) (if c < 0 then -c else c) x
  end

let rewritten_comparison (op:comparison) (c k x:int) : bool =
  match normalize op c k with
  | None -> compare op (c*x+k) 0
  | Some (op', bound) -> compare op' x bound

let arithmetic_rewrite_equivalent (op:comparison) (c k x:int)
  : Lemma (rewritten_comparison op c k x == compare op (c*x+k) 0) =
  normalization_sound op c k x

type rational = { numerator:int; denominator:pos }

(* sign(a*x+b), with a=p/q, b=r/s, is sign(p*s*x+r*q),
   since q*s is positive. The resulting bound is exactly -b/a. *)
let normalize_rational (op:comparison) (a b:rational)
  : option (comparison & int) =
  normalize op (a.numerator*b.denominator) (b.numerator*a.denominator)

let rational_normalization_sound (op:comparison) (a b:rational) (x:int)
  : Lemma (match normalize_rational op a b with
           | None -> True
           | Some (op', bound) ->
             compare op (a.numerator*b.denominator*x + b.numerator*a.denominator) 0
             == compare op' x bound) =
  normalization_sound op (a.numerator*b.denominator) (b.numerator*a.denominator) x

(* Instantiating x with either integer branch proves the ITE recursion;
   unsupported branches keep the original comparison rather than disappearing. *)
let ite_normalization_sound (op:comparison) (c k:int) (condition:bool) (yes no:int)
  : Lemma (match normalize op c k with
           | None -> True
           | Some (op', bound) ->
             compare op (c*(if condition then yes else no)+k) 0 ==
             (if condition then compare op' yes bound else compare op' no bound)) =
  normalization_sound op c k (if condition then yes else no)

let old_normalize (op:comparison) (c k:int) : option (comparison & int) =
  if c = -1 then Some (reverse op, k)
  else if c = 1 then Some (op, -k)
  else None

let old_normalization_sound (op:comparison) (c k x:int)
  : Lemma (match old_normalize op c k with
           | None -> True
           | Some (op', bound) -> compare op (c*x+k) 0 == compare op' x bound) =
  if c = -1 || c = 1 then signed_affine op c k x

let old_rewritten_comparison (op:comparison) (c k x:int) : bool =
  match old_normalize op c k with
  | None -> compare op (c*x+k) 0
  | Some (op', bound) -> compare op' x bound

let old_rewrite_equivalent (op:comparison) (c k x:int)
  : Lemma (old_rewritten_comparison op c k x == compare op (c*x+k) 0) =
  old_normalization_sound op c k x

let scaled_optimization_was_missing ()
  : Lemma (old_normalize Le 8 (-9) == None /\
           normalize Le 8 (-9) == Some (Le, 1) /\
           normalize Le (-8) 9 == Some (Ge, 2) /\
           normalize Eq 8 (-9) == None /\ normalize Ne 8 (-9) == None) = ()

(* These refute incorrect rounding rules, NOT the old conservative code. *)
let floor_is_wrong_for_strict_less ()
  : Lemma (compare Lt (8*1) 9 /\ not (compare Lt 1 (floor 9 8))) = ()

let floor_is_wrong_for_negative_coefficient ()
  : Lemma (not (compare Le ((-8)*1+9) 0) /\ compare Ge 1 (floor 9 8)) = ()

type word = list nat
type language = word -> Tot bool
type certified (p:language) = w:word{p w}

let reconstructed (inside outside:word) (b:bool) : word =
  if b then inside else outside

let inversion_sound (p:language) (inside:certified p)
    (outside:word{not (p outside)}) (b:bool)
  : Lemma (p (reconstructed inside outside b) == b) = ()

let inversion_equisatisfiable (p:language) (inside:certified p)
    (outside:word{not (p outside)}) (context:bool -> Tot bool)
  : Lemma ((exists w. context (p w)) <==> (context true \/ context false)) =
  inversion_sound p inside outside true;
  inversion_sound p inside outside false;
  assert (context (p inside) == context true);
  assert (context (p outside) == context false)

let optional_rewrite (p:language) (inside:option (certified p))
    (outside:option (certified (fun w -> not (p w)))) (original:word) (b:bool)
  : bool =
  match inside, outside with Some _, Some _ -> b | _ -> p original

let optional_model (p:language) (inside:option (certified p))
    (outside:option (certified (fun w -> not (p w)))) (original:word) (b:bool)
  : word =
  match inside, outside with
  | Some yes, Some no -> reconstructed yes no b
  | _ -> original

let optional_inversion_sound (p:language) (inside:option (certified p))
    (outside:option (certified (fun w -> not (p w)))) (original:word) (b:bool)
  : Lemma (p (optional_model p inside outside original b) ==
             optional_rewrite p inside outside original b) =
  match inside, outside with
  | Some yes, Some no -> inversion_sound p yes no b
  | _ -> ()

type search_outcome = | Found : nat -> search_outcome | Inconclusive : search_outcome

(* Derivative-chain model for the singleton regex {a^length}: root plus
   one state per character, with the budget checked before nullability. *)
let rec literal_search (budget length:nat) : Tot search_outcome (decreases budget) =
  if budget = 0 then Inconclusive
  else if length = 0 then Found 0
  else match literal_search (budget-1) (length-1) with
       | Found n -> Found (n+1)
       | Inconclusive -> Inconclusive

let rec literal_search_exact (budget length:nat)
  : Lemma (ensures literal_search budget length ==
                   (if length < budget then Found length else Inconclusive))
          (decreases budget) =
  if budget > 0 && length > 0 then literal_search_exact (budget-1) (length-1)

(* A resource-policy counterexample, not a SAT/UNSAT countermodel:
   the old 16384-state search can spend 65 states on optional elimination. *)
let prechange_budget_counterexample ()
  : Lemma (literal_search 16384 64 == Found 64 /\
           literal_search 64 64 == Inconclusive /\ 64+1 > 64) =
  literal_search_exact 16384 64;
  literal_search_exact 64 64
