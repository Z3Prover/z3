module Z3.Arith.Integer.IndexedBitwise

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module N = Z3.Proof.DistinctRewrite
module U = FStar.UInt

let lemma_left_zero w op y =
  assert (FStar.UInt.to_uint_t w 0 == 0);
  if op = 41 then (
    U.logand_commutative #w 0 (U.to_uint_t w y);
    U.logand_lemma_1 #w (U.to_uint_t w y)
  ) else ()

let lemma_right_zero w x =
  assert (FStar.UInt.to_uint_t w 0 == 0);
  U.logand_lemma_1 #w (U.to_uint_t w x)

private let lemma_result (number:expr -> GTot int) (e:expr) (n:int)
  : Lemma (requires model number /\ result e == Some n) (ensures number e == n) =
  match e with
  | App f [a; b] ->
    (match classify f with
     | Some (w, op) ->
       assert (number (App f [a; b]) == value w op (number a) (number b));
       (match N.integer a, N.integer b with
        | Some x, Some y -> ()
        | Some 0, _ -> lemma_left_zero w op (number b)
        | _, Some 0 -> lemma_right_zero w (number a)
        | _ -> ())
     | None -> ())
  | _ -> ()

let lemma_check number a b =
  if Some? (result a) && result a = N.integer b then (
    let Some n = result a in lemma_result number a n
  ) else (
    let Some n = result b in lemma_result number b n
  )

let rec evaluate (e:expr) : GTot int (decreases e) =
  match N.integer e with
  | Some n -> n
  | None ->
    (match e with
     | App f [a; b] ->
       (match classify f with
        | Some (w, op) -> value w op (evaluate a) (evaluate b)
        | None -> 0)
     | _ -> 0)

let lemma_model () =
  let literal (e:expr) (n:int)
    : Lemma (N.integer e == Some n ==> evaluate e == n) =
    if N.integer e = Some n then () in
  let application (f:func_decl) (a b:expr) (w:pos) (op:int)
    : Lemma (classify f == Some (w, op) ==>
      evaluate (App f [a; b]) == value w op (evaluate a) (evaluate b)) =
    if classify f = Some (w, op) then
      assert (N.integer (App f [a; b]) == None) in
  FStar.Classical.forall_intro_2 literal;
  let outer (f:func_decl)
    : Lemma (forall (a b:expr) (w:pos) (op:int).
        classify f == Some (w, op) ==>
        evaluate (App f [a; b]) == value w op (evaluate a) (evaluate b)) =
    FStar.Classical.forall_intro_4 (application f) in
  FStar.Classical.forall_intro outer
