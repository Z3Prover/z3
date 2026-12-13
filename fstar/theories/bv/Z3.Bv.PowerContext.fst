module Z3.Bv.PowerContext

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module K = Z3.Bv.Bitwise
module N = Z3.Bv.NumericBits
module P = Z3.Bv.PowerOfTwo
module S = Z3.Bv.Slice
module V = Z3.Datatype.Value

private let lemma_matches_width (a b:expr)
  : Lemma (requires matches a b)
          (ensures (match get_sort a with
                   | SortApp (BvSymbol w) [] -> w > 0 /\ w <= 4096 /\ get_sort b == get_sort a
                   | _ -> False))
  =
  match a with App _ [_; _] -> () | _ -> ()

let lemma_width a b =
  if matches a b then lemma_matches_width a b else lemma_matches_width b a

private let lemma_shape (f:func_decl) (a b c d:expr) (w:pos) (op:K.operation)
  : Lemma (requires D.scoped [] (App f [a; b]) /\ K.classify f [a; b] == Some (w, op) /\
                    D.scoped [] c /\ D.scoped [] d /\ get_sort c == get_sort a /\ get_sort d == get_sort b)
          (ensures D.scoped [] (App f [c; d]) /\ K.classify f [c; d] == Some (w, op) /\
                   get_sort (App f [a; b]) == B.bv_sort w /\ get_sort (App f [c; d]) == B.bv_sort w)
  =
  V.lemma_sort_eq (get_sort c) (B.bv_sort w);
  V.lemma_sort_eq (get_sort d) (B.bv_sort w)

private let lemma_bit (number:expr -> GTot int) (f:func_decl)
                      (a b c d:expr) (w:pos) (op:K.operation) (k:nat{k < w})
  : Lemma (requires K.model number /\ D.scoped [] (App f [a; b]) /\ D.scoped [] (App f [c; d]) /\
                    K.classify f [a; b] == Some (w, op) /\ K.classify f [c; d] == Some (w, op) /\
                    number a == number c /\ number b == number d)
          (ensures K.bit (number (App f [a; b])) k == K.bit (number (App f [c; d])) k)
  =
  K.lemma_classified number K.OpaqueAtoms f [a; b] w op k;
  K.lemma_classified number K.OpaqueAtoms f [c; d] w op k;
  assert (K.bits number k [b] == K.bits number k [d]);
  assert (K.bits number k [a; b] == K.bits number k [c; d])

private let lemma_congruence (number:expr -> GTot int) (f:func_decl)
                            (a b c d:expr) (w:pos) (op:K.operation)
  : Lemma (requires K.model number /\ D.scoped [] (App f [a; b]) /\
                    K.classify f [a; b] == Some (w, op) /\
                    D.scoped [] c /\ D.scoped [] d /\ get_sort c == get_sort a /\ get_sort d == get_sort b /\
                    number a == number c /\ number b == number d)
          (ensures D.scoped [] (App f [c; d]) /\ get_sort (App f [a; b]) == get_sort (App f [c; d]) /\
                   number (App f [a; b]) == number (App f [c; d]))
  =
  lemma_shape f a b c d w op;
  let at (k:nat)
    : Lemma (k < w ==> K.bit (number (App f [a; b])) k == K.bit (number (App f [c; d])) k)
    = if k < w then lemma_bit number f a b c d w op k in
  FStar.Classical.forall_intro at;
  N.lemma_equal_numbers w (number (App f [a; b])) (number (App f [c; d]))

private let lemma_rewrite (number:expr -> GTot int) (truth:expr -> GTot bool) (e result:expr)
  : Lemma (requires P.model number truth /\ K.model number /\ D.scoped [] e /\ rewrite e == Some result)
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\ number e == number result)
  =
  match e with
  | App f [a; b] ->
    (match K.classify f [a; b] with
     | Some (w, op) ->
       (match P.rewrite a with
        | Some c ->
          P.lemma_rewrite number truth a c;
          lemma_congruence number f a b c b w op
        | None ->
          (match P.rewrite b with
           | Some c ->
             P.lemma_rewrite number truth b c;
             lemma_congruence number f a b a c w op
           | None -> ()))
     | None -> ())
  | _ -> ()

private let lemma_matches (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires P.model number truth /\ S.model number /\
                    BV.choice_model number truth /\ S.guard_model number truth /\
                    D.scoped [] a /\ matches a b)
          (ensures get_sort a == get_sort b /\ number a == number b)
  =
  match rewrite a with
  | Some c ->
    lemma_rewrite number truth a c;
    S.lemma_check number truth c b
  | None -> ()

let lemma_check number truth a b =
  if matches a b then lemma_matches number truth a b else lemma_matches number truth b a
