module Z3.Seq.FoldSummaryLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics

let rec lemma_empty_right (s:list int)
  : Lemma (Q.concat s [] == s) =
  match s with [] -> () | _::rest -> lemma_empty_right rest

let rec lemma_assoc (s t u:list int)
  : Lemma (Q.concat (Q.concat s t) u == Q.concat s (Q.concat t u)) =
  match s with [] -> () | _::rest -> lemma_assoc rest t u

let rec lemma_append_map (f:list int -> int -> list int) (g:int -> int)
    (init s:list int)
    (law:(acc:list int -> x:int -> Lemma (f acc x == Q.concat acc [g x])))
  : Lemma (ensures Q.fold_left f init s == Q.concat init (Q.map g s))
          (decreases s) =
  match s with
  | [] -> lemma_empty_right init
  | x::rest ->
    law init x;
    lemma_append_map f g (f init x) rest law;
    lemma_assoc init [g x] (Q.map g rest)

let rec lemma_map_identity (g:int -> int) (s:list int)
    (law:(x:int -> Lemma (g x == x)))
  : Lemma (ensures Q.map g s == s)
          (decreases s) =
  match s with [] -> () | x::rest -> law x; lemma_map_identity g rest law

let rec lemma_add_constant (f:int -> int -> int) (c init:int) (s:list int)
    (law:(acc:int -> x:int -> Lemma (f acc x == acc + c)))
  : Lemma (ensures Q.fold_left f init s == init + Q.len s * c)
          (decreases s) =
  match s with [] -> () | x::rest -> law init x; lemma_add_constant f c (f init x) rest law

let rec triangular (n:nat) : Tot int (decreases n) =
  if n = 0 then 0 else triangular (n - 1) + n - 1

let rec lemma_twice_triangular (n:nat)
  : Lemma (2 * triangular n == n * (n - 1)) (decreases n) =
  if n > 0 then lemma_twice_triangular (n - 1)

let lemma_triangular (n:nat)
  : Lemma (triangular n == (n * (n - 1)) / 2) =
  lemma_twice_triangular n

let rec lemma_index_sum (f:int -> int -> int -> int) (k init:int) (s:list int)
    (law:(i:int -> acc:int -> x:int -> Lemma (f i acc x == acc + i)))
  : Lemma (ensures Q.fold_lefti f k init s ==
            init + Q.len s * k + triangular (Q.len s)) (decreases s) =
  match s with
  | [] -> ()
  | x::rest -> law k init x; lemma_index_sum f (k + 1) (f k init x) rest law

let lemma_add_indices (f:int -> int -> int -> int) (k init:int) (s:list int)
    (law:(i:int -> acc:int -> x:int -> Lemma (f i acc x == acc + i)))
  : Lemma (ensures Q.fold_lefti f k init s ==
            init + Q.len s * k + (Q.len s * (Q.len s - 1)) / 2) =
  lemma_index_sum f k init s law;
  lemma_triangular (Q.len s)

let rec lemma_conjunction (f:bool -> int -> bool) (p init:bool) (s:list int)
    (law:(acc:bool -> x:int -> Lemma (f acc x == (acc && p))))
  : Lemma (ensures Q.fold_left f init s == (if s = [] then init else init && p))
          (decreases s) =
  match s with [] -> () | x::rest -> law init x; lemma_conjunction f p (f init x) rest law
