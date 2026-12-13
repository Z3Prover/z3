module Z3.Bool.Conjunction

open FStar.List.Tot
module Q = Z3.Bool.TruthTable
module L = FStar.List.Tot

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10"

private let rec lemma_append (#a:eqtype) (rho:a -> GTot bool) (xs ys:list (Q.formula a))
  : Lemma (Q.geval_args rho Q.And (xs @ ys) ==
           (Q.geval_args rho Q.And xs && Q.geval_args rho Q.And ys))
          (decreases xs) =
  match xs with [] -> () | _ :: rest -> lemma_append rho rest ys

private let rec lemma_conjuncts (#a:eqtype) (rho:a -> GTot bool) (p:Q.formula a)
  : Lemma (Q.geval rho p == Q.geval_args rho Q.And (conjuncts p))
          (decreases p) =
  match p with Q.Nary Q.And args -> lemma_conjuncts_args rho args | _ -> ()

and lemma_conjuncts_args (#a:eqtype) (rho:a -> GTot bool) (args:list (Q.formula a))
  : Lemma (Q.geval_args rho Q.And args == Q.geval_args rho Q.And (conjuncts_args args))
          (decreases args) =
  match args with
  | [] -> ()
  | p :: rest ->
    lemma_conjuncts rho p;
    lemma_conjuncts_args rho rest;
    lemma_append rho (conjuncts p) (conjuncts_args rest)

private let rec lemma_member (#a:eqtype) (rho:a -> GTot bool)
                             (p:Q.formula a) (qs:list (Q.formula a))
  : Lemma (requires L.mem p qs /\ Q.geval_args rho Q.And qs)
          (ensures Q.geval rho p)
          (decreases qs) =
  match qs with
  | [] -> ()
  | q :: rest -> if p <> q then lemma_member rho p rest

private let rec lemma_implied (#a:eqtype) (rho:a -> GTot bool) (ps qs:list (Q.formula a))
  : Lemma (requires included ps qs /\ Q.geval_args rho Q.And qs)
          (ensures Q.geval_args rho Q.And ps)
          (decreases ps) =
  match ps with
  | [] -> ()
  | p :: rest ->
    lemma_member rho p qs;
    lemma_implied rho rest qs

let lemma_equivalent (#a:eqtype) (rho:a -> GTot bool) (p q:Q.formula a)
  : Lemma (requires equivalent p q) (ensures Q.geval rho p == Q.geval rho q) =
  let ps = conjuncts p in
  let qs = conjuncts q in
  lemma_conjuncts rho p;
  lemma_conjuncts rho q;
  if Q.geval_args rho Q.And ps then lemma_implied rho qs ps;
  if Q.geval_args rho Q.And qs then lemma_implied rho ps qs
