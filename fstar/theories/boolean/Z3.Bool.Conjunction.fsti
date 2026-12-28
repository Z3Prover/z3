module Z3.Bool.Conjunction

open FStar.List.Tot
module Q = Z3.Bool.TruthTable
module L = FStar.List.Tot

let rec conjuncts (#a:eqtype) (p:Q.formula a)
  : Tot (list (Q.formula a)) (decreases p) =
  match p with
  | Q.Bool true -> []
  | Q.Eq x y -> if x = y then [] else [p]
  | Q.Nary Q.And args -> conjuncts_args args
  | _ -> [p]

and conjuncts_args (#a:eqtype) (args:list (Q.formula a))
  : Tot (list (Q.formula a)) (decreases args) =
  match args with
  | [] -> []
  | p :: rest -> conjuncts p @ conjuncts_args rest

let rec included (#a:eqtype) (ps qs:list (Q.formula a)) : Tot bool (decreases ps) =
  match ps with [] -> true | p :: rest -> L.mem p qs && included rest qs

let equivalent (#a:eqtype) (p q:Q.formula a) : bool =
  let ps = conjuncts p in
  let qs = conjuncts q in
  included ps qs && included qs ps

val lemma_equivalent (#a:eqtype) (rho:a -> GTot bool) (p q:Q.formula a)
  : Lemma (requires equivalent p q) (ensures Q.geval rho p == Q.geval rho q)
