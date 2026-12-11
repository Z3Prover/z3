module Z3.Arith.Linear.Semantics

open FStar.Real
open FStar.List.Tot
module L = FStar.List.Tot

let rec lemma_append (#a:eqtype) (xs ys:list (int & a)) (rho:a -> real)
  : Lemma (monomial_value (xs @ ys) rho == monomial_value xs rho +. monomial_value ys rho)
          (decreases xs) =
  match xs with [] -> () | _ :: rest -> lemma_append rest ys rho

#push-options "--using_facts_from 'Prims FStar.Real' --fuel 0 --ifuel 0 --smtencoding.nl_arith_repr native"

let lemma_of_int_product (n m:int)
  : Lemma (of_int (n * m) == of_int n *. of_int m) = ()

let lemma_of_int_sum (n m:int)
  : Lemma (of_int (n + m) == of_int n +. of_int m) = ()

let lemma_scale_step (n c x tail:real)
  : Lemma ((n *. c) *. x +. n *. tail == n *. (c *. x +. tail)) = ()

let lemma_add_step (a b c d x y:real)
  : Lemma ((a *. c +. b *. d) +. (a *. x +. b *. y) ==
           a *. (c +. x) +. b *. (d +. y)) =
  // Separate nonlinear distributivity from the final linear regrouping.
  assert (a *. (c +. x) == a *. c +. a *. x);
  assert (b *. (d +. y) == b *. d +. b *. y)

#pop-options

let rec lemma_scale_monomials (#a:eqtype) (n:int) (ms:list (int & a)) (rho:a -> real)
  : Lemma (monomial_value (L.map (fun (c, v) -> (n * c, v)) ms) rho ==
           of_int n *. monomial_value ms rho)
          (decreases ms) =
  match ms with
  | [] -> ()
  | (c, v) :: rest ->
    lemma_scale_monomials n rest rho;
    lemma_of_int_product n c;
    assert (monomial_value (L.map (fun (k, w) -> (n * k, w)) ms) rho ==
            of_int (n * c) *. rho v +.
            monomial_value (L.map (fun (k, w) -> (n * k, w)) rest) rho);
    lemma_scale_step (of_int n) (of_int c) (rho v) (monomial_value rest rho)

let lemma_add (#a:eqtype) (p q:polynomial a) (rho:a -> real)
  : Lemma (value (add p q) rho ==
           of_int q.denom *. value p rho +. of_int p.denom *. value q rho) =
  lemma_append (L.map (fun (c, v) -> (q.denom * c, v)) p.mono)
               (L.map (fun (c, v) -> (p.denom * c, v)) q.mono) rho;
  lemma_scale_monomials q.denom p.mono rho;
  lemma_scale_monomials p.denom q.mono rho;
  lemma_of_int_product q.denom p.cst;
  lemma_of_int_product p.denom q.cst;
  lemma_of_int_sum (q.denom * p.cst) (p.denom * q.cst);
  lemma_add_step (of_int q.denom) (of_int p.denom) (of_int p.cst) (of_int q.cst)
    (monomial_value p.mono rho) (monomial_value q.mono rho)

let lemma_scale (#a:eqtype) (n:int) (d:pos) (p:polynomial a) (rho:a -> real)
  : Lemma (value (scale n d p) rho == of_int n *. value p rho) =
  lemma_scale_monomials n p.mono rho;
  lemma_of_int_product n p.cst

let rec lemma_insert (#a:eqtype) (c:int) (v:a) (ms:list (int & a)) (rho:a -> real)
  : Lemma (monomial_value (insert c v ms) rho ==
           of_int c *. rho v +. monomial_value ms rho)
          (decreases ms) =
  match ms with
  | [] -> ()
  | (_, w) :: rest -> if v = w then () else lemma_insert c v rest rho

let rec lemma_collect (#a:eqtype) (ms acc:list (int & a)) (rho:a -> real)
  : Lemma (monomial_value (collect ms acc) rho ==
           monomial_value ms rho +. monomial_value acc rho)
          (decreases ms) =
  match ms with
  | [] -> ()
  | (c, v) :: rest ->
    lemma_insert c v acc rho;
    lemma_collect rest (insert c v acc) rho

let rec lemma_all_zero (#a:eqtype) (ms:list (int & a)) (rho:a -> real)
  : Lemma (requires all_zero ms) (ensures monomial_value ms rho == 0.0R)
          (decreases ms) =
  match ms with [] -> () | _ :: rest -> lemma_all_zero rest rho

let lemma_multiply_denominator (#a:eqtype) (p q r:polynomial a)
  : Lemma (requires multiply p q == Some r)
          (ensures r.denom == p.denom * q.denom) =
  if all_zero p.mono then () else ()

let lemma_multiply (#a:eqtype) (p q r:polynomial a) (rho:a -> real)
  : Lemma (requires multiply p q == Some r)
          (ensures value r rho == value p rho *. value q rho) =
  if all_zero p.mono then (
    lemma_all_zero p.mono rho;
    lemma_scale p.cst p.denom q rho)
  else (
    lemma_all_zero q.mono rho;
    lemma_scale q.cst q.denom p rho)

let rec lemma_combined (#a:eqtype) (ps:list (contribution a)) (rho:a -> real)
  : Lemma (requires all_hold ps rho)
          (ensures holds { poly = fst (combined ps); strict = snd (combined ps) } rho)
          (decreases ps) =
  match ps with
  | [] -> ()
  | p :: rest ->
    lemma_combined rest rho;
    lemma_add p.poly (fst (combined rest)) rho

let lemma_accepts_sound (#a:eqtype) (ps:list (contribution a)) (rho:a -> real)
  : Lemma (requires accepts ps /\ all_hold ps rho) (ensures False) =
  lemma_combined ps rho;
  let p, _ = combined ps in
  lemma_collect p.mono [] rho;
  lemma_all_zero (collect p.mono []) rho
