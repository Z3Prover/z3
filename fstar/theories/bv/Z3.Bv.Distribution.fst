module Z3.Bv.Distribution

#set-options "--fuel 2 --ifuel 0 --z3rlimit 10 --smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module BV = Z3.Bv.Soundness
module D = Z3.Ast.Scope
module L = Z3.Bv.Linear
module List = FStar.List.Tot
module M = FStar.Math.Lemmas
module V = Z3.Datatype.Value

#push-options "--fuel 6"
private let lemma_two (number:expr -> GTot int) (a b:expr)
  : Lemma (L.calculate L.Add (L.numbers [a; b] number) == number a + number b /\
           L.calculate L.Mul (L.numbers [a; b] number) == number a * number b)
  = ()

private let lemma_four (number:expr -> GTot int) (a b c d:expr)
  : Lemma (L.calculate L.Add (L.numbers [a; b; c; d] number) ==
           number a + number b + number c + number d)
  = ()
#pop-options

#push-options "--fuel 0"
private let lemma_reduced_sum (m:pos) (x y:int)
  : Lemma (((x % m) + (y % m)) % m == (x + y) % m)
  =
  M.lemma_mod_twice x m;
  M.lemma_mod_twice y m;
  BV.lemma_add_residues m (x % m) (y % m) x y

private let lemma_ring (a b c d:int)
  : Lemma ((a + b) * (c + d) == a * c + b * c + a * d + b * d /\
           (a + b) * c == a * c + b * c /\ a * (c + d) == a * c + a * d)
  = ()

private let lemma_product_residues (m:pos) (x y:int)
  : Lemma (((x % m) * (y % m)) % m == (x * y) % m /\
           ((x % m) * y) % m == (x * y) % m /\
           (x * (y % m)) % m == (x * y) % m)
  =
  M.lemma_mod_twice x m;
  M.lemma_mod_twice y m;
  L.lemma_mul_residues m (x % m) (y % m) x y;
  L.lemma_mul_residues m (x % m) y x y;
  L.lemma_mul_residues m x (y % m) x y

private let lemma_four_residues (m:pos) (x y z t:int)
  : Lemma ((x % m + y % m + z % m + t % m) % m == (x + y + z + t) % m)
  =
  lemma_reduced_sum m x y;
  lemma_reduced_sum m z t;
  BV.lemma_add_residues m (x % m + y % m) (z % m + t % m) (x + y) (z + t)

private let lemma_distribute_left (m:pos) (a b c:int)
  : Lemma ((((a + b) % m) * c) % m == ((a * c) % m + (b * c) % m) % m)
  =
  lemma_product_residues m (a + b) c;
  lemma_reduced_sum m (a * c) (b * c);
  lemma_ring a b c 0

private let lemma_distribute_right (m:pos) (a c d:int)
  : Lemma ((a * ((c + d) % m)) % m == ((a * c) % m + (a * d) % m) % m)
  =
  lemma_product_residues m a (c + d);
  lemma_reduced_sum m (a * c) (a * d);
  lemma_ring a 0 c d

private let lemma_distribute_both (m:pos) (a b c d:int)
  : Lemma ((((a + b) % m) * ((c + d) % m)) % m ==
           ((a * c) % m + (b * c) % m + (a * d) % m + (b * d) % m) % m)
  =
  lemma_product_residues m (a + b) (c + d);
  lemma_four_residues m (a * c) (b * c) (a * d) (b * d);
  lemma_ring a b c d

private let lemma_distribute (m:pos) (a b c d:int)
  : Lemma (
    (((a + b) % m) * ((c + d) % m)) % m ==
      ((a * c) % m + (b * c) % m + (a * d) % m + (b * d) % m) % m /\
    (((a + b) % m) * c) % m == ((a * c) % m + (b * c) % m) % m /\
    (a * ((c + d) % m)) % m == ((a * c) % m + (a * d) % m) % m)
  =
  lemma_distribute_both m a b c d;
  lemma_distribute_left m a b c;
  lemma_distribute_right m a c d
#pop-options

#push-options "--ifuel 1"
private let rec lemma_sorts (w:pos) (args:list expr)
  : Lemma (requires List.for_all (fun e -> get_sort e = B.bv_sort w) args)
          (ensures sorts_match args (L.width_sorts w args))
          (decreases args)
  = match args with
    | [] -> ()
    | _ :: rest -> lemma_sorts w rest
#pop-options

private let lemma_term (number:expr -> GTot int) (w:pos) (op:L.operation) (args:list expr)
  : Lemma (requires L.model number /\ w <= 4096 /\ (op = L.Add \/ op = L.Mul) /\
                    Cons? args /\ D.scoped_args [] args /\
                    List.for_all (fun e -> get_sort e = B.bv_sort w) args)
          (ensures D.scoped [] (term w op args) /\ get_sort (term w op args) == B.bv_sort w /\
                   number (term w op args) == L.calculate op (L.numbers args number) % pow2 w)
  =
  lemma_sorts w args;
  match term w op args with
  | App f es ->
    assert (L.classify f es == Some (w, op));
    assert (D.scoped [] (App f es));
    L.lemma_application number f es w op
  | _ -> ()

#push-options "--fuel 4"
private let lemma_binary_shape (e:expr) (f:func_decl) (x y:expr) (w:pos) (op:L.operation)
  : Lemma (requires D.scoped [] e /\ e == App f [x; y] /\ L.classify f [x; y] == Some (w, op))
          (ensures D.scoped [] x /\ D.scoped [] y /\ w <= 4096 /\
            get_sort x == B.bv_sort w /\ get_sort y == B.bv_sort w /\
            get_sort e == B.bv_sort w)
  =
  assert (sorts_match [x; y] [B.bv_sort w; B.bv_sort w]);
  V.lemma_sort_eq (get_sort x) (B.bv_sort w);
  V.lemma_sort_eq (get_sort y) (B.bv_sort w)
#pop-options

private let lemma_addends (number:expr -> GTot int) (w:pos) (e a b:expr)
  : Lemma (requires L.model number /\ D.scoped [] e /\ addends w e == Some (a, b))
          (ensures D.scoped [] a /\ D.scoped [] b /\
            get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w /\
            number e == (number a + number b) % pow2 w)
  =
  match e with
  | App f [x; y] ->
    lemma_binary_shape e f x y w L.Add;
    L.lemma_application number f [x; y] w L.Add;
    lemma_two number x y
  | _ -> ()

#push-options "--fuel 6"
private let lemma_pair (w:pos) (a b:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w)
          (ensures D.scoped_args [] [a; b] /\
            List.for_all (fun e -> get_sort e = B.bv_sort w) [a; b])
  = ()

private let lemma_quad (w:pos) (a b c d:expr)
  : Lemma (requires D.scoped [] a /\ D.scoped [] b /\ D.scoped [] c /\ D.scoped [] d /\
            get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w /\
            get_sort c == B.bv_sort w /\ get_sort d == B.bv_sort w)
          (ensures D.scoped_args [] [a; b; c; d] /\
            List.for_all (fun e -> get_sort e = B.bv_sort w) [a; b; c; d])
  = ()
#pop-options

private let lemma_product (number:expr -> GTot int) (w:pos) (a b:expr)
  : Lemma (requires L.model number /\ w <= 4096 /\ D.scoped [] a /\ D.scoped [] b /\
                    get_sort a == B.bv_sort w /\ get_sort b == B.bv_sort w)
          (ensures D.scoped [] (term w L.Mul [a; b]) /\
            get_sort (term w L.Mul [a; b]) == B.bv_sort w /\
            number (term w L.Mul [a; b]) == (number a * number b) % pow2 w)
  =
  lemma_pair w a b;
  lemma_term number w L.Mul [a; b];
  lemma_two number a b

private let lemma_expand (number:expr -> GTot int) (e result:expr)
  : Lemma (requires L.model number /\ D.scoped [] e /\ expand e == Some result)
          (ensures D.scoped [] result /\ get_sort e == get_sort result /\ number e == number result)
  =
  match e with
  | App f [x; y] ->
    let w, _ = Some?.v (L.classify f [x; y]) in
    lemma_binary_shape e f x y w L.Mul;
    L.lemma_application number f [x; y] w L.Mul;
    lemma_two number x y;
    match addends w x, addends w y with
    | Some (a, b), Some (c, d) ->
      lemma_addends number w x a b;
      lemma_addends number w y c d;
      lemma_product number w a c;
      lemma_product number w b c;
      lemma_product number w a d;
      lemma_product number w b d;
      let ac = term w L.Mul [a; c] in
      let bc = term w L.Mul [b; c] in
      let ad = term w L.Mul [a; d] in
      let bd = term w L.Mul [b; d] in
      lemma_quad w ac bc ad bd;
      lemma_term number w L.Add [ac; bc; ad; bd];
      lemma_four number ac bc ad bd;
      lemma_distribute (pow2 w) (number a) (number b) (number c) (number d)
    | Some (a, b), None ->
      lemma_addends number w x a b;
      lemma_product number w a y;
      lemma_product number w b y;
      let ay = term w L.Mul [a; y] in
      let b_y = term w L.Mul [b; y] in
      lemma_pair w ay b_y;
      lemma_term number w L.Add [ay; b_y];
      lemma_two number ay b_y;
      lemma_distribute (pow2 w) (number a) (number b) (number y) 0
    | None, Some (c, d) ->
      lemma_addends number w y c d;
      lemma_product number w x c;
      lemma_product number w x d;
      let xc = term w L.Mul [x; c] in
      let xd = term w L.Mul [x; d] in
      lemma_pair w xc xd;
      lemma_term number w L.Add [xc; xd];
      lemma_two number xc xd;
      lemma_distribute (pow2 w) (number x) 0 (number c) (number d)
    | _, _ -> ()
  | _ -> ()

private let lemma_direction (number:expr -> GTot int) (truth:expr -> GTot bool) (a b:expr)
  : Lemma (requires BV.word_model number truth /\ L.model number /\ direction a b)
          (ensures get_sort a == get_sort b /\ number a == number b)
  =
  let root = strip_zero a in
  let result = Some?.v (expand root) in
  L.lemma_check number truth a root;
  L.lemma_check number truth result b;
  lemma_expand number root result

let lemma_check number truth a b =
  if direction a b then lemma_direction number truth a b
  else lemma_direction number truth b a
