module Z3.Complex.RewriteDispatch

open Z3.Ast.Syntax
open FStar.Real
module C = Z3.Complex
module ID = FStar.IndefiniteDescription
module R = Z3.Proof.Clause
module S = Z3.Complex.Semantics
module X = Z3.Complex.Syntax

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10 --smtencoding.nl_arith_repr native"

let operation_value (m:S.interpretation) (o:X.operation) (z w:C.number) : GTot C.number =
  match o with
  | X.Add -> C.add z w
  | X.Subtract -> C.subtract z w
  | X.Multiply -> C.multiply z w
  | X.Divide -> C.divide m.S.quotient z w

let lemma_components (m:S.interpretation) (o:X.operation) (a b c d:expr)
  : Lemma (requires get_sort a == X.real_s /\ get_sort b == X.real_s /\
                    get_sort c == X.real_s /\ get_sort d == X.real_s)
          (ensures (let re, im = X.components o a b c d in
                   S.complex_value m (X.make re im) ==
                     operation_value m o
                       { C.re = S.real_value m a; im = S.real_value m b }
                       { C.re = S.real_value m c; im = S.real_value m d })) =
  (match o with
   | X.Add ->
     S.lemma_real_binary m X.Add a c;
     S.lemma_real_binary m X.Add b d
   | X.Subtract ->
     S.lemma_real_binary m X.Subtract a c;
     S.lemma_real_binary m X.Subtract b d
   | X.Multiply ->
     let ac = X.real_binary X.Multiply a c in
     let bd = X.real_binary X.Multiply b d in
     let ad = X.real_binary X.Multiply a d in
     let bc = X.real_binary X.Multiply b c in
     S.lemma_real_binary m X.Multiply a c;
     S.lemma_real_binary m X.Multiply b d;
     S.lemma_real_binary m X.Multiply a d;
     S.lemma_real_binary m X.Multiply b c;
     S.lemma_real_binary m X.Subtract ac bd;
     S.lemma_real_binary m X.Add ad bc
   | X.Divide ->
     let ac = X.real_binary X.Multiply a c in
     let bd = X.real_binary X.Multiply b d in
     let bc = X.real_binary X.Multiply b c in
     let ad = X.real_binary X.Multiply a d in
     let cc = X.real_binary X.Multiply c c in
     let dd = X.real_binary X.Multiply d d in
     let den = X.real_binary X.Add cc dd in
     let re = X.real_binary X.Add ac bd in
     let im = X.real_binary X.Subtract bc ad in
     S.lemma_real_binary m X.Multiply a c;
     S.lemma_real_binary m X.Multiply b d;
     S.lemma_real_binary m X.Multiply b c;
     S.lemma_real_binary m X.Multiply a d;
     S.lemma_real_binary m X.Multiply c c;
     S.lemma_real_binary m X.Multiply d d;
     S.lemma_real_binary m X.Add cc dd;
     S.lemma_real_binary m X.Add ac bd;
     S.lemma_real_binary m X.Subtract bc ad;
     S.lemma_real_binary m X.Divide re den;
     S.lemma_real_binary m X.Divide im den);
  let re, im = X.components o a b c d in
  S.lemma_make m re im

let lemma_binary_contract (m:S.interpretation) (e a b:expr) (o:X.operation)
  : Lemma (requires X.binary_parts e == Some (o, a, b))
          (ensures (let re, im =
                     X.components o (X.part false a) (X.part true a) (X.part false b) (X.part true b) in
                   S.equivalent m e (X.make re im))) =
  (match e with App _ [_; _] -> () | _ -> ());
  S.lemma_part m false a;
  S.lemma_part m true a;
  S.lemma_part m false b;
  S.lemma_part m true b;
  S.lemma_binary m e a b o;
  lemma_components m o (X.part false a) (X.part true a) (X.part false b) (X.part true b);
  C.lemma_extensional (S.complex_value m a)
    { C.re = S.real_value m (X.part false a); im = S.real_value m (X.part true a) };
  C.lemma_extensional (S.complex_value m b)
    { C.re = S.real_value m (X.part false b); im = S.real_value m (X.part true b) }

let lemma_negative_contract (m:S.interpretation) (e:expr)
  : Lemma (requires get_sort e == X.complex_s)
          (ensures S.equivalent m (App X.negative_decl [e])
             (X.make (X.real_negative (X.part false e)) (X.real_negative (X.part true e)))) =
  S.lemma_part m false e;
  S.lemma_part m true e;
  S.lemma_real_negative m (X.part false e);
  S.lemma_real_negative m (X.part true e);
  S.lemma_negative m e;
  S.lemma_make m (X.real_negative (X.part false e)) (X.real_negative (X.part true e))

let lemma_projection_contract (m:S.interpretation) (imaginary:bool) (e a b:expr)
  : Lemma (requires X.make_parts e == Some (a, b))
          (ensures S.equivalent m (X.project imaginary e) (if imaginary then b else a)) =
  (match e with App _ [_; _] -> () | _ -> ());
  S.lemma_part m imaginary e;
  S.lemma_projection m imaginary e;
  if imaginary then () else ()

let lemma_equality_contract (m:S.interpretation) (a b:expr)
  : Lemma (requires get_sort a == X.complex_s /\ get_sort b == X.complex_s)
          (ensures (let re = App (R.eq_decl X.real_s) [X.project false a; X.project false b] in
                   let im = App (R.eq_decl X.real_s) [X.project true a; X.project true b] in
                   S.equivalent m (App (R.eq_decl X.complex_s) [a; b])
                     (App (R.and_decl [re; im]) [re; im]))) =
  S.lemma_projection m false a;
  S.lemma_projection m true a;
  S.lemma_projection m false b;
  S.lemma_projection m true b;
  S.lemma_complex_equality m a b;
  S.lemma_real_equality m (X.project false a) (X.project false b);
  S.lemma_real_equality m (X.project true a) (X.project true b);
  let re = App (R.eq_decl X.real_s) [X.project false a; X.project false b] in
  let im = App (R.eq_decl X.real_s) [X.project true a; X.project true b] in
  S.lemma_conjunction m re im;
  let z = S.complex_value m a in
  let w = S.complex_value m b in
  if ID.strong_excluded_middle (z.C.re == w.C.re /\ z.C.im == w.C.im)
  then C.lemma_extensional z w else ()

let lemma_contract (m:S.interpretation) (a b:expr) =
  match X.binary_parts a with
  | Some (o, x, y) -> lemma_binary_contract m a x y o
  | None ->
    (match a with
     | App f [x] ->
       if f = X.negative_decl && get_sort x = X.complex_s then lemma_negative_contract m x
       else
         (match X.projection_parts a with
          | Some (imaginary, z) ->
            (match X.make_parts z with
             | Some (re, im) -> lemma_projection_contract m imaginary z re im
             | None -> ())
          | None -> ())
     | App _ [x; y] -> lemma_equality_contract m x y
     | _ -> ())

#push-options "--fuel 0 --ifuel 0"
let lemma_check (m:S.interpretation) (a b:expr) =
  if X.contract a = Some b then lemma_contract m a b else lemma_contract m b a
#pop-options
