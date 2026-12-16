module Z3.FloatingPoint.PrimitiveDispatch

open Z3.Ast.Syntax
open FStar.Real
module F = Z3.FloatingPoint.RewriteDispatch
module V = Z3.FloatingPoint.Value
module C = Z3.FloatingPoint.ConversionDispatch
module R = Z3.Proof.Clause
module ID = FStar.IndefiniteDescription
module I = Z3.FloatingPoint.IntegerDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10 --smtencoding.nl_arith_repr native"

let mode (m:interpretation) (e:expr) : GTot int =
  match F.rounding_literal e with Some n -> n | None -> m.base.F.rounding e
let lift (m:interpretation) (s:sort) (v:V.value) : GTot point =
  match v with
  | V.NaN -> PointNaN
  | V.Infinity n -> PointInfinity n
  | V.Zero n -> PointFinite 0.0R n
  | V.Finite n _ _ ->
    PointFinite
      (match C.ratio s v with Some (p,q) -> of_int p /. of_int q | None -> m.unrepresented s v) n
let add_points (rm:int) (x y:point) : GTot point =
  match x,y with
  | PointNaN,_ | _,PointNaN -> PointNaN
  | PointInfinity a,PointInfinity b -> if a = b then PointInfinity a else PointNaN
  | PointInfinity a,_ | _,PointInfinity a -> PointInfinity a
  | PointFinite a na,PointFinite b nb ->
    PointFinite (a +. b)
      (if ID.strong_excluded_middle (a == 0.0R /\ b == 0.0R /\ na == nb) then na else rm = 3)
let multiply_points (x y:point) : GTot point =
  match x,y with
  | PointNaN,_ | _,PointNaN -> PointNaN
  | PointInfinity a,PointInfinity b -> PointInfinity (a <> b)
  | PointInfinity a,PointFinite b nb | PointFinite b nb,PointInfinity a ->
    if ID.strong_excluded_middle (b == 0.0R) then PointNaN else PointInfinity (a <> nb)
  | PointFinite a na,PointFinite b nb -> PointFinite (a *. b) (na <> nb)
let round_point (m:interpretation) (s:sort) (rm:int) (p:point) : GTot V.value =
  match p with
  | PointNaN -> V.NaN
  | PointInfinity n -> V.Infinity n
  | PointFinite a n ->
    if ID.strong_excluded_middle (a == 0.0R) then V.Zero n else m.rounded s rm a
let add (m:interpretation) (s:sort) (rm:int) (x y:V.value) : GTot V.value =
  round_point m s rm (add_points rm (lift m s x) (lift m s y))
let fused (m:interpretation) (s:sort) (rm:int) (x y z:V.value) : GTot V.value =
  round_point m s rm (add_points rm (multiply_points (lift m s x) (lift m s y)) (lift m s z))

#push-options "--ifuel 1"
let rec number (m:interpretation) (e:expr) : GTot V.value (decreases e) =
  match literal e with
  | Some v -> v
  | None ->
    (match e with
     | App f [rm;x] ->
       if from_real f rm x then
         round_point m f.range (mode m rm) (PointFinite (m.real_value x) false)
       else m.base.F.floating e
     | App f [rm;x;y] ->
       if f = ite_decl (get_sort x) then
         (if truth m rm then number m x else number m y)
       else if f = add_decl (get_sort x) then
         add m f.range (mode m rm) (number m x) (number m y)
       else m.base.F.floating e
     | App f [rm;x;y;z] ->
       if f = fma_decl (get_sort x) then
         fused m f.range (mode m rm) (number m x) (number m y) (number m z)
       else m.base.F.floating e
     | _ -> m.base.F.floating e)
and truth (m:interpretation) (e:expr) : GTot bool (decreases e) =
  if e = R.false_expr then false
  else if e = R.true_expr then true
  else match e with
  | App f [x] ->
    if f = not_decl then not (truth m x)
    else if f = nan_decl (get_sort x) then V.is_nan (number m x)
    else if f = infinite_decl (get_sort x) then V.Infinity? (number m x)
    else if f = negative_decl (get_sort x) then V.predicate 917 (number m x)
    else m.base.F.boolean e
  | App f [x;y] ->
    if f = and_decl then truth m x && truth m y
    else if f = or_decl then truth m x || truth m y
    else if f = R.eq_decl (get_sort x) && F.floating_sort (get_sort x) then number m x = number m y
    else if f = less_decl (get_sort x) then V.less (number m x) (number m y)
    else m.base.F.boolean e
  | _ -> m.base.F.boolean e
#pop-options

#push-options "--fuel 0 --ifuel 1 --using_facts_from 'Prims FStar.Real FStar.Pervasives FStar.Pervasives.Native FStar.IndefiniteDescription Z3.FloatingPoint.PrimitiveDispatch'"
let lemma_point_add_commutes (rm:int) (x y:point)
  : Lemma (add_points rm x y == add_points rm y x) =
  match x,y with
  | PointFinite a na,PointFinite b nb ->
    assert (a +. b == b +. a);
    assert (ID.strong_excluded_middle (a == 0.0R /\ b == 0.0R /\ na == nb) ==
            ID.strong_excluded_middle (b == 0.0R /\ a == 0.0R /\ nb == na))
  | _,_ -> ()
#pop-options
let lemma_add_commutes (m:interpretation) (s:sort) (rm:int) (x y:V.value)
  : Lemma (add m s rm x y == add m s rm y x) =
  lemma_point_add_commutes rm (lift m s x) (lift m s y)
let lemma_zero_product (m:interpretation) (s:sort) (n:bool) (v:V.value)
  : Lemma (requires V.Zero? v \/ V.Finite? v)
          (ensures multiply_points (lift m s (V.Zero n)) (lift m s v) ==
                   lift m s (V.Zero (n <> V.sign v))) =
  match v with V.Zero _ | V.Finite _ _ _ -> () | _ -> ()
let lemma_zero_fused (m:interpretation) (s:sort) (rm:int) (n:bool) (y z:V.value)
  : Lemma (requires V.Zero? y \/ V.Finite? y)
          (ensures fused m s rm (V.Zero n) y z == add m s rm (V.Zero (n <> V.sign y)) z) =
  lemma_zero_product m s n y
let lemma_guarded_zero_fused (m:interpretation) (s:sort) (rm:int) (n:bool) (y z:V.value)
  : Lemma (fused m s rm (V.Zero n) y z ==
           (if V.is_nan y || V.Infinity? y then V.NaN
            else add m s rm (V.Zero (n <> V.sign y)) z)) =
  match y with
  | V.Zero _ | V.Finite _ _ _ -> lemma_zero_fused m s rm n y z
  | V.NaN | V.Infinity _ -> ()
let lemma_infinity (v:V.value)
  : Lemma (V.less v (V.Infinity false) == (v <> V.Infinity false && v <> V.NaN)) =
  match v with V.NaN | V.Infinity _ | V.Zero _ | V.Finite _ _ _ -> ()
let lemma_rounded_not_nan (m:interpretation) (s:sort) (rm:int) (r:real)
  : Lemma (not (V.is_nan (round_point m s rm (PointFinite r false)))) = ()

let lemma_literal (m:interpretation) (e:expr) (v:V.value)
  : Lemma (requires literal e == Some v) (ensures number m e == v) = ()
let lemma_add_value (m:interpretation) (rm x y:expr)
  : Lemma (number m (App (add_decl (get_sort x)) [rm;x;y]) ==
           add m (get_sort x) (mode m rm) (number m x) (number m y)) =
  assert_norm (literal (App (add_decl (get_sort x)) [rm;x;y]) == None)
let lemma_fused_value (m:interpretation) (rm x y z:expr)
  : Lemma (number m (App (fma_decl (get_sort x)) [rm;x;y;z]) ==
           fused m (get_sort x) (mode m rm) (number m x) (number m y) (number m z)) =
  assert_norm (literal (App (fma_decl (get_sort x)) [rm;x;y;z]) == None)
let lemma_not_value (m:interpretation) (x:expr)
  : Lemma (truth m (App not_decl [x]) == not (truth m x)) = ()
let lemma_and_value (m:interpretation) (x y:expr)
  : Lemma (truth m (App and_decl [x;y]) == (truth m x && truth m y)) = ()
let lemma_equal_value (m:interpretation) (x y:expr)
  : Lemma (requires F.floating_sort (get_sort x))
          (ensures truth m (App (R.eq_decl (get_sort x)) [x;y]) == (number m x = number m y)) = ()
let lemma_less_value (m:interpretation) (x y:expr)
  : Lemma (truth m (App (less_decl (get_sort x)) [x;y]) == V.less (number m x) (number m y)) = ()
let lemma_nan_value (m:interpretation) (x:expr)
  : Lemma (truth m (App (nan_decl (get_sort x)) [x]) == V.is_nan (number m x)) = ()
let lemma_infinite_value (m:interpretation) (x:expr)
  : Lemma (truth m (App (infinite_decl (get_sort x)) [x]) == V.Infinity? (number m x)) = ()
let lemma_negative_value (m:interpretation) (x:expr)
  : Lemma (truth m (App (negative_decl (get_sort x)) [x]) == V.predicate 917 (number m x)) = ()
let lemma_or_value (m:interpretation) (x y:expr)
  : Lemma (truth m (App or_decl [x;y]) == (truth m x || truth m y)) = ()
let lemma_ite_value (m:interpretation) (c x y:expr)
  : Lemma (number m (App (ite_decl (get_sort x)) [c;x;y]) ==
           (if truth m c then number m x else number m y)) =
  assert_norm (literal (App (ite_decl (get_sort x)) [c;x;y]) == None)
let lemma_zero_literal_value (m:interpretation) (s:sort) (n:bool)
  : Lemma (requires F.floating_sort s)
          (ensures number m (zero_literal s n) == V.Zero n) =
  if n then lemma_literal m (zero_literal s n) (V.Zero n)
  else lemma_literal m (zero_literal s n) (V.Zero n)
let lemma_nan_literal_value (m:interpretation) (s:sort)
  : Lemma (requires F.floating_sort s)
          (ensures number m (nan_literal s) == V.NaN) =
  lemma_literal m (nan_literal s) V.NaN
let lemma_guard_value (m:interpretation) (y:expr)
  : Lemma (truth m (finite_guard y) ==
           not (V.is_nan (number m y) || V.Infinity? (number m y))) =
  let nan = App (nan_decl (get_sort y)) [y] in
  let infinite = App (infinite_decl (get_sort y)) [y] in
  lemma_nan_value m y; lemma_infinite_value m y;
  lemma_or_value m nan infinite; lemma_not_value m (App or_decl [nan;infinite])
let lemma_selected_zero (m:interpretation) (n:bool) (y:expr)
  : Lemma (requires F.floating_sort (get_sort y))
          (ensures number m (selected_zero n y) == V.Zero (n <> V.sign (number m y))) =
  let s = get_sort y in
  lemma_zero_literal_value m s n; lemma_zero_literal_value m s (not n);
  lemma_negative_value m y;
  lemma_ite_value m (App (negative_decl s) [y]) (zero_literal s (not n)) (zero_literal s n);
  match number m y with V.NaN | V.Zero _ | V.Infinity _ | V.Finite _ _ _ -> ()
let lemma_guarded_target (m:interpretation) (n:bool) (rm y z:expr)
  : Lemma (requires F.floating_sort (get_sort y))
          (ensures number m (guarded_target n rm y z) ==
            (if V.is_nan (number m y) || V.Infinity? (number m y) then V.NaN
             else add m (get_sort y) (mode m rm) (V.Zero (n <> V.sign (number m y))) (number m z))) =
  let s = get_sort y in
  let zero = selected_zero n y in
  let sum = App (add_decl s) [rm;zero;z] in
  lemma_guard_value m y; lemma_selected_zero m n y;
  lemma_nan_literal_value m s;
  lemma_add_value m rm zero z;
  lemma_ite_value m (finite_guard y) sum (nan_literal s)
let lemma_real_value (m:interpretation) (f:func_decl) (rm x:expr)
  : Lemma (requires from_real f rm x)
          (ensures number m (App f [rm;x]) ==
                   round_point m f.range (mode m rm) (PointFinite (m.real_value x) false)) =
  assert_norm (literal (App f [rm;x]) == None)
let lemma_swapped (m:interpretation) (a b:expr)
  : Lemma (requires swapped_add a b) (ensures equivalent m a b) =
  match a,b with
  | App _ [rm;x;y],App _ [_;_;_] ->
    lemma_add_value m rm x y; lemma_add_value m rm y x;
    lemma_add_commutes m (get_sort x) (mode m rm) (number m x) (number m y)
  | _,_ -> ()
let lemma_zero (m:interpretation) (a b:expr)
  : Lemma (requires zero_fma a b) (ensures equivalent m a b) =
  match a,b with
  | App _ [rm;x;y;z],App _ [_;u;v] ->
    (match literal x,literal y with
     | Some (V.Zero nx),Some value ->
       lemma_literal m x (V.Zero nx); lemma_literal m y value;
       lemma_fused_value m rm x y z;
       lemma_zero_fused m (get_sort x) (mode m rm) nx value (number m z);
       lemma_add_value m rm u v;
       if v = z then lemma_literal m u (V.Zero (nx <> V.sign value))
       else (
         lemma_literal m v (V.Zero (nx <> V.sign value));
         lemma_add_commutes m (get_sort x) (mode m rm) (number m z) (V.Zero (nx <> V.sign value)))
     | _,_ -> ())
  | _,_ -> ()
let lemma_infinity_expression (m:interpretation) (a b:expr)
  : Lemma (requires infinity_comparison a b) (ensures equivalent m a b) =
  match a,b with
  | App _ [x;y],App _ [_;App _ [App _ [_;nan]]] ->
    lemma_literal m y (V.Infinity false); lemma_literal m nan V.NaN;
    lemma_infinity (number m x);
    lemma_less_value m x y;
    lemma_equal_value m x y; lemma_equal_value m x nan;
    lemma_not_value m (App (R.eq_decl (get_sort x)) [x;y]);
    lemma_not_value m (App (R.eq_decl (get_sort x)) [x;nan]);
    lemma_and_value m (negative_equality x y) (negative_equality x nan)
  | _,_ -> ()
let lemma_conversion_expression (m:interpretation) (a b:expr)
  : Lemma (requires conversion_nan a b) (ensures equivalent m a b) =
  match a with
  | App _ [App f [rm;x]] ->
    lemma_real_value m f rm x;
    lemma_rounded_not_nan m f.range (mode m rm) (m.real_value x);
    lemma_nan_value m (App f [rm;x])
  | _ -> ()
let lemma_guarded_expression (m:interpretation) (a b:expr)
  : Lemma (requires guarded_zero_fma a b) (ensures equivalent m a b) =
  match a with
  | App _ [rm;x;y;z] ->
    (match literal x with
     | Some (V.Zero n) ->
       lemma_literal m x (V.Zero n); lemma_fused_value m rm x y z;
       lemma_guarded_zero_fused m (get_sort y) (mode m rm) n (number m y) (number m z);
       lemma_guarded_target m n rm y z
     | _ -> ())
  | _ -> ()
let lemma_directed (m:interpretation) (a b:expr)
  : Lemma (requires directed a b) (ensures equivalent m a b) =
  if swapped_add a b then lemma_swapped m a b
  else if zero_fma a b then lemma_zero m a b
  else if infinity_comparison a b then lemma_infinity_expression m a b
  else if conversion_nan a b then lemma_conversion_expression m a b
  else lemma_guarded_expression m a b
let lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures equivalent m a b) =
  if directed a b then lemma_directed m a b else lemma_directed m b a

let exact_model (m:interpretation) : GTot interpretation =
  {m with rounded=(fun s rm a ->
    if ID.strong_excluded_middle
      (s == I.format /\ 0 <= rm /\ rm <= 4 /\ a == 1.0R)
    then V.Finite false 24 true else m.rounded s rm a)}
let exact_number (m:interpretation) (e:expr) : GTot V.value =
  number (exact_model m) e
let lemma_one_encoding ()
  : Lemma (literal exact_one == Some (V.Finite false 24 true) /\
           C.ratio I.format (V.Finite false 24 true) == Some (1,1)) =
  assert_norm (literal exact_one == Some (V.Finite false 24 true));
  assert_norm (C.ratio I.format (V.Finite false 24 true) == Some (1,1))
let lemma_one_value (m:interpretation)
  : Lemma (number m exact_one == V.Finite false 24 true /\
           lift m I.format (V.Finite false 24 true) == PointFinite 1.0R false) =
  lemma_one_encoding ();
  lemma_literal m exact_one (V.Finite false 24 true)
let lemma_exact_rounding (m:interpretation) (rm:int)
  : Lemma (requires 0 <= rm /\ rm <= 4)
          (ensures (exact_model m).rounded I.format rm 1.0R == V.Finite false 24 true) = ()
let lemma_zero_plus_one (m:interpretation) (rm:int) (n:bool)
  : Lemma (requires m.rounded I.format rm 1.0R == V.Finite false 24 true)
          (ensures add m I.format rm (V.Zero n) (V.Finite false 24 true) ==
                   V.Finite false 24 true) =
  lemma_one_value m
let lemma_exact_fused (m:interpretation) (rm:int) (n:bool) (y:V.value)
  : Lemma (requires m.rounded I.format rm 1.0R == V.Finite false 24 true)
          (ensures fused m I.format rm (V.Zero n) y (V.Finite false 24 true) ==
            (if V.is_nan y || V.Infinity? y then V.NaN else V.Finite false 24 true)) =
  lemma_guarded_zero_fused m I.format rm n y (V.Finite false 24 true);
  lemma_zero_plus_one m rm (n <> V.sign y)
let lemma_exact_target (m:interpretation) (y:expr)
  : Lemma (requires get_sort y == I.format)
          (ensures number m (exact_target y) ==
            (if V.is_nan (number m y) || V.Infinity? (number m y)
             then V.NaN else V.Finite false 24 true)) =
  lemma_one_value m; lemma_nan_literal_value m I.format;
  lemma_guard_value m y;
  lemma_ite_value m (finite_guard y) exact_one (nan_literal I.format)
let lemma_exact_expression (m:interpretation) (a b:expr)
  : Lemma (requires exact_directed a b) (ensures exact_equivalent m a b) =
  let em = exact_model m in
  match a with
  | App _ [rm;x;y;_] ->
    (match I.mode rm with
     | Some r ->
       let n = x = zero_literal I.format true in
       lemma_zero_literal_value em I.format n;
       lemma_one_value em; lemma_exact_rounding m r;
       lemma_fused_value em rm x y exact_one;
       lemma_exact_fused em r n (number em y);
       lemma_exact_target em y
     | None -> ())
  | _ -> ()
let lemma_exact_check (m:interpretation) (a b:expr)
  : Lemma (requires exact_check a b) (ensures exact_equivalent m a b) =
  if exact_directed a b then lemma_exact_expression m a b else lemma_exact_expression m b a
