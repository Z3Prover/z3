module Z3.Arith.Real.Semantics

#set-options "--smtencoding.elim_box true --smtencoding.nl_arith_repr native"

open Z3.Ast.Syntax
open Z3.Ast.Tags
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module E = Z3.Arith.Polynomial
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module I = Z3.Arith.Integer.Semantics
module AR = Z3.Arith.Soundness
module R = Z3.Proof.Clause
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module F = Z3.Arith.Real.RewriteFloor
module RP = Z3.Arith.Real.Power.Model

noeq
type carrier (base:sort -> Type0) = {
  real_of: base A.real_s -> real;
  real_injective: u:unit{forall (x y:base A.real_s). real_of x == real_of y ==> x == y};
}

let rec real_sorts (ss:list sort) : Tot bool (decreases ss) =
  match ss with [] -> true | s :: rest -> s = A.real_s && real_sorts rest

type operation =
  | Numeral : int -> pos -> operation
  | Calculate : A.operation -> operation
  | Divide
  | ToReal
  | ToInt
  | IsInt
  | Power
  | Compare : A.relation -> operation
  | Other

let operation_typed (f:func_decl) (op:operation) : bool =
  match op with
  | Numeral _ _ -> f.domain = [] && f.range = A.real_s
  | Calculate o -> f.range = A.real_s && real_sorts f.domain && (o = A.Add || o = A.Mul || o = A.Sub)
  | Divide -> f.domain = [A.real_s; A.real_s] && f.range = A.real_s
  | ToReal -> f.domain = [A.int_s] && f.range = A.real_s
  | ToInt -> f.domain = [A.real_s] && f.range = A.int_s
  | IsInt -> f.domain = [A.real_s] && f.range = bool_sort
  | Power -> f.domain = [A.real_s; A.real_s] && f.range = A.real_s
  | Compare r -> f.domain = [A.real_s; A.real_s] && f.range = bool_sort && r <> A.Eq
  | Other -> true

let classify (f:func_decl) : op:operation{operation_typed f op} =
  if f.range = A.real_s && f.domain = [] && Some? (A.numeral (App f [])) then
    (match A.numeral (App f []) with
     | Some (n, d) -> Numeral n d
     | None -> Other)
  else if f.range = A.real_s && real_sorts f.domain then
    (match A.operation_of f (S.dummy_fields f.domain) with
     | Some A.Add -> Calculate A.Add
     | Some A.Mul -> Calculate A.Mul
     | Some A.Sub -> Calculate A.Sub
     | Some A.Div -> if f.domain = [A.real_s; A.real_s] then Divide else Other
     | _ -> if f = RP.declaration then Power else Other)
  else if f.range = A.real_s && f.domain = [A.int_s] then
    (match A.operation_of f (S.dummy_fields f.domain) with Some A.ToReal -> ToReal | _ -> Other)
  else if f.domain = [A.real_s] && f.int_params = [] then
    if f.range = A.int_s && f.decl_name = "to_int" && f.interp = Some op_to_int then ToInt
    else if f.range = bool_sort && f.decl_name = "is_int" && f.interp = Some op_is_int then IsInt
    else Other
  else match f.domain with
  | [a; b] ->
    if a = A.real_s && b = A.real_s && f.range = bool_sort then
      (match A.comparison (App f [Var 0 a; Var 0 a]) with
       | Some (r, _, _) -> if r <> A.Eq then Compare r else Other
       | None -> Other)
    else Other
  | _ -> Other

let real_primitive (s:S.checked_schema) : bool = not (V.datatype_sort (S.signature s) A.real_s)

let real_value (#base:sort -> Type0) (s:S.checked_schema) (reals:carrier base)
               (v:V.value base (S.signature s) A.real_s) : real =
  match v with
  | V.Scalar _ x -> reals.real_of x
  | V.Constructor _ _ -> 0.0R

let rec real_values (#base:sort -> Type0) (s:S.checked_schema) (reals:carrier base)
                    (ss:list sort{real_sorts ss}) (xs:V.arguments base (S.signature s) ss)
  : Tot (list real) (decreases ss) =
  match ss, xs with
  | [], [] -> []
  | _ :: rest, x :: tail -> real_value s reals x :: real_values s reals rest tail
  | _, _ -> FStar.Pervasives.false_elim ()

let calculate (o:A.operation) (xs:list real) : real =
  match o with
  | A.Add -> E.numeric_sum xs
  | A.Mul -> E.numeric_product xs
  | _ -> E.numeric_subtract xs

let real_meaning (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (integers:I.carrier base) (reals:carrier base)
                 (f:func_decl) (xs:V.arguments base (S.signature s) f.domain)
                 (v:V.value base (S.signature s) f.range) : prop =
  match classify f with
  | Numeral n d -> real_value s reals v == of_int n /. of_int d
  | Calculate o -> real_value s reals v == calculate o (real_values s reals f.domain xs)
  | Divide ->
    (match xs with
     | [x; y] -> ~(real_value s reals y == 0.0R) ==>
                 real_value s reals v *. real_value s reals y == real_value s reals x
     | _ -> True)
  | Power ->
    (match xs with
     | [x; y] -> real_value s reals v == RP.value (real_value s reals x) (real_value s reals y)
     | _ -> True)
  | ToReal ->
    (match xs with
     | [x] -> real_value s reals v == of_int (I.number s integers x)
     | _ -> True)
  | ToInt ->
    (match xs with
     | [x] -> F.floor_interval (real_value s reals x) (I.number s integers v)
     | _ -> True)
  | IsInt ->
    (match xs with
     | [x] -> (T.truth_value s bc v == true <==>
                (exists (n:int). real_value s reals x == of_int n))
     | _ -> True)
  | Compare r ->
    (match xs with
     | [x; y] -> (T.truth_value s bc v == true <==>
                  E.numeric_relation r (real_value s reals x) (real_value s reals y))
     | _ -> True)
  | Other -> True

let real_laws (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
              (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
              (reals:carrier base) : prop =
  real_primitive s /\
  (forall (f:func_decl) (xs:V.arguments base (S.signature s) f.domain).
     real_meaning s bc model.T.integers reals f xs (T.application s bc model other f xs))

(* The kernel-facing hypothesis: SOME Real carrier makes the laws hold for
   this Sorted interpretation (kernel theorems need no new parameter). *)
let real_model (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (model:T.scalar_model base) (other:V.interpretation base (S.signature s)) : prop =
  exists (reals:carrier base). real_laws s bc model other reals

let real_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
            (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
            (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
            (e:expr) : GTot real =
  if D.scoped scope e && get_sort e = A.real_s
  then real_value s reals (T.evaluate_at s bc model other scope rho e)
  else 0.0R

let valuation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
              (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
              (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
  : expr -> real =
  fun e -> real_at s bc model other reals scope rho e

let numeric_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
               (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
               (e:expr) : GTot real =
  if get_sort e = A.int_s then of_int (AR.integer s bc model other scope rho e)
  else real_at s bc model other reals scope rho e

let numeric_valuation (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
  : expr -> real =
  fun e -> numeric_at s bc model other reals scope rho e

(* ---------------------------------------------------------------------- *)
(* Canonical declarations                                                   *)
(* ---------------------------------------------------------------------- *)

let real_numeral_decl (n:int) (d:pos) : func_decl = {
  decl_name = "real"; domain = []; range = A.real_s; interp = Some op_num_rational; int_params = [n; d];
}

let real_binary_decl (name:string) (tag:decl_kind) (range:sort) : func_decl = {
  decl_name = name; domain = [A.real_s; A.real_s]; range = range; interp = Some tag; int_params = [];
}

let real_plus_decl : func_decl = real_binary_decl "+" op_arith_add A.real_s
let real_minus_decl : func_decl = real_binary_decl "-" op_arith_sub A.real_s
let real_times_decl : func_decl = real_binary_decl "*" op_arith_mul A.real_s
let real_divide_decl : func_decl = real_binary_decl "/" op_arith_div A.real_s
let real_le_decl : func_decl = real_binary_decl "<=" op_arith_le bool_sort
let real_lt_decl : func_decl = real_binary_decl "<" op_arith_lt bool_sort
let real_ge_decl : func_decl = real_binary_decl ">=" op_arith_ge bool_sort
let real_gt_decl : func_decl = real_binary_decl ">" op_arith_gt bool_sort

let to_real_decl : func_decl = {
  decl_name = "to_real"; domain = [A.int_s]; range = A.real_s; interp = Some op_to_real; int_params = [];
}

let to_int_decl : func_decl = {
  decl_name = "to_int"; domain = [A.real_s]; range = A.int_s; interp = Some op_to_int; int_params = [];
}

let is_int_decl : func_decl = {
  decl_name = "is_int"; domain = [A.real_s]; range = bool_sort; interp = Some op_is_int; int_params = [];
}

val lemma_classify_numeral (n:int) (d:pos)
  : Lemma (classify (real_numeral_decl n d) == Numeral n d)

val lemma_classify_canonical ()
  : Lemma (classify real_plus_decl == Calculate A.Add /\
           classify real_minus_decl == Calculate A.Sub /\
           classify real_times_decl == Calculate A.Mul /\
           classify real_divide_decl == Divide /\
           classify to_real_decl == ToReal /\
           classify real_le_decl == Compare A.Le /\
           classify real_lt_decl == Compare A.Lt /\
           classify real_ge_decl == Compare A.Ge /\
           classify real_gt_decl == Compare A.Gt /\
           classify (R.eq_decl A.real_s) == Other)

let theory_tag (f:func_decl) : bool =
  f.interp = Some op_num_rational || f.interp = Some op_arith_add || f.interp = Some op_arith_mul ||
  f.interp = Some op_arith_sub || f.interp = Some op_arith_div || f.interp = Some op_to_real ||
  f.interp = Some op_arith_le || f.interp = Some op_arith_lt || f.interp = Some op_arith_ge ||
  f.interp = Some op_arith_gt || f.interp = Some op_to_int || f.interp = Some op_is_int ||
  f.interp = Some op_power

val lemma_classified_tag (f:func_decl)
  : Lemma (requires ~(Other? (classify f))) (ensures theory_tag f)

val lemma_classified_not_registered (s:S.checked_schema) (f:func_decl)
  : Lemma (requires ~(Other? (classify f))) (ensures not (L.mem f (S.signature s)))

val lemma_classified_not_core (f:func_decl)
  : Lemma (requires ~(Other? (classify f)))
          (ensures T.classify f == T.Other /\ I.classify f == I.Other)

val lemma_no_recognizer (f:func_decl) (cs:list S.constructor_case)
  : Lemma (requires theory_tag f) (ensures None? (S.find_recognizer f cs))

val lemma_no_accessor (f:func_decl) (cs:list S.constructor_case)
  : Lemma (requires theory_tag f) (ensures None? (S.find_accessor f cs))

val lemma_real_application (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (f:func_decl) (xs:V.arguments base (S.signature s) f.domain)
  : Lemma (requires ~(Other? (classify f)))
          (ensures T.application s bc model other f xs == other.V.application f xs)

let real_agreement (#base:sort -> Type0) (s:S.checked_schema)
                   (other newer:V.interpretation base (S.signature s)) : prop =
  forall (f:func_decl) (xs:V.arguments base (S.signature s) f.domain).
    ~(Other? (classify f)) ==> newer.V.application f xs == other.V.application f xs

val lemma_real_laws_transfer (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (model:T.scalar_model base) (other newer:V.interpretation base (S.signature s))
                             (reals:carrier base)
  : Lemma (requires real_laws s bc model other reals /\ real_agreement s other newer)
          (ensures real_laws s bc model newer reals)

val lemma_registered_sort (sigma:V.signature) (f:func_decl)
  : Lemma (requires L.mem f sigma) (ensures V.datatype_sort sigma f.range)

val lemma_real_injective (#base:sort -> Type0) (s:S.checked_schema) (reals:carrier base)
                         (x y:V.value base (S.signature s) A.real_s)
  : Lemma (requires real_primitive s)
          (ensures real_value s reals x == real_value s reals y <==> x == y)

val lemma_evaluate_real_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (scope:list sort) (rho:V.environment base (S.signature s) scope)
                           (f:func_decl) (args:list expr)
  : Lemma (requires D.scoped scope (App f args) /\ ~(Other? (classify f)))
          (ensures T.evaluate_at s bc model other scope rho (App f args) ==
                   T.application s bc model other f
                     (T.evaluate_arguments_at s bc model other scope rho args f.domain))

val lemma_real_numeral_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
                          (f:func_decl) (n:int) (d:pos)
  : Lemma (requires real_laws s bc model other reals /\ classify f == Numeral n d)
          (ensures D.scoped scope (App f []) /\ get_sort (App f []) == A.real_s /\
                   real_at s bc model other reals scope rho (App f []) == of_int n /. of_int d)

val lemma_real_binary_value_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
                               (f:func_decl) (a b:expr) (o:A.operation)
  : Lemma (requires real_laws s bc model other reals /\ D.scoped scope (App f [a; b]) /\
                    classify f == Calculate o)
          (ensures D.scoped scope a /\ D.scoped scope b /\ get_sort a == A.real_s /\ get_sort b == A.real_s /\
                   get_sort (App f [a; b]) == A.real_s /\
                   real_at s bc model other reals scope rho (App f [a; b]) ==
                   calculate o [real_at s bc model other reals scope rho a; real_at s bc model other reals scope rho b])

val lemma_calculate_pair (o:A.operation) (x y:real)
  : Lemma ((o == A.Add ==> calculate o [x; y] == x +. y) /\
           (o == A.Sub ==> calculate o [x; y] == x -. y) /\
           (o == A.Mul ==> calculate o [x; y] == x *. y))

val lemma_real_binary_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
                         (f:func_decl) (a b:expr) (o:A.operation)
  : Lemma (requires real_laws s bc model other reals /\ D.scoped scope (App f [a; b]) /\
                    classify f == Calculate o)
          (ensures D.scoped scope a /\ D.scoped scope b /\ get_sort a == A.real_s /\ get_sort b == A.real_s /\
                   get_sort (App f [a; b]) == A.real_s /\
                   (let x = real_at s bc model other reals scope rho a in
                    let y = real_at s bc model other reals scope rho b in
                    let z = real_at s bc model other reals scope rho (App f [a; b]) in
                    (o == A.Add ==> z == x +. y) /\
                    (o == A.Sub ==> z == x -. y) /\
                    (o == A.Mul ==> z == x *. y)))

val lemma_real_power_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
                        (f:func_decl) (a b:expr)
  : Lemma (requires real_laws s bc model other reals /\ D.scoped scope (App f [a; b]) /\
                    classify f == Power)
          (ensures D.scoped scope a /\ D.scoped scope b /\ get_sort a == A.real_s /\ get_sort b == A.real_s /\
                   get_sort (App f [a; b]) == A.real_s /\
                   real_at s bc model other reals scope rho (App f [a; b]) ==
                   RP.value (real_at s bc model other reals scope rho a)
                            (real_at s bc model other reals scope rho b))

val lemma_real_comparison_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
                             (f:func_decl) (a b:expr) (r:A.relation)
  : Lemma (requires real_laws s bc model other reals /\ D.scoped scope (App f [a; b]) /\
                    classify f == Compare r)
          (ensures D.scoped scope a /\ D.scoped scope b /\ get_sort a == A.real_s /\ get_sort b == A.real_s /\
                   (T.truth_at s bc model other scope rho (App f [a; b]) <==>
                    E.numeric_relation r (real_at s bc model other reals scope rho a)
                                         (real_at s bc model other reals scope rho b)))

val lemma_real_equality_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
                           (a b:expr)
  : Lemma (requires real_primitive s /\ D.scoped scope a /\ D.scoped scope b /\
                    get_sort a == A.real_s /\ get_sort b == A.real_s)
          (ensures T.truth_at s bc model other scope rho (R.mk_eq_expr a b) <==>
                   real_at s bc model other reals scope rho a == real_at s bc model other reals scope rho b)

val lemma_real_divide_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
                         (f:func_decl) (a b:expr)
  : Lemma (requires real_laws s bc model other reals /\ D.scoped scope (App f [a; b]) /\ classify f == Divide)
          (ensures D.scoped scope a /\ D.scoped scope b /\ get_sort a == A.real_s /\ get_sort b == A.real_s /\
                   (~(real_at s bc model other reals scope rho b == 0.0R) ==>
                    real_at s bc model other reals scope rho (App f [a; b]) *. real_at s bc model other reals scope rho b ==
                    real_at s bc model other reals scope rho a))

val lemma_to_real_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (f:func_decl) (a:expr)
  : Lemma (requires real_laws s bc model other reals /\ D.scoped scope (App f [a]) /\ classify f == ToReal)
          (ensures D.scoped scope a /\ get_sort a == A.int_s /\
                   real_at s bc model other reals scope rho (App f [a]) ==
                   of_int (AR.integer s bc model other scope rho a))

val lemma_to_int_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
                    (f:func_decl) (a:expr)
  : Lemma (requires real_laws s bc model other reals /\ D.scoped scope (App f [a]) /\ classify f == ToInt)
          (ensures D.scoped scope a /\ get_sort a == A.real_s /\
                   F.floor_interval (real_at s bc model other reals scope rho a)
                     (AR.integer s bc model other scope rho (App f [a])))

val lemma_is_int_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
                    (f:func_decl) (a:expr)
  : Lemma (requires real_laws s bc model other reals /\ D.scoped scope (App f [a]) /\ classify f == IsInt)
          (ensures D.scoped scope a /\ get_sort a == A.real_s /\
                   (T.truth_at s bc model other scope rho (App f [a]) <==>
                    (exists (n:int). real_at s bc model other reals scope rho a == of_int n)))

val lemma_numeric_int_agreement (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
                                (e:expr)
  : Lemma (requires get_sort e == A.int_s)
          (ensures numeric_valuation s bc model other reals scope rho e == AR.valuation s bc model other scope rho e)

val lemma_to_real_coherent (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
                           (f:func_decl) (a:expr)
  : Lemma (requires real_laws s bc model other reals /\ D.scoped scope (App f [a]) /\ classify f == ToReal)
          (ensures numeric_valuation s bc model other reals scope rho (App f [a]) ==
                   AR.valuation s bc model other scope rho a /\
                   numeric_valuation s bc model other reals scope rho (App f [a]) ==
                   numeric_valuation s bc model other reals scope rho a)

val lemma_to_real_numeral_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (model:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (reals:carrier base) (scope:list sort) (rho:V.environment base (S.signature s) scope)
                             (f:func_decl) (k:expr) (n:int)
  : Lemma (requires real_laws s bc model other reals /\ D.scoped scope (App f [k]) /\
                    classify f == ToReal /\ AR.int_numeral n k)
          (ensures real_at s bc model other reals scope rho (App f [k]) == of_int n)
