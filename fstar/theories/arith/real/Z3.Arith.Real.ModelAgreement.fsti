module Z3.Arith.Real.ModelAgreement

open Z3.Ast.Syntax
open Z3.Ast.Tags
open FStar.Real
module A = Z3.Arith.Linear.Syntax
module E = Z3.Arith.Polynomial
module P = Z3.Arith.Linear.Semantics
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module I = Z3.Arith.Integer.Semantics
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module TR = Z3.Semantics.Model
module SR = Z3.Semantics.Agreement
module RL = Z3.Arith.Real.Semantics
module AR = Z3.Arith.Soundness
module LIN = Z3.Arith.Real.Linear

(* ---------------------------------------------------------------------- *)
(* The root Real carrier: the identity on FStar.Real.real                   *)
(* ---------------------------------------------------------------------- *)

let root_reals (u:TR.uninterpreted) : RL.carrier (TR.carrier u) = {
  RL.real_of = (fun (x:TR.carrier u A.real_s) -> (x <: real));
  RL.real_injective = ();
}

(* ---------------------------------------------------------------------- *)
(* Classifier agreement with the root classification at Real               *)
(* ---------------------------------------------------------------------- *)

let real_op (op:RL.operation) : TR.theory_op =
  match op with
  | RL.Numeral n d -> TR.Numeral TR.real_s n d
  | RL.Calculate o -> TR.Arith TR.real_s o
  | RL.Divide -> TR.Divide
  | RL.Power -> TR.RealPower
  | RL.ToReal -> TR.ToReal
  | RL.ToInt -> TR.ToInt
  | RL.IsInt -> TR.IsInt
  | RL.Compare r -> TR.Compare TR.real_s r
  | RL.Other -> TR.Other

let real_part (op:TR.theory_op) : TR.theory_op =
  match op with
  | TR.Numeral s _ _ | TR.Arith s _ | TR.Compare s _ -> if s = TR.real_s then op else TR.Other
  | TR.Divide | TR.ToReal | TR.ToInt | TR.IsInt | TR.RealPower -> op
  | _ -> TR.Other

val lemma_real_sorts (ss:list sort)
  : Lemma (TR.same_sorts TR.real_s ss == RL.real_sorts ss)

val lemma_numeric_agreement (sch:S.checked_schema) (f:func_decl)
  : Lemma (requires RL.real_primitive sch)
          (ensures real_op (RL.classify f) == real_part (TR.numeric (S.signature sch) f))

val lemma_real_classify (sch:S.checked_schema) (f:func_decl)
  : Lemma (requires RL.real_primitive sch /\ ~(RL.Other? (RL.classify f)))
          (ensures TR.classify (S.signature sch) f == real_op (RL.classify f))

val lemma_real_value (#u:TR.uninterpreted) (sch:S.checked_schema{RL.real_primitive sch})
                     (v:TR.tvalue u sch A.real_s)
  : Lemma (RL.real_value sch (root_reals u) v == TR.scalar #u #(S.signature sch) A.real_s v)

val lemma_real_values (#u:TR.uninterpreted) (sch:S.checked_schema{RL.real_primitive sch})
                          (ss:list sort{RL.real_sorts ss /\ TR.same_sorts TR.real_s ss})
                          (xs:TR.targuments u sch ss)
  : Lemma (ensures RL.real_values sch (root_reals u) ss xs == TR.reals sch ss xs)

val lemma_numeric_sum (xs:list real) : Lemma (E.numeric_sum xs == TR.rsum xs)

val lemma_numeric_product (xs:list real) : Lemma (E.numeric_product xs == TR.rproduct xs)

val lemma_calculate (o:A.operation) (xs:list real)
  : Lemma (RL.calculate o xs == TR.rcalculate o xs)

val lemma_quotient (x y:real)
  : Lemma (requires ~(y == 0.0R)) (ensures (x /. y) *. y == x)

val lemma_root_meaning (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                       (f:func_decl) (xs:TR.targuments u sch f.domain)
  : Lemma (requires TR.root_model u sch i /\ RL.real_primitive sch)
          (ensures RL.real_meaning sch (TR.booleans u) (SR.root_integers u) (root_reals u) f xs
                     (T.application sch (TR.booleans u) (SR.root_scalars u) i f xs))

val lemma_root_real_laws (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i /\ RL.real_primitive sch)
          (ensures RL.real_laws sch (TR.booleans u) (SR.root_scalars u) i (root_reals u))

val lemma_root_real_model (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
  : Lemma (requires TR.root_model u sch i /\ RL.real_primitive sch)
          (ensures RL.real_model sch (TR.booleans u) (SR.root_scalars u) i)

val lemma_supported_primitive (sch:TR.supported_schema) : Lemma (RL.real_primitive sch)

val lemma_standard_real_root (u:TR.uninterpreted) (sch:S.checked_schema) (uf:TR.symbols u sch)
  : Lemma (requires RL.real_primitive sch)
          (ensures TR.root_model u sch (TR.standard u sch uf) /\
                   RL.real_laws sch (TR.booleans u) (SR.root_scalars u) (TR.standard u sch uf) (root_reals u))

val lemma_real_root_inhabited (u:TR.uninterpreted) (sch:S.checked_schema)
  : Lemma (requires RL.real_primitive sch)
          (ensures exists (i:TR.interp u sch).
                     TR.root_model u sch i /\
                     RL.real_laws sch (TR.booleans u) (SR.root_scalars u) i (root_reals u))

let empty_schema : S.checked_schema =
  let s = { S.sorts = []; S.cases = [] } in
  assert_norm (S.valid s);
  s

val lemma_empty_primitive () : Lemma (RL.real_primitive empty_schema)

let half : real = of_int 1 /. of_int 2

let half_environment (u:TR.uninterpreted)
  : V.environment (TR.carrier u) (S.signature empty_schema) [A.real_s] =
  lemma_empty_primitive ();
  fun (n:nat{n < 1}) -> V.Scalar A.real_s (half <: TR.carrier u A.real_s)

let x_real : expr = Var 0 A.real_s
let real_constant (n:int) (d:pos) : expr = App (RL.real_numeral_decl n d) []
let real_lt (a b:expr) : expr = App RL.real_lt_decl [a; b]
let real_le (a b:expr) : expr = App RL.real_le_decl [a; b]
let real_minus (a b:expr) : expr = App RL.real_minus_decl [a; b]

let standard_half (u:TR.uninterpreted) (uf:TR.symbols u empty_schema) : TR.interp u empty_schema =
  TR.standard u empty_schema uf

val lemma_half_value (u:TR.uninterpreted) (uf:TR.symbols u empty_schema)
  : Lemma (RL.real_at empty_schema (TR.booleans u) (SR.root_scalars u) (standard_half u uf) (root_reals u)
             [A.real_s] (half_environment u) x_real == half)

val lemma_half_laws (u:TR.uninterpreted) (uf:TR.symbols u empty_schema)
  : Lemma (TR.root_model u empty_schema (standard_half u uf) /\
           RL.real_laws empty_schema (TR.booleans u) (SR.root_scalars u) (standard_half u uf) (root_reals u))

let half_truth (u:TR.uninterpreted) (uf:TR.symbols u empty_schema) (e:expr) : GTot bool =
  T.truth_at empty_schema (TR.booleans u) (SR.root_scalars u) (standard_half u uf) [A.real_s] (half_environment u) e

let half_value (u:TR.uninterpreted) (uf:TR.symbols u empty_schema) (e:expr) : GTot real =
  RL.real_at empty_schema (TR.booleans u) (SR.root_scalars u) (standard_half u uf) (root_reals u)
    [A.real_s] (half_environment u) e

val lemma_half_bounds ()
  : Lemma (of_int 0 /. of_int 1 <. half /\ half <. of_int 1 /. of_int 1 /\
           ~(half <=. (of_int 1 /. of_int 1) -. (of_int 1 /. of_int 1)))

val lemma_half_constants (u:TR.uninterpreted) (uf:TR.symbols u empty_schema)
  : Lemma (half_value u uf x_real == half /\
           half_value u uf (real_constant 0 1) == of_int 0 /. of_int 1 /\
           half_value u uf (real_constant 1 1) == of_int 1 /. of_int 1)

val lemma_half_comparison (u:TR.uninterpreted) (uf:TR.symbols u empty_schema)
                          (f:func_decl) (a b:expr) (r:A.relation)
  : Lemma (requires D.scoped [A.real_s] (App f [a; b]) /\ RL.classify f == RL.Compare r)
          (ensures half_truth u uf (App f [a; b]) <==> E.numeric_relation r (half_value u uf a) (half_value u uf b))

val lemma_half_positive (u:TR.uninterpreted) (uf:TR.symbols u empty_schema)
  : Lemma (half_truth u uf (real_lt (real_constant 0 1) x_real) == true)

val lemma_half_below_one (u:TR.uninterpreted) (uf:TR.symbols u empty_schema)
  : Lemma (half_truth u uf (real_lt x_real (real_constant 1 1)) == true)

val lemma_half_rounding_false (u:TR.uninterpreted) (uf:TR.symbols u empty_schema)
  : Lemma (half_truth u uf (real_le x_real (real_minus (real_constant 1 1) (real_constant 1 1))) == false)

val lemma_real_rounding_countermodel (u:TR.uninterpreted) (uf:TR.symbols u empty_schema)
  : Lemma (half_truth u uf (real_lt (real_constant 0 1) x_real) == true /\
           half_truth u uf (real_lt x_real (real_constant 1 1)) == true /\
           half_truth u uf (real_le x_real (real_minus (real_constant 1 1) (real_constant 1 1))) == false)

let zero_poly : A.poly = P.constant 0 1
let one_poly : A.poly = P.constant 1 1
let x_poly : A.poly = P.variable x_real

val lemma_integer_rounding_refutes_satisfiable ()
  : Lemma (P.accepts [A.weighted (1, 1) true A.Lt true zero_poly x_poly;
                      A.weighted (1, 1) true A.Lt true x_poly one_poly] == true /\
           P.accepts [A.weighted (1, 1) true A.Lt false zero_poly x_poly;
                      A.weighted (1, 1) true A.Lt false x_poly one_poly] == false /\
           A.prepare [(true, real_lt (real_constant 0 1) x_real); (true, real_lt x_real (real_constant 1 1))]
                     [(1, 1); (1, 1)] ==
             Some [A.weighted (1, 1) true A.Lt false zero_poly x_poly;
                   A.weighted (1, 1) true A.Lt false x_poly one_poly])

let real_box : func_decl = {
  decl_name = "real-box"; domain = []; range = A.real_s;
  interp = Some Z3.Datatype.Syntax.op_constructor; int_params = [0; 0; 0];
}

let is_real_box : func_decl = {
  decl_name = "is-real-box"; domain = [A.real_s]; range = bool_sort;
  interp = Some Z3.Datatype.Syntax.op_recognizer; int_params = [0; 0];
}

let real_datatype_schema : S.checked_schema =
  let s = { S.sorts = [A.real_s];
            S.cases = [{ S.constructor = real_box; S.recognizer = is_real_box; S.accessors = [] }] } in
  assert_norm (S.valid s);
  s

val lemma_real_datatype_refused ()
  : Lemma (not (RL.real_primitive real_datatype_schema) /\
           not (TR.supported real_datatype_schema))

val lemma_root_numeric_contradiction (u:TR.uninterpreted) (sch:S.checked_schema) (i:TR.interp u sch)
                                     (xs:list (bool & expr)) (cs:list A.coefficient)
  : Lemma (requires TR.root_model u sch i /\ LIN.check_numeric_contradiction sch xs cs)
          (ensures not (AR.assumptions_hold sch (TR.booleans u) (SR.root_scalars u) i xs))

let real_constant_c : expr =
  App { decl_name = "c"; domain = []; range = A.real_s; interp = None; int_params = [] } []

let real_gt (a b:expr) : expr = App RL.real_gt_decl [a; b]

let contradictory_literals : list (bool & expr) =
  [(true, real_gt real_constant_c (real_constant 0 1)); (true, real_le real_constant_c (real_constant 0 1))]

let satisfiable_literals : list (bool & expr) =
  [(true, real_lt (real_constant 0 1) real_constant_c); (true, real_lt real_constant_c (real_constant 1 1))]

val lemma_typed_check_decisions ()
  : Lemma (LIN.check_numeric_contradiction empty_schema contradictory_literals [(1, 1); (1, 1)] == true /\
           LIN.check_numeric_contradiction empty_schema satisfiable_literals [(1, 1); (1, 1)] == false /\
           LIN.check_numeric_contradiction empty_schema satisfiable_literals [(2, 3); (2, 3)] == false)

val lemma_root_refutes_contradictory (u:TR.uninterpreted) (i:TR.interp u empty_schema)
  : Lemma (requires TR.root_model u empty_schema i)
          (ensures not (AR.assumptions_hold empty_schema (TR.booleans u) (SR.root_scalars u) i
                          contradictory_literals))

val lemma_real_datatype_check_refused ()
  : Lemma (LIN.check_numeric_contradiction real_datatype_schema contradictory_literals [(1, 1); (1, 1)] == false)
