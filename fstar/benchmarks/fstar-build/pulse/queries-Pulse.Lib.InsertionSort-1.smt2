; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(set-option :global-decls false)
(set-option :smt.mbqi false)
(set-option :auto_config false)
(set-option :produce-unsat-cores true)
(set-option :model true)
(set-option :smt.case_split 3)
(set-option :smt.relevancy 2)
(set-option :rewriter.enable_der false)
(set-option :rewriter.sort_disjunctions false)
(set-option :pi.decompose_patterns false)
(set-option :smt.arith.solver 6)


(declare-sort FString)
(declare-fun FString_constr_id (FString) Int)

(declare-sort Term)
(declare-sort Universe)
(declare-fun U_zero () Universe)
(declare-fun U_succ (Universe) Universe)
(declare-fun ulevel (Universe) Int)
(declare-fun Univ (Int) Universe)
(assert (= (ulevel U_zero) 0))
(assert (forall ((u Universe)) (! (= (ulevel (U_succ u)) (+ 1 (ulevel u))) :pattern ((ulevel (U_succ u))))))
(assert (forall ((u Universe)) (! (>= (ulevel u) 0) :pattern ((ulevel u)))))
(assert (forall ((u Universe)) (! (= (Univ (ulevel u)) u) :pattern ((ulevel u)))))
(assert (forall ((i Int)) (! (implies (>= i 0) (= (ulevel (Univ i)) i)) :pattern ((Univ i)))))
(declare-fun U_max (Universe Universe) Universe)
(assert (forall ((u1 Universe) (u2 Universe))
(! (= (U_max u1 u2)
(ite (<= (ulevel u1) (ulevel u2)) u2 u1))
:pattern ((U_max u1 u2)))))
(declare-fun U_unif (Int) Universe)
(declare-fun U_unknown () Universe)
(declare-fun Term_constr_id (Term) Int)
(declare-sort Dummy_sort)
(declare-fun Dummy_value () Dummy_sort)
(declare-datatypes () ((Fuel 
(ZFuel) 
(SFuel (prec Fuel)))))
(declare-fun MaxIFuel () Fuel)
(declare-fun MaxFuel () Fuel)
(declare-fun PreType (Term) Term)
(declare-fun Valid (Term) Bool)
(declare-fun HasTypeFuel (Fuel Term Term) Bool)
(define-fun HasTypeZ ((x Term) (t Term)) Bool
(HasTypeFuel ZFuel x t))
(define-fun HasType ((x Term) (t Term)) Bool
(HasTypeFuel MaxIFuel x t))
(declare-fun IsTotFun (Term) Bool)

                ;;fuel irrelevance
(assert (forall ((f Fuel) (x Term) (t Term))
(! (= (HasTypeFuel (SFuel f) x t)
(HasTypeZ x t))
:pattern ((HasTypeFuel (SFuel f) x t)))))
(declare-fun NoHoist (Term Bool) Bool)
;;no-hoist
(assert (forall ((dummy Term) (b Bool))
(! (= (NoHoist dummy b) b)
:pattern ((NoHoist dummy b)))))
(define-fun  IsTyped ((x Term)) Bool
(exists ((t Term)) (HasTypeZ x t)))
(declare-fun ApplyTF (Term Fuel) Term)
(declare-fun ApplyTT (Term Term) Term)
(declare-fun Prec (Term Term) Bool)
(assert (forall ((x Term) (y Term) (z Term))
(! (implies (and (Prec x y) (Prec y z)) (Prec x z))
:pattern ((Prec x z) (Prec x y)))))
(assert (forall ((x Term) (y Term))
(implies (Prec x y)
(not (Prec y x)))))
(declare-fun Closure (Term) Term)
(declare-fun ConsTerm (Term Term) Term)
(declare-fun ConsFuel (Fuel Term) Term)
(declare-fun Tm_uvar (Int) Term)
(define-fun Reify ((x Term)) Term x)
(declare-fun Prims.precedes (Universe Universe Term Term Term Term) Term)
(declare-fun Range_const (Int) Term)
(declare-fun _mul (Int Int) Int)
(declare-fun _div (Int Int) Int)
(declare-fun _mod (Int Int) Int)
(declare-fun __uu__PartialApp () Term)
(assert (forall ((x Int) (y Int)) (! (= (_mul x y) (* x y)) :pattern ((_mul x y)))))
(assert (forall ((x Int) (y Int)) (! (= (_div x y) (div x y)) :pattern ((_div x y)))))
(assert (forall ((x Int) (y Int)) (! (= (_mod x y) (mod x y)) :pattern ((_mod x y)))))
(declare-fun _rmul (Real Real) Real)
(declare-fun _rdiv (Real Real) Real)
(assert (forall ((x Real) (y Real)) (! (= (_rmul x y) (* x y)) :pattern ((_rmul x y)))))
(assert (forall ((x Real) (y Real)) (! (= (_rdiv x y) (/ x y)) :pattern ((_rdiv x y)))))
(define-fun Unreachable () Bool false); <start constructor FString_const>
; Constructor
(declare-fun FString_const (Int) FString)
; Constructor distinct
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Int))
   (! (= 0 (FString_constr_id (FString_const @u0)))
    :pattern ((FString_const @u0))
    :qid constructor_distinct_FString_const))
  :named constructor_distinct_FString_const))
; Projector
(declare-fun FString_const_proj_0 (FString) Int)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Int))
   (! (= (FString_const_proj_0 (FString_const @u0)) @u0)
    :pattern ((FString_const @u0))
    :qid projection_inverse_FString_const_proj_0))
  :named projection_inverse_FString_const_proj_0))
; Discriminator definition
(define-fun is-FString_const ((__@u0 FString)) Bool
 (and (= (FString_constr_id __@u0) 0) (= __@u0 (FString_const (FString_const_proj_0 __@u0)))))
; </end constructor FString_const>
; <start constructor Tm_type>
; Constructor
(declare-fun Tm_type (Universe) Term)
; Constructor distinct
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe))
   (! (= 2 (Term_constr_id (Tm_type @u0)))
    :pattern ((Tm_type @u0))
    :qid constructor_distinct_Tm_type))
  :named constructor_distinct_Tm_type))
; Projector
(declare-fun Tm_type_0 (Term) Universe)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe))
   (! (= (Tm_type_0 (Tm_type @u0)) @u0) :pattern ((Tm_type @u0)) :qid projection_inverse_Tm_type_0))
  :named projection_inverse_Tm_type_0))
; Discriminator definition
(define-fun is-Tm_type ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 2) (= __@x0 (Tm_type (Tm_type_0 __@x0)))))
; </end constructor Tm_type>
; <start constructor Tm_arrow>
; Constructor
(declare-fun Tm_arrow (Int) Term)
; Constructor distinct
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Int))
   (! (= 3 (Term_constr_id (Tm_arrow @u0)))
    :pattern ((Tm_arrow @u0))
    :qid constructor_distinct_Tm_arrow))
  :named constructor_distinct_Tm_arrow))
; Projector
(declare-fun Tm_arrow_id (Term) Int)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Int))
   (! (= (Tm_arrow_id (Tm_arrow @u0)) @u0)
    :pattern ((Tm_arrow @u0))
    :qid projection_inverse_Tm_arrow_id))
  :named projection_inverse_Tm_arrow_id))
; Discriminator definition
(define-fun is-Tm_arrow ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 3) (= __@x0 (Tm_arrow (Tm_arrow_id __@x0)))))
; </end constructor Tm_arrow>
; <start constructor Tm_unit>
; Constructor
(declare-fun Tm_unit () Term)
; Constructor distinct
;;; Fact-ids: 
(assert (! (= 6 (Term_constr_id Tm_unit)) :named constructor_distinct_Tm_unit))
; Discriminator definition
(define-fun is-Tm_unit ((__@x0 Term)) Bool (and (= (Term_constr_id __@x0) 6) (= __@x0 Tm_unit)))
; </end constructor Tm_unit>
; <start constructor BoxInt>
; Constructor
(declare-fun BoxInt (Int) Term)
; Constructor distinct
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Int))
   (! (= 7 (Term_constr_id (BoxInt @u0))) :pattern ((BoxInt @u0)) :qid constructor_distinct_BoxInt))
  :named constructor_distinct_BoxInt))
; Projector
(declare-fun BoxInt_proj_0 (Term) Int)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Int))
   (! (= (BoxInt_proj_0 (BoxInt @u0)) @u0)
    :pattern ((BoxInt @u0))
    :qid projection_inverse_BoxInt_proj_0))
  :named projection_inverse_BoxInt_proj_0))
; Discriminator definition
(define-fun is-BoxInt ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 7) (= __@x0 (BoxInt (BoxInt_proj_0 __@x0)))))
; </end constructor BoxInt>
; <start constructor BoxBool>
; Constructor
(declare-fun BoxBool (Bool) Term)
; Constructor distinct
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Bool))
   (! (= 8 (Term_constr_id (BoxBool @u0)))
    :pattern ((BoxBool @u0))
    :qid constructor_distinct_BoxBool))
  :named constructor_distinct_BoxBool))
; Projector
(declare-fun BoxBool_proj_0 (Term) Bool)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Bool))
   (! (= (BoxBool_proj_0 (BoxBool @u0)) @u0)
    :pattern ((BoxBool @u0))
    :qid projection_inverse_BoxBool_proj_0))
  :named projection_inverse_BoxBool_proj_0))
; Discriminator definition
(define-fun is-BoxBool ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 8) (= __@x0 (BoxBool (BoxBool_proj_0 __@x0)))))
; </end constructor BoxBool>
; <start constructor BoxString>
; Constructor
(declare-fun BoxString (FString) Term)
; Constructor distinct
;;; Fact-ids: 
(assert
 (! (forall ((@u0 FString))
   (! (= 9 (Term_constr_id (BoxString @u0)))
    :pattern ((BoxString @u0))
    :qid constructor_distinct_BoxString))
  :named constructor_distinct_BoxString))
; Projector
(declare-fun BoxString_proj_0 (Term) FString)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@u0 FString))
   (! (= (BoxString_proj_0 (BoxString @u0)) @u0)
    :pattern ((BoxString @u0))
    :qid projection_inverse_BoxString_proj_0))
  :named projection_inverse_BoxString_proj_0))
; Discriminator definition
(define-fun is-BoxString ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 9) (= __@x0 (BoxString (BoxString_proj_0 __@x0)))))
; </end constructor BoxString>
; <start constructor BoxReal>
; Constructor
(declare-fun BoxReal (Real) Term)
; Constructor distinct
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Real))
   (! (= 10 (Term_constr_id (BoxReal @u0)))
    :pattern ((BoxReal @u0))
    :qid constructor_distinct_BoxReal))
  :named constructor_distinct_BoxReal))
; Projector
(declare-fun BoxReal_proj_0 (Term) Real)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Real))
   (! (= (BoxReal_proj_0 (BoxReal @u0)) @u0)
    :pattern ((BoxReal @u0))
    :qid projection_inverse_BoxReal_proj_0))
  :named projection_inverse_BoxReal_proj_0))
; Discriminator definition
(define-fun is-BoxReal ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 10) (= __@x0 (BoxReal (BoxReal_proj_0 __@x0)))))
; </end constructor BoxReal>
; <start constructor LexCons>
; Constructor
(declare-fun LexCons (Term Term Term) Term)
; Constructor distinct
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 11 (Term_constr_id (LexCons @x0 @x1 @x2)))
    :pattern ((LexCons @x0 @x1 @x2))
    :qid constructor_distinct_LexCons))
  :named constructor_distinct_LexCons))
; Projector
(declare-fun LexCons_0 (Term) Term)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (LexCons_0 (LexCons @x0 @x1 @x2)) @x0)
    :pattern ((LexCons @x0 @x1 @x2))
    :qid projection_inverse_LexCons_0))
  :named projection_inverse_LexCons_0))
; Projector
(declare-fun LexCons_1 (Term) Term)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (LexCons_1 (LexCons @x0 @x1 @x2)) @x1)
    :pattern ((LexCons @x0 @x1 @x2))
    :qid projection_inverse_LexCons_1))
  :named projection_inverse_LexCons_1))
; Projector
(declare-fun LexCons_2 (Term) Term)
; Projection inverse
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (LexCons_2 (LexCons @x0 @x1 @x2)) @x2)
    :pattern ((LexCons @x0 @x1 @x2))
    :qid projection_inverse_LexCons_2))
  :named projection_inverse_LexCons_2))
; Discriminator definition
(define-fun is-LexCons ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 11)
  (= __@x0 (LexCons (LexCons_0 __@x0) (LexCons_1 __@x0) (LexCons_2 __@x0)))))
; </end constructor LexCons>
(declare-fun Prims.precedes@tok (Universe Universe) Term)
(assert
(forall ((u0 Universe) (u1 Universe) (@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
(! (= (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Prims.precedes@tok u0 u1) @x0) @x1) @x2) @x3)
(Prims.precedes u0 u1 @x0 @x1 @x2 @x3))
:pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (Prims.precedes@tok u0 u1) @x0) @x1) @x2) @x3)))))

(define-fun is-Prims.LexCons ((t Term)) Bool 
(is-LexCons t))
(declare-fun Prims.lex_t () Term)
(declare-fun LexTop () Term)
(assert (forall ((u0 Universe) (u1 Universe) (t1 Term) (t2 Term) (x1 Term) (x2 Term) (y1 Term) (y2 Term))
(iff (Valid (Prims.precedes u0 u1 Prims.lex_t Prims.lex_t (LexCons t1 x1 x2) (LexCons t2 y1 y2)))
(or (Valid (Prims.precedes u0 u1 t1 t2 x1 y1))
(and (= x1 y1)
(Valid (Prims.precedes u0 u1 Prims.lex_t Prims.lex_t x2 y2)))))))
(assert (forall ((u0 Universe) (u1 Universe) (t1 Term) (t2 Term) (e1 Term) (e2 Term))
(! (iff (Valid (Prims.precedes u0 u1 t1 t2 e1 e2))
(Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t e1 e2)))
:pattern (Prims.precedes u0 u1 t1 t2 e1 e2))))
(assert (forall ((u0 Universe) (u1 Universe) (t1 Term) (t2 Term))
(! (iff (Valid (Prims.precedes u0 u1 Prims.lex_t Prims.lex_t t1 t2)) 
(Prec t1 t2))
:pattern ((Prims.precedes u0 u1 Prims.lex_t Prims.lex_t t1 t2)))))
(assert (forall ((u Universe) (t Term))
(! (iff (HasType (Tm_type u) t)
(= t (Tm_type (U_succ u))))
:pattern ((HasType (Tm_type u) t)))))

; Constructor
(declare-fun FStar.Order.Eq () Term)
; data constructor proxy: FStar.Order.Eq
(declare-fun FStar.Order.Eq@tok () Term)
; Constructor
(declare-fun FStar.Order.Gt () Term)
; data constructor proxy: FStar.Order.Gt
(declare-fun FStar.Order.Gt@tok () Term)
; Constructor
(declare-fun FStar.Order.Lt () Term)
; data constructor proxy: FStar.Order.Lt
(declare-fun FStar.Order.Lt@tok () Term)
(declare-fun FStar.Order.eq (Term) Term)
(declare-fun FStar.Order.le (Term) Term)
(declare-fun FStar.Order.lt (Term) Term)
; Constructor
(declare-fun FStar.Order.order () Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Base.upd (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Properties.head (Universe Term Term) Term)
(declare-fun FStar.Seq.Properties.tail (Universe Term Term) Term)
(declare-fun FStar.SizeT.fits (Term) Term)
(declare-fun FStar.SizeT.sub (Term Term) Term)
(declare-fun FStar.SizeT.t (Dummy_sort) Term)
(declare-fun FStar.SizeT.uint_to_t (Term) Term)
(declare-fun FStar.SizeT.v (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Tactics.Common.NotAListLiteral () Term)
; Constructor base
(declare-fun FStar.Stubs.Tactics.Common.NotAListLiteral@base () Term)
; Constructor
(declare-fun FStar.Stubs.Tactics.Common.SKIP () Term)
; Constructor base
(declare-fun FStar.Stubs.Tactics.Common.SKIP@base () Term)
; Constructor
(declare-fun FStar.Stubs.Tactics.Common.Stop () Term)
; Constructor base
(declare-fun FStar.Stubs.Tactics.Common.Stop@base () Term)
; Constructor
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial () Term)
; Constructor base
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial@base () Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da (Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
(declare-fun Prims.pos () Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.InsertionSort.count (Universe Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 Pulse.Lib.InsertionSort.count.fuel_instrumented
 (Fuel Universe Term Term Term Term)
 Term)
(declare-fun
 Pulse.Lib.InsertionSort.inner_invariant
 (Universe Term Term Term Term Term Term Term Term)
 Term)
(declare-fun Pulse.Lib.InsertionSort.ordered (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.InsertionSort.permutation (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.InsertionSort.sorted (Universe Term Term Term) Term)
; Constructor
(declare-fun Pulse.Lib.TotalOrder.Mktotal_order (Universe Term Term Term) Term)
; Projector
(declare-fun Pulse.Lib.TotalOrder.Mktotal_order_@0 (Term) Universe)
; Projector
(declare-fun Pulse.Lib.TotalOrder.Mktotal_order_@a (Term) Term)
; Projector
(declare-fun Pulse.Lib.TotalOrder.Mktotal_order_@compare (Term) Term)
; Projector
(declare-fun Pulse.Lib.TotalOrder.Mktotal_order_@properties (Term) Term)
(declare-fun Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare (Universe Term Term) Term)
(declare-fun Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare@tok (Universe) Term)
(declare-fun Pulse.Lib.TotalOrder.flip_order (Term) Term)
(declare-fun Pulse.Lib.TotalOrder.op_Equals_Equals_Question (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.TotalOrder.op_Greater_Equals_Question (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.TotalOrder.op_Greater_Question (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.TotalOrder.op_Less_Equals_Question (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.TotalOrder.op_Less_Question (Universe Term Term Term Term) Term)
; Constructor
(declare-fun Pulse.Lib.TotalOrder.total_order (Universe Term) Term)
; token
(declare-fun Pulse.Lib.TotalOrder.total_order@tok (Universe) Term)
(declare-fun Tm_abs_06dd0c028daeb9c8e8f862effae0c83a (Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_31cab0b54fa85c5557f8bb040fe07502 (Universe Term Term Term) Term)
(declare-fun Tm_abs_44e39ad77b8d0cefb684407c645e3f8c (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_57abf8d5f012ee215bf5392f06eb6ce1 (Universe Term Term Term Term Term Term) Term)
(declare-fun Tm_abs_6717e09731fde2fa72ae8e2d76bc0fd4 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_a0896797622617b1f209ba31d3a2f7fe (Universe Term Term Term Term) Term)
; i: Prims.nat -> Prims.GTot Prims.prop
(declare-fun Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6 () Term)
; _: 'a -> _: 'a -> order
(declare-fun Tm_arrow_27cc418849843b85d0602c792e95b965 (Term Universe) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; projectee: total_order a -> _: a -> _: a -> FStar.Order.order
(declare-fun Tm_arrow_940b2e8b2bf87db38862913c37996dce (Universe) Term)
; j: i: int{i >= 0 /\ i < Seq.length s1} -> Prims.GTot prop
(declare-fun Tm_arrow_c5405c44f5b7d9a019fe52a999b0646c (Universe Term Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_0817137556c8403efcddf9d82e1767c5 (Universe Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_207024d2522be2ff59992eb07d6dc785 (Term) Term)
(declare-fun Tm_refine_2ba3c396db0f8da46e306c3240572295 (Universe Term Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd (Universe Term Term Term) Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_7df43cb9feb536df62477b7b30ce1682 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 (Universe Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_cc0abff8026303d2626cb79040e5c59e (Universe Term Term) Term)
(declare-fun Tm_refine_d0e26b5396345241439382488d6d50cb (Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Order.Eq ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 109) (= __@x0 FStar.Order.Eq)))
; Discriminator definition
(define-fun is-FStar.Order.Gt ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 111) (= __@x0 FStar.Order.Gt)))
; Discriminator definition
(define-fun is-FStar.Order.Lt ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 107) (= __@x0 FStar.Order.Lt)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
; Discriminator definition
(define-fun is-FStar.Tactics.V2.Derived.Goal_not_trivial ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 112) (= __@x0 FStar.Tactics.V2.Derived.Goal_not_trivial)))
; Discriminator definition
(define-fun is-Pulse.Lib.TotalOrder.Mktotal_order ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 113)
  (=
   __@x0
   (Pulse.Lib.TotalOrder.Mktotal_order
    (Pulse.Lib.TotalOrder.Mktotal_order_@0 __@x0)
    (Pulse.Lib.TotalOrder.Mktotal_order_@a __@x0)
    (Pulse.Lib.TotalOrder.Mktotal_order_@compare __@x0)
    (Pulse.Lib.TotalOrder.Mktotal_order_@properties __@x0)))))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Lib.InsertionSort.count; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(9,8-9,13); use=Pulse.Lib.InsertionSort.fsti(9,8-9,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.InsertionSort.count @u0 @x1 @x2 @x3 @x4)
     (Pulse.Lib.InsertionSort.count.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3 @x4))
    :pattern ((Pulse.Lib.InsertionSort.count @u0 @x1 @x2 @x3 @x4))
    :qid @fuel_correspondence_Pulse.Lib.InsertionSort.count.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Lib.InsertionSort.count.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (= (Prims.pow2.fuel_instrumented (SFuel @u0) @x1) (Prims.pow2.fuel_instrumented ZFuel @x1))
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_Prims.pow2.fuel_instrumented))
  :named @fuel_irrelevance_Prims.pow2.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Lib.InsertionSort.count; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(9,8-9,13); use=Pulse.Lib.InsertionSort.fsti(9,8-9,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.InsertionSort.count.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
     (Pulse.Lib.InsertionSort.count.fuel_instrumented ZFuel @u1 @x2 @x3 @x4 @x5))
    :pattern ((Pulse.Lib.InsertionSort.count.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid @fuel_irrelevance_Pulse.Lib.InsertionSort.count.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Lib.InsertionSort.count.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.TotalOrder.op_Less_Question; Namespace Pulse.Lib.TotalOrder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare@tok @u0) @x1) @x2))
    :pattern ((Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare @u0 @x1 @x2))
    :qid @kick_partial_app_24973557eca791ebc11ffc4fe86ce9f7))
  :named @kick_partial_app_24973557eca791ebc11ffc4fe86ce9f7))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.TotalOrder.properties; Namespace Pulse.Lib.TotalOrder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare@tok @u0) @x1) @x2))
    :pattern ((Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare @u0 @x1 @x2))
    :qid @kick_partial_app_3fe1dccfa14d45fd25b64825825151ae))
  :named @kick_partial_app_3fe1dccfa14d45fd25b64825825151ae))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.TotalOrder.op_Less_Equals_Question; Namespace Pulse.Lib.TotalOrder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare@tok @u0) @x1) @x2))
    :pattern ((Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare @u0 @x1 @x2))
    :qid @kick_partial_app_4d35aee04b6469b79fd1b87e4fea5598))
  :named @kick_partial_app_4d35aee04b6469b79fd1b87e4fea5598))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.TotalOrder.op_Equals_Equals_Question; Namespace Pulse.Lib.TotalOrder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare@tok @u0) @x1) @x2))
    :pattern ((Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare @u0 @x1 @x2))
    :qid @kick_partial_app_5171cd51972a087f245196a07ccdcee1))
  :named @kick_partial_app_5171cd51972a087f245196a07ccdcee1))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__properties; Namespace Pulse.Lib.TotalOrder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare@tok @u0) @x1) @x2))
    :pattern ((Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare @u0 @x1 @x2))
    :qid @kick_partial_app_e3e7d72cba47101dfab37b0f9ad246a9))
  :named @kick_partial_app_e3e7d72cba47101dfab37b0f9ad246a9))
; interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6
;;; Fact-ids: Name FStar.BitVector.is_subset_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(103,13-103,16); use=FStar.BitVector.fsti(103,9-103,17)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
     (and
      ;; def=FStar.BitVector.fsti(103,13-103,16); use=FStar.BitVector.fsti(103,9-103,17)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.BitVector_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
    :qid FStar.BitVector_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
  :named FStar.BitVector_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
; interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965
;;; Fact-ids: Name FStar.Order.compare_option; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(80,34-80,66); use=FStar.Order.fst(80,22-81,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x1 @u2))
     (and
      ;; def=FStar.Order.fst(80,34-80,66); use=FStar.Order.fst(80,22-81,18)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) FStar.Order.order))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Order_interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965.1))
      (IsTotFun @x0)
      ;; def=FStar.Order.fst(80,34-80,66); use=FStar.Order.fst(80,22-81,18)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Order_interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x1 @u2)))
    :qid FStar.Order_interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965))
  :named FStar.Order_interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965))
; interpretation_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u2))
     (and
      ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Prims_interpretation_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u2)))
    :qid Prims_interpretation_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named Prims_interpretation_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; interpretation_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u1 @x2 @x3))
     (and
      ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid Prims_interpretation_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u1 @x2 @x3)))
    :qid Prims_interpretation_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named Prims_interpretation_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; interpretation_Tm_arrow_c5405c44f5b7d9a019fe52a999b0646c
;;; Fact-ids: Name Pulse.Lib.InsertionSort.ordered; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.InsertionSort.fst(35,11-35,12)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c5405c44f5b7d9a019fe52a999b0646c @u1 @x2 @x3))
     (and
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.InsertionSort.fst(35,11-35,12)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_cc0abff8026303d2626cb79040e5c59e @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.InsertionSort_interpretation_Tm_arrow_c5405c44f5b7d9a019fe52a999b0646c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c5405c44f5b7d9a019fe52a999b0646c @u1 @x2 @x3)))
    :qid Pulse.Lib.InsertionSort_interpretation_Tm_arrow_c5405c44f5b7d9a019fe52a999b0646c))
  :named Pulse.Lib.InsertionSort_interpretation_Tm_arrow_c5405c44f5b7d9a019fe52a999b0646c))
; interpretation_Tm_arrow_940b2e8b2bf87db38862913c37996dce
;;; Fact-ids: Name Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(9,6-10,26); use=Pulse.Lib.TotalOrder.fst(9,6-10,26)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_940b2e8b2bf87db38862913c37996dce @u1))
     (and
      ;; def=Pulse.Lib.TotalOrder.fst(9,6-10,26); use=Pulse.Lib.TotalOrder.fst(9,6-10,26)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.TotalOrder.total_order @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_27cc418849843b85d0602c792e95b965 @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.TotalOrder_interpretation_Tm_arrow_940b2e8b2bf87db38862913c37996dce.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.TotalOrder.fst(9,6-10,26); use=Pulse.Lib.TotalOrder.fst(9,6-10,26)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.TotalOrder_interpretation_Tm_arrow_940b2e8b2bf87db38862913c37996dce.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_940b2e8b2bf87db38862913c37996dce @u1)))
    :qid Pulse.Lib.TotalOrder_interpretation_Tm_arrow_940b2e8b2bf87db38862913c37996dce))
  :named Pulse.Lib.TotalOrder_interpretation_Tm_arrow_940b2e8b2bf87db38862913c37996dce))
; Assumption: FStar.Order.order__uu___haseq
;;; Fact-ids: Name FStar.Order.order__uu___haseq; Namespace FStar.Order
(assert
 (! (Valid (Prims.hasEq U_zero FStar.Order.order)) :named assumption_FStar.Order.order__uu___haseq))
; b2t def
;;; Fact-ids: Name Prims.b2t; Namespace Prims
(assert
 (! ;; def=Prims.fst(165,4-165,7); use=Prims.fst(165,4-165,7)
  (forall ((@x0 Term))
   (! (= (Valid (Prims.b2t @x0)) (BoxBool_proj_0 @x0)) :pattern ((Prims.b2t @x0)) :qid b2t_def))
  :named b2t_def))
; b2t typing
;;; Fact-ids: Name Prims.b2t; Namespace Prims
(assert
 (! ;; def=Prims.fst(165,4-165,7); use=Prims.fst(165,4-165,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.b2t @x0) Prims.prop))
    :pattern ((Prims.b2t @x0))
    :qid b2t_typing))
  :named b2t_typing))
; bool inversion
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Prims.bool) (is-BoxBool @x1))
    :pattern ((HasTypeFuel @u0 @x1 Prims.bool))
    :qid bool_inversion))
  :named bool_inversion))
; bool typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (forall ((@u0 Bool))
   (! (HasType (BoxBool @u0) Prims.bool) :pattern ((BoxBool @u0)) :qid bool_typing))
  :named bool_typing))
; Constructor base
;;; Fact-ids: Name FStar.Stubs.Tactics.Common.NotAListLiteral; Namespace FStar.Stubs.Tactics.Common
(assert
 (! (implies
   (is-FStar.Stubs.Tactics.Common.NotAListLiteral FStar.Stubs.Tactics.Common.NotAListLiteral)
   (= FStar.Stubs.Tactics.Common.NotAListLiteral FStar.Stubs.Tactics.Common.NotAListLiteral@base))
  :named constructor_base_FStar.Stubs.Tactics.Common.NotAListLiteral))
; Constructor base
;;; Fact-ids: Name FStar.Stubs.Tactics.Common.SKIP; Namespace FStar.Stubs.Tactics.Common
(assert
 (! (implies
   (is-FStar.Stubs.Tactics.Common.SKIP FStar.Stubs.Tactics.Common.SKIP)
   (= FStar.Stubs.Tactics.Common.SKIP FStar.Stubs.Tactics.Common.SKIP@base))
  :named constructor_base_FStar.Stubs.Tactics.Common.SKIP))
; Constructor base
;;; Fact-ids: Name FStar.Stubs.Tactics.Common.Stop; Namespace FStar.Stubs.Tactics.Common
(assert
 (! (implies
   (is-FStar.Stubs.Tactics.Common.Stop FStar.Stubs.Tactics.Common.Stop)
   (= FStar.Stubs.Tactics.Common.Stop FStar.Stubs.Tactics.Common.Stop@base))
  :named constructor_base_FStar.Stubs.Tactics.Common.Stop))
; Constructor base
;;; Fact-ids: Name FStar.Tactics.V2.Derived.Goal_not_trivial; Namespace FStar.Tactics.V2.Derived
(assert
 (! (implies
   (is-FStar.Tactics.V2.Derived.Goal_not_trivial FStar.Tactics.V2.Derived.Goal_not_trivial)
   (= FStar.Tactics.V2.Derived.Goal_not_trivial FStar.Tactics.V2.Derived.Goal_not_trivial@base))
  :named constructor_base_FStar.Tactics.V2.Derived.Goal_not_trivial))
; Constructor distinct
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= 109 (Term_constr_id FStar.Order.Eq)) :named constructor_distinct_FStar.Order.Eq))
; Constructor distinct
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= 111 (Term_constr_id FStar.Order.Gt)) :named constructor_distinct_FStar.Order.Gt))
; Constructor distinct
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= 107 (Term_constr_id FStar.Order.Lt)) :named constructor_distinct_FStar.Order.Lt))
; Constructor distinct
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= 101 (Term_constr_id FStar.Order.order)) :named constructor_distinct_FStar.Order.order))
; Constructor distinct
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Constructor distinct
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(9,4-9,5); use=FStar.SizeT.fsti(9,4-9,5)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.SizeT.t @u0)))
    :pattern ((FStar.SizeT.t @u0))
    :qid constructor_distinct_FStar.SizeT.t))
  :named constructor_distinct_FStar.SizeT.t))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.TotalOrder.total_order; Namespace Pulse.Lib.TotalOrder; Name Pulse.Lib.TotalOrder.Mktotal_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(9,6-9,17); use=Pulse.Lib.TotalOrder.fst(9,6-9,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 113 (Term_constr_id (Pulse.Lib.TotalOrder.Mktotal_order @u0 @x1 @x2 @x3)))
    :pattern ((Pulse.Lib.TotalOrder.Mktotal_order @u0 @x1 @x2 @x3))
    :qid constructor_distinct_Pulse.Lib.TotalOrder.Mktotal_order))
  :named constructor_distinct_Pulse.Lib.TotalOrder.Mktotal_order))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.TotalOrder.total_order; Namespace Pulse.Lib.TotalOrder; Name Pulse.Lib.TotalOrder.Mktotal_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(9,6-9,17); use=Pulse.Lib.TotalOrder.fst(9,6-9,17)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (Pulse.Lib.TotalOrder.total_order @u0 @x1)))
    :pattern ((Pulse.Lib.TotalOrder.total_order @u0 @x1))
    :qid constructor_distinct_Pulse.Lib.TotalOrder.total_order))
  :named constructor_distinct_Pulse.Lib.TotalOrder.total_order))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.TotalOrder.total_order; Namespace Pulse.Lib.TotalOrder; Name Pulse.Lib.TotalOrder.Mktotal_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(9,6-9,17); use=Pulse.Lib.TotalOrder.fst(9,6-9,17)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.TotalOrder.Mktotal_order @u1 @x2 @x3 @x4)
      (Pulse.Lib.TotalOrder.total_order @u1 @x5))
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x5 @u1))
      (HasTypeFuel @u0 @x4 (Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982 @u1 @x5 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.TotalOrder.Mktotal_order @u1 @x2 @x3 @x4)
       (Pulse.Lib.TotalOrder.total_order @u1 @x5)))
    :qid data_elim_Pulse.Lib.TotalOrder.Mktotal_order))
  :named data_elim_Pulse.Lib.TotalOrder.Mktotal_order))
; data constructor typing intro
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,20-19,22); use=FStar.Order.fst(19,20-19,22)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Order.Eq FStar.Order.order)
    :pattern ((HasTypeFuel @u0 FStar.Order.Eq FStar.Order.order))
    :qid data_typing_intro_FStar.Order.Eq@tok))
  :named data_typing_intro_FStar.Order.Eq@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,25-19,27); use=FStar.Order.fst(19,25-19,27)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Order.Gt FStar.Order.order)
    :pattern ((HasTypeFuel @u0 FStar.Order.Gt FStar.Order.order))
    :qid data_typing_intro_FStar.Order.Gt@tok))
  :named data_typing_intro_FStar.Order.Gt@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,15-19,17); use=FStar.Order.fst(19,15-19,17)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Order.Lt FStar.Order.order)
    :pattern ((HasTypeFuel @u0 FStar.Order.Lt FStar.Order.order))
    :qid data_typing_intro_FStar.Order.Lt@tok))
  :named data_typing_intro_FStar.Order.Lt@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.TotalOrder.total_order; Namespace Pulse.Lib.TotalOrder; Name Pulse.Lib.TotalOrder.Mktotal_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(9,6-9,17); use=Pulse.Lib.TotalOrder.fst(9,6-9,17)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x2 @u1))
      (HasTypeFuel @u0 @x4 (Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982 @u1 @x2 @x3)))
     (HasTypeFuel
      @u0
      (Pulse.Lib.TotalOrder.Mktotal_order @u1 @x2 @x3 @x4)
      (Pulse.Lib.TotalOrder.total_order @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Lib.TotalOrder.Mktotal_order @u1 @x2 @x3 @x4)
       (Pulse.Lib.TotalOrder.total_order @u1 @x2)))
    :qid data_typing_intro_Pulse.Lib.TotalOrder.Mktotal_order@tok))
  :named data_typing_intro_Pulse.Lib.TotalOrder.Mktotal_order@tok))
; Equation for Pulse.Lib.InsertionSort.inner_invariant
;;; Fact-ids: Name Pulse.Lib.InsertionSort.inner_invariant; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(74,4-74,19); use=Pulse.Lib.InsertionSort.fst(74,4-74,19)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (Pulse.Lib.InsertionSort.inner_invariant @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_and
        (Prims.b2t (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.SizeT.v @x6)))
        (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x6) (FStar.SizeT.v @x7))))
       (Prims.b2t (Prims.op_LessThan (FStar.SizeT.v @x7) (FStar.Seq.Base.length @u0 @x1 @x4))))
      (Prims.l_and
       (Prims.l_and
        (Prims.l_and
         (Prims.l_and
          (Pulse.Lib.InsertionSort.sorted
           @u0
           @x1
           @x2
           (FStar.Seq.Base.slice
            @u0
            @x1
            @x4
            (BoxInt 0)
            (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1))))
          (Pulse.Lib.InsertionSort.sorted
           @u0
           @x1
           @x2
           (FStar.Seq.Base.slice
            @u0
            @x1
            @x4
            (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1))
            (Prims.op_Addition (FStar.SizeT.v @x7) (BoxInt 1)))))
         (Pulse.Lib.InsertionSort.ordered
          @u0
          @x1
          @x2
          (FStar.Seq.Base.slice
           @u0
           @x1
           @x4
           (BoxInt 0)
           (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))
          (FStar.Seq.Base.upd
           @u0
           @x1
           (FStar.Seq.Base.slice
            @u0
            @x1
            @x4
            (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1))
            (Prims.op_Addition (FStar.SizeT.v @x7) (BoxInt 1)))
           (BoxInt 0)
           (FStar.Seq.Base.index @u0 @x1 @x4 (FStar.SizeT.v @x6)))))
        (let ((@lb9 @x8))
         (ite
          (= @lb9 (BoxBool true))
          (Prims.l_and
           (Prims.l_and
            (Prims.eq2 U_zero (FStar.SizeT.t Dummy_value) @x6 (FStar.SizeT.uint_to_t (BoxInt 0)))
            (Prims.eq2
             @u0
             @x1
             (FStar.Seq.Base.index @u0 @x1 @x4 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))
             (FStar.Seq.Base.index @u0 @x1 @x4 (FStar.SizeT.v @x6))))
           (Pulse.Lib.InsertionSort.permutation
            @u0
            @x1
            @x2
            @x3
            (FStar.Seq.Base.upd @u0 @x1 @x4 (BoxInt 0) @x5)))
          (let
            ((@lb10
              (Prims.op_Equality
               Prims.int
               (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1))
               (FStar.SizeT.v @x7))))
           (ite
            (= @lb10 (BoxBool true))
            (Prims.l_and
             (Prims.eq2
              @u0
              @x1
              (FStar.Seq.Base.index @u0 @x1 @x4 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))
              @x5)
             (Pulse.Lib.InsertionSort.permutation @u0 @x1 @x2 @x3 @x4))
            (Prims.l_and
             (Prims.eq2
              @u0
              @x1
              (FStar.Seq.Base.index @u0 @x1 @x4 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))
              (FStar.Seq.Base.index @u0 @x1 @x4 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 2))))
             (Pulse.Lib.InsertionSort.permutation
              @u0
              @x1
              @x2
              @x3
              (FStar.Seq.Base.upd @u0 @x1 @x4 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)) @x5))))))))
       (Prims.l_Forall
        U_zero
        Prims.nat
        (Tm_abs_57abf8d5f012ee215bf5392f06eb6ce1 @u0 @x1 @x4 @x6 @x7 @x2 @x5)))))
    :pattern ((Pulse.Lib.InsertionSort.inner_invariant @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid defn_equation_Pulse.Lib.InsertionSort.inner_invariant))
  :named defn_equation_Pulse.Lib.InsertionSort.inner_invariant))
; Equation for Pulse.Lib.InsertionSort.ordered
;;; Fact-ids: Name Pulse.Lib.InsertionSort.ordered; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(31,4-31,11); use=Pulse.Lib.InsertionSort.fst(31,4-31,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.InsertionSort.ordered @u0 @x1 @x2 @x3 @x4)
     (Prims.l_Forall
      U_zero
      (Tm_refine_cc0abff8026303d2626cb79040e5c59e @u0 @x1 @x3)
      (Tm_abs_a0896797622617b1f209ba31d3a2f7fe @u0 @x1 @x3 @x4 @x2)))
    :pattern ((Pulse.Lib.InsertionSort.ordered @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_Pulse.Lib.InsertionSort.ordered))
  :named defn_equation_Pulse.Lib.InsertionSort.ordered))
; Equation for Pulse.Lib.InsertionSort.permutation
;;; Fact-ids: Name Pulse.Lib.InsertionSort.permutation; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(16,4-16,15); use=Pulse.Lib.InsertionSort.fsti(16,4-16,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.InsertionSort.permutation @u0 @x1 @x2 @x3 @x4)
     (Prims.l_Forall @u0 @x1 (Tm_abs_44e39ad77b8d0cefb684407c645e3f8c @x1 @u0 @x2 @x3 @x4)))
    :pattern ((Pulse.Lib.InsertionSort.permutation @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_Pulse.Lib.InsertionSort.permutation))
  :named defn_equation_Pulse.Lib.InsertionSort.permutation))
; Equation for Pulse.Lib.InsertionSort.sorted
;;; Fact-ids: Name Pulse.Lib.InsertionSort.sorted; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(22,4-22,10); use=Pulse.Lib.InsertionSort.fsti(22,4-22,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.InsertionSort.sorted @u0 @x1 @x2 @x3)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_31cab0b54fa85c5557f8bb040fe07502 @u0 @x1 @x3 @x2)))
    :pattern ((Pulse.Lib.InsertionSort.sorted @u0 @x1 @x2 @x3))
    :qid defn_equation_Pulse.Lib.InsertionSort.sorted))
  :named defn_equation_Pulse.Lib.InsertionSort.sorted))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; equality for proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= FStar.Order.Eq@tok FStar.Order.Eq) :named equality_tok_FStar.Order.Eq@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= FStar.Order.Gt@tok FStar.Order.Gt) :named equality_tok_FStar.Order.Gt@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= FStar.Order.Lt@tok FStar.Order.Lt) :named equality_tok_FStar.Order.Lt@tok))
; Equation for FStar.Order.eq
;;; Fact-ids: Name FStar.Order.eq; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(39,4-39,6); use=FStar.Order.fst(39,4-39,6)
  (forall ((@x0 Term))
   (! (= (FStar.Order.eq @x0) (Prims.op_Equality FStar.Order.order @x0 FStar.Order.Eq@tok))
    :pattern ((FStar.Order.eq @x0))
    :qid equation_FStar.Order.eq))
  :named equation_FStar.Order.eq))
; Equation for FStar.Order.le
;;; Fact-ids: Name FStar.Order.le; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(26,4-26,6); use=FStar.Order.fst(26,4-26,6)
  (forall ((@x0 Term))
   (! (= (FStar.Order.le @x0) (Prims.op_disEquality FStar.Order.order @x0 FStar.Order.Gt@tok))
    :pattern ((FStar.Order.le @x0))
    :qid equation_FStar.Order.le))
  :named equation_FStar.Order.le))
; Equation for FStar.Order.lt
;;; Fact-ids: Name FStar.Order.lt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(36,4-36,6); use=FStar.Order.fst(36,4-36,6)
  (forall ((@x0 Term))
   (! (= (FStar.Order.lt @x0) (Prims.op_Equality FStar.Order.order @x0 FStar.Order.Lt@tok))
    :pattern ((FStar.Order.lt @x0))
    :qid equation_FStar.Order.lt))
  :named equation_FStar.Order.lt))
; Equation for FStar.Seq.Properties.head
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,4-40,8); use=FStar.Seq.Properties.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Seq.Properties.head @u0 @x1 @x2) (FStar.Seq.Base.index @u0 @x1 @x2 (BoxInt 0)))
    :pattern ((FStar.Seq.Properties.head @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.head))
  :named equation_FStar.Seq.Properties.head))
; Equation for FStar.Seq.Properties.tail
;;; Fact-ids: Name FStar.Seq.Properties.tail; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(42,4-42,8); use=FStar.Seq.Properties.fsti(42,4-42,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Seq.Properties.tail @u0 @x1 @x2)
     (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 1) (FStar.Seq.Base.length @u0 @x1 @x2)))
    :pattern ((FStar.Seq.Properties.tail @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.tail))
  :named equation_FStar.Seq.Properties.tail))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
; Equation for Prims.pure_post
;;; Fact-ids: Name Prims.pure_post; Namespace Prims
(assert
 (! ;; def=Prims.fst(282,4-282,13); use=Prims.fst(282,4-282,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.pure_post @u0 @x1) (Prims.pure_post_ @u0 @x1 Prims.l_True))
    :pattern ((Prims.pure_post @u0 @x1))
    :qid equation_Prims.pure_post))
  :named equation_Prims.pure_post))
; Equation for Prims.pure_post'
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,4-281,14); use=Prims.fst(281,4-281,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.pure_post_ @u0 @x1 @x2) (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x2 @x1))
    :pattern ((Prims.pure_post_ @u0 @x1 @x2))
    :qid equation_Prims.pure_post_))
  :named equation_Prims.pure_post_))
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for Pulse.Lib.InsertionSort.inner_invariant
;;; Fact-ids: Name Pulse.Lib.InsertionSort.inner_invariant; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(74,4-74,19); use=Pulse.Lib.InsertionSort.fst(74,4-74,19)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (Valid (Pulse.Lib.InsertionSort.inner_invariant @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     ;; def=Pulse.Lib.InsertionSort.fst(81,2-95,77); use=Pulse.Lib.InsertionSort.fst(81,2-95,77)
     (and
      ;; def=Pulse.Lib.InsertionSort.fst(81,2-81,14); use=Pulse.Lib.InsertionSort.fst(81,2-81,14)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.SizeT.v @x6)))
      ;; def=Pulse.Lib.InsertionSort.fst(82,2-82,19); use=Pulse.Lib.InsertionSort.fst(82,2-82,19)
      (< (BoxInt_proj_0 (FStar.SizeT.v @x6)) (BoxInt_proj_0 (FStar.SizeT.v @x7)))
      ;; def=Pulse.Lib.InsertionSort.fst(83,2-83,25); use=Pulse.Lib.InsertionSort.fst(83,2-83,25)
      (< (BoxInt_proj_0 (FStar.SizeT.v @x7)) (BoxInt_proj_0 (FStar.Seq.Base.length @u0 @x1 @x4)))
      ;; def=Pulse.Lib.InsertionSort.fst(88,2-88,12); use=Pulse.Lib.InsertionSort.fst(88,2-88,12)
      (Valid
       ;; def=Pulse.Lib.InsertionSort.fst(88,2-88,12); use=Pulse.Lib.InsertionSort.fst(88,2-88,12)
       (Pulse.Lib.InsertionSort.sorted
        @u0
        @x1
        @x2
        (FStar.Seq.Base.slice
         @u0
         @x1
         @x4
         (BoxInt 0)
         (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))))
      ;; def=Pulse.Lib.InsertionSort.fst(89,2-89,12); use=Pulse.Lib.InsertionSort.fst(89,2-89,12)
      (Valid
       ;; def=Pulse.Lib.InsertionSort.fst(89,2-89,12); use=Pulse.Lib.InsertionSort.fst(89,2-89,12)
       (Pulse.Lib.InsertionSort.sorted
        @u0
        @x1
        @x2
        (FStar.Seq.Base.slice
         @u0
         @x1
         @x4
         (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1))
         (Prims.op_Addition (FStar.SizeT.v @x7) (BoxInt 1)))))
      ;; def=Pulse.Lib.InsertionSort.fst(90,2-90,32); use=Pulse.Lib.InsertionSort.fst(90,2-90,32)
      (Valid
       ;; def=Pulse.Lib.InsertionSort.fst(90,2-90,32); use=Pulse.Lib.InsertionSort.fst(90,2-90,32)
       (Pulse.Lib.InsertionSort.ordered
        @u0
        @x1
        @x2
        (FStar.Seq.Base.slice
         @u0
         @x1
         @x4
         (BoxInt 0)
         (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))
        (FStar.Seq.Base.upd
         @u0
         @x1
         (FStar.Seq.Base.slice
          @u0
          @x1
          @x4
          (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1))
          (Prims.op_Addition (FStar.SizeT.v @x7) (BoxInt 1)))
         (BoxInt 0)
         (FStar.Seq.Base.index @u0 @x1 @x4 (FStar.SizeT.v @x6)))))
      (let ((@lb9 @x8))
       (ite
        (= @lb9 (BoxBool true))
        ;; def=Pulse.Lib.InsertionSort.fst(92,8-92,68); use=Pulse.Lib.InsertionSort.fst(92,8-92,68)
        (and
         ;; def=Pulse.Lib.InsertionSort.fst(92,8-92,17); use=Pulse.Lib.InsertionSort.fst(92,8-92,17)
         (= @x6 (FStar.SizeT.uint_to_t (BoxInt 0)))
         ;; def=Pulse.Lib.InsertionSort.fst(92,21-92,31); use=Pulse.Lib.InsertionSort.fst(92,21-92,31)
         (=
          (FStar.Seq.Base.index @u0 @x1 @x4 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))
          (FStar.Seq.Base.index @u0 @x1 @x4 (FStar.SizeT.v @x6)))
         ;; def=Pulse.Lib.InsertionSort.fst(92,35-92,68); use=Pulse.Lib.InsertionSort.fst(92,35-92,68)
         (Valid
          ;; def=Pulse.Lib.InsertionSort.fst(92,35-92,68); use=Pulse.Lib.InsertionSort.fst(92,35-92,68)
          (Pulse.Lib.InsertionSort.permutation
           @u0
           @x1
           @x2
           @x3
           (FStar.Seq.Base.upd @u0 @x1 @x4 (BoxInt 0) @x5))))
        (let
          ((@lb10
            (Prims.op_Equality
             Prims.int
             (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1))
             (FStar.SizeT.v @x7))))
         (ite
          (= @lb10 (BoxBool true))
          ;; def=Pulse.Lib.InsertionSort.fst(93,38-93,70); use=Pulse.Lib.InsertionSort.fst(93,38-93,70)
          (and
           ;; def=Pulse.Lib.InsertionSort.fst(93,38-93,49); use=Pulse.Lib.InsertionSort.fst(93,38-93,49)
           (=
            (FStar.Seq.Base.index @u0 @x1 @x4 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))
            @x5)
           ;; def=Pulse.Lib.InsertionSort.fst(93,53-93,70); use=Pulse.Lib.InsertionSort.fst(93,53-93,70)
           (Valid
            ;; def=Pulse.Lib.InsertionSort.fst(93,53-93,70); use=Pulse.Lib.InsertionSort.fst(93,53-93,70)
            (Pulse.Lib.InsertionSort.permutation @u0 @x1 @x2 @x3 @x4)))
          ;; def=Pulse.Lib.InsertionSort.fst(94,8-94,91); use=Pulse.Lib.InsertionSort.fst(94,8-94,91)
          (and
           ;; def=Pulse.Lib.InsertionSort.fst(94,8-94,42); use=Pulse.Lib.InsertionSort.fst(94,8-94,42)
           (=
            (FStar.Seq.Base.index @u0 @x1 @x4 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))
            (FStar.Seq.Base.index @u0 @x1 @x4 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 2))))
           ;; def=Pulse.Lib.InsertionSort.fst(94,46-94,91); use=Pulse.Lib.InsertionSort.fst(94,46-94,91)
           (Valid
            ;; def=Pulse.Lib.InsertionSort.fst(94,46-94,91); use=Pulse.Lib.InsertionSort.fst(94,46-94,91)
            (Pulse.Lib.InsertionSort.permutation
             @u0
             @x1
             @x2
             @x3
             (FStar.Seq.Base.upd @u0 @x1 @x4 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)) @x5))))))))
      ;; def=Pulse.Lib.InsertionSort.fst(95,2-95,76); use=Pulse.Lib.InsertionSort.fst(95,2-95,76)
      (forall ((@x9 Term))
       (! (implies
         (and
          (HasType @x9 Prims.nat)
          ;; def=Pulse.Lib.InsertionSort.fst(95,19-95,25); use=Pulse.Lib.InsertionSort.fst(95,19-95,25)
          (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x9))
          ;; def=Pulse.Lib.InsertionSort.fst(95,29-95,47); use=Pulse.Lib.InsertionSort.fst(95,29-95,47)
          (<
           (BoxInt_proj_0 @x9)
           (BoxInt_proj_0
            (FStar.Seq.Base.length
             @u0
             @x1
             (FStar.Seq.Base.slice
              @u0
              @x1
              @x4
              (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1))
              (Prims.op_Addition (FStar.SizeT.v @x7) (BoxInt 1)))))))
         ;; def=Pulse.Lib.InsertionSort.fst(95,52-95,75); use=Pulse.Lib.InsertionSort.fst(95,52-95,75)
         (BoxBool_proj_0
          (Pulse.Lib.TotalOrder.op_Greater_Equals_Question
           @u0
           @x1
           @x2
           (FStar.Seq.Base.index
            @u0
            @x1
            (FStar.Seq.Base.slice
             @u0
             @x1
             @x4
             (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1))
             (Prims.op_Addition (FStar.SizeT.v @x7) (BoxInt 1)))
            @x9)
           @x5)))
        :qid equation_Pulse.Lib.InsertionSort.inner_invariant.1))))
    :pattern ((Pulse.Lib.InsertionSort.inner_invariant @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid equation_Pulse.Lib.InsertionSort.inner_invariant))
  :named equation_Pulse.Lib.InsertionSort.inner_invariant))
; Equation for Pulse.Lib.InsertionSort.ordered
;;; Fact-ids: Name Pulse.Lib.InsertionSort.ordered; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(31,4-31,11); use=Pulse.Lib.InsertionSort.fst(31,4-31,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (Pulse.Lib.InsertionSort.ordered @u0 @x1 @x2 @x3 @x4))
     ;; def=Pulse.Lib.InsertionSort.fst(35,2-38,35); use=Pulse.Lib.InsertionSort.fst(35,2-38,35)
     (forall ((@x5 Term) (@x6 Term))
      (! (implies
        (and
         (HasType @x5 (Tm_refine_cc0abff8026303d2626cb79040e5c59e @u0 @x1 @x3))
         (HasType @x6 (Tm_refine_cc0abff8026303d2626cb79040e5c59e @u0 @x1 @x4))
         ;; def=Pulse.Lib.InsertionSort.fst(36,2-36,8); use=Pulse.Lib.InsertionSort.fst(36,2-36,8)
         (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x5))
         ;; def=Pulse.Lib.InsertionSort.fst(36,12-36,29); use=Pulse.Lib.InsertionSort.fst(36,12-36,29)
         (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length @u0 @x1 @x3)))
         ;; def=Pulse.Lib.InsertionSort.fst(37,2-37,8); use=Pulse.Lib.InsertionSort.fst(37,2-37,8)
         (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x6))
         ;; def=Pulse.Lib.InsertionSort.fst(37,12-37,29); use=Pulse.Lib.InsertionSort.fst(37,12-37,29)
         (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 (FStar.Seq.Base.length @u0 @x1 @x4))))
        ;; def=Pulse.Lib.InsertionSort.fst(38,2-38,35); use=Pulse.Lib.InsertionSort.fst(38,2-38,35)
        (BoxBool_proj_0
         (Pulse.Lib.TotalOrder.op_Less_Equals_Question
          @u0
          @x1
          @x2
          (FStar.Seq.Base.index @u0 @x1 @x3 @x5)
          (FStar.Seq.Base.index @u0 @x1 @x4 @x6))))
       :qid equation_Pulse.Lib.InsertionSort.ordered.1)))
    :pattern ((Pulse.Lib.InsertionSort.ordered @u0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.InsertionSort.ordered))
  :named equation_Pulse.Lib.InsertionSort.ordered))
; Equation for Pulse.Lib.InsertionSort.permutation
;;; Fact-ids: Name Pulse.Lib.InsertionSort.permutation; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(16,4-16,15); use=Pulse.Lib.InsertionSort.fsti(16,4-16,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (Pulse.Lib.InsertionSort.permutation @u0 @x1 @x2 @x3 @x4))
     ;; def=Pulse.Lib.InsertionSort.fsti(20,2-20,40); use=Pulse.Lib.InsertionSort.fsti(20,2-20,40)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 @x1)
        ;; def=Pulse.Lib.InsertionSort.fsti(20,16-20,40); use=Pulse.Lib.InsertionSort.fsti(20,16-20,40)
        (=
         (Pulse.Lib.InsertionSort.count @u0 @x1 @x2 @x5 @x3)
         (Pulse.Lib.InsertionSort.count @u0 @x1 @x2 @x5 @x4)))
       :qid equation_Pulse.Lib.InsertionSort.permutation.1)))
    :pattern ((Pulse.Lib.InsertionSort.permutation @u0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.InsertionSort.permutation))
  :named equation_Pulse.Lib.InsertionSort.permutation))
; Equation for Pulse.Lib.InsertionSort.sorted
;;; Fact-ids: Name Pulse.Lib.InsertionSort.sorted; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(22,4-22,10); use=Pulse.Lib.InsertionSort.fsti(22,4-22,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (Pulse.Lib.InsertionSort.sorted @u0 @x1 @x2 @x3))
     ;; def=Pulse.Lib.InsertionSort.fsti(26,2-27,64); use=Pulse.Lib.InsertionSort.fsti(26,2-27,64)
     (forall ((@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x4 Prims.nat)
         (HasType @x5 Prims.nat)
         ;; def=Pulse.Lib.InsertionSort.fsti(27,2-27,8); use=Pulse.Lib.InsertionSort.fsti(27,2-27,8)
         (<= (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x5))
         ;; def=Pulse.Lib.InsertionSort.fsti(27,12-27,28); use=Pulse.Lib.InsertionSort.fsti(27,12-27,28)
         (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length @u0 @x1 @x3))))
        ;; def=Pulse.Lib.InsertionSort.fsti(27,33-27,64); use=Pulse.Lib.InsertionSort.fsti(27,33-27,64)
        (BoxBool_proj_0
         (Pulse.Lib.TotalOrder.op_Less_Equals_Question
          @u0
          @x1
          @x2
          (FStar.Seq.Base.index @u0 @x1 @x3 @x4)
          (FStar.Seq.Base.index @u0 @x1 @x3 @x5))))
       :pattern ((FStar.Seq.Base.index @u0 @x1 @x3 @x4) (FStar.Seq.Base.index @u0 @x1 @x3 @x5))
       :qid equation_Pulse.Lib.InsertionSort.sorted.1)))
    :pattern ((Pulse.Lib.InsertionSort.sorted @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.InsertionSort.sorted))
  :named equation_Pulse.Lib.InsertionSort.sorted))
; Equation for Pulse.Lib.TotalOrder.flip_order
;;; Fact-ids: Name Pulse.Lib.TotalOrder.flip_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(3,4-3,14); use=Pulse.Lib.TotalOrder.fst(3,4-3,14)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.TotalOrder.flip_order @x0)
     (let ((@lb1 @x0))
      (ite
       (is-FStar.Order.Lt @lb1)
       FStar.Order.Gt@tok
       (ite
        (is-FStar.Order.Eq @lb1)
        FStar.Order.Eq@tok
        (ite (is-FStar.Order.Gt @lb1) FStar.Order.Lt@tok Tm_unit)))))
    :pattern ((Pulse.Lib.TotalOrder.flip_order @x0))
    :qid equation_Pulse.Lib.TotalOrder.flip_order))
  :named equation_Pulse.Lib.TotalOrder.flip_order))
; Equation for Pulse.Lib.TotalOrder.op_Equals_Equals_Question
;;; Fact-ids: Name Pulse.Lib.TotalOrder.op_Equals_Equals_Question; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(21,6-21,9); use=Pulse.Lib.TotalOrder.fst(21,6-21,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.TotalOrder.op_Equals_Equals_Question @u0 @x1 @x2 @x3 @x4)
     (FStar.Order.eq
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare@tok @u0) @x1)
         @x2)
        @x3)
       @x4)))
    :pattern ((Pulse.Lib.TotalOrder.op_Equals_Equals_Question @u0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.TotalOrder.op_Equals_Equals_Question))
  :named equation_Pulse.Lib.TotalOrder.op_Equals_Equals_Question))
; Equation for Pulse.Lib.TotalOrder.op_Greater_Equals_Question
;;; Fact-ids: Name Pulse.Lib.TotalOrder.op_Greater_Equals_Question; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(22,7-22,9); use=Pulse.Lib.TotalOrder.fst(22,7-22,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.TotalOrder.op_Greater_Equals_Question @u0 @x1 @x2 @x3 @x4)
     (Prims.op_Negation (Pulse.Lib.TotalOrder.op_Less_Question @u0 @x1 @x2 @x3 @x4)))
    :pattern ((Pulse.Lib.TotalOrder.op_Greater_Equals_Question @u0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.TotalOrder.op_Greater_Equals_Question))
  :named equation_Pulse.Lib.TotalOrder.op_Greater_Equals_Question))
; Equation for Pulse.Lib.TotalOrder.op_Greater_Question
;;; Fact-ids: Name Pulse.Lib.TotalOrder.op_Greater_Question; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(20,7-20,8); use=Pulse.Lib.TotalOrder.fst(20,7-20,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.TotalOrder.op_Greater_Question @u0 @x1 @x2 @x3 @x4)
     (Prims.op_Negation (Pulse.Lib.TotalOrder.op_Less_Equals_Question @u0 @x1 @x2 @x3 @x4)))
    :pattern ((Pulse.Lib.TotalOrder.op_Greater_Question @u0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.TotalOrder.op_Greater_Question))
  :named equation_Pulse.Lib.TotalOrder.op_Greater_Question))
; Equation for Pulse.Lib.TotalOrder.op_Less_Equals_Question
;;; Fact-ids: Name Pulse.Lib.TotalOrder.op_Less_Equals_Question; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(19,6-19,9); use=Pulse.Lib.TotalOrder.fst(19,6-19,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.TotalOrder.op_Less_Equals_Question @u0 @x1 @x2 @x3 @x4)
     (FStar.Order.le
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare@tok @u0) @x1)
         @x2)
        @x3)
       @x4)))
    :pattern ((Pulse.Lib.TotalOrder.op_Less_Equals_Question @u0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.TotalOrder.op_Less_Equals_Question))
  :named equation_Pulse.Lib.TotalOrder.op_Less_Equals_Question))
; Equation for Pulse.Lib.TotalOrder.op_Less_Question
;;; Fact-ids: Name Pulse.Lib.TotalOrder.op_Less_Question; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(18,6-18,8); use=Pulse.Lib.TotalOrder.fst(18,6-18,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.TotalOrder.op_Less_Question @u0 @x1 @x2 @x3 @x4)
     (FStar.Order.lt
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare@tok @u0) @x1)
         @x2)
        @x3)
       @x4)))
    :pattern ((Pulse.Lib.TotalOrder.op_Less_Question @u0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.TotalOrder.op_Less_Question))
  :named equation_Pulse.Lib.TotalOrder.op_Less_Question))
; Equation for fuel-instrumented recursive function: Prims.pow2
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasType @x1 Prims.nat)
     (=
      (Prims.pow2.fuel_instrumented (SFuel @u0) @x1)
      (let ((@lb2 @x1))
       (ite
        (= @lb2 (BoxInt 0))
        (BoxInt 1)
        (Prims.op_Star
         (BoxInt 2)
         (Prims.pow2.fuel_instrumented @u0 (Prims.op_Subtraction @x1 (BoxInt 1))))))))
    :weight 0
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid equation_with_fuel_Prims.pow2.fuel_instrumented))
  :named equation_with_fuel_Prims.pow2.fuel_instrumented))
; Equation for fuel-instrumented recursive function: Pulse.Lib.InsertionSort.count
;;; Fact-ids: Name Pulse.Lib.InsertionSort.count; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(9,8-9,13); use=Pulse.Lib.InsertionSort.fsti(9,8-9,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Pulse.Lib.TotalOrder.total_order @u1 @x2))
      (HasType @x4 @x2)
      (HasType @x5 (FStar.Seq.Base.seq @u1 @x2)))
     (=
      (Pulse.Lib.InsertionSort.count.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
      (let ((@lb6 (Prims.op_Equality Prims.int (FStar.Seq.Base.length @u1 @x2 @x5) (BoxInt 0))))
       (ite
        (= @lb6 (BoxBool true))
        (BoxInt 0)
        (let
          ((@lb7
            (Pulse.Lib.TotalOrder.op_Equals_Equals_Question
             @u1
             @x2
             @x3
             (FStar.Seq.Properties.head @u1 @x2 @x5)
             @x4)))
         (ite
          (= @lb7 (BoxBool true))
          (Prims.op_Addition
           (BoxInt 1)
           (Pulse.Lib.InsertionSort.count.fuel_instrumented
            @u0
            @u1
            @x2
            @x3
            @x4
            (FStar.Seq.Properties.tail @u1 @x2 @x5)))
          (Pulse.Lib.InsertionSort.count.fuel_instrumented
           @u0
           @u1
           @x2
           @x3
           @x4
           (FStar.Seq.Properties.tail @u1 @x2 @x5))))))))
    :weight 0
    :pattern ((Pulse.Lib.InsertionSort.count.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid equation_with_fuel_Pulse.Lib.InsertionSort.count.fuel_instrumented))
  :named equation_with_fuel_Pulse.Lib.InsertionSort.count.fuel_instrumented))
; fresh token
;;; Fact-ids: Name Pulse.Lib.TotalOrder.total_order; Namespace Pulse.Lib.TotalOrder; Name Pulse.Lib.TotalOrder.Mktotal_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! (forall ((@u0 Universe))
   (! (= 104 (Term_constr_id (Pulse.Lib.TotalOrder.total_order@tok @u0)))
    :pattern ((Pulse.Lib.TotalOrder.total_order@tok @u0))
    :qid fresh_token_Pulse.Lib.TotalOrder.total_order@tok))
  :named fresh_token_Pulse.Lib.TotalOrder.total_order@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,5-19,10); use=FStar.Order.fst(19,5-19,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Order.order)
     (or (is-FStar.Order.Lt @x1) (is-FStar.Order.Eq @x1) (is-FStar.Order.Gt @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Order.order))
    :qid fuel_guarded_inversion_FStar.Order.order))
  :named fuel_guarded_inversion_FStar.Order.order))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.TotalOrder.total_order; Namespace Pulse.Lib.TotalOrder; Name Pulse.Lib.TotalOrder.Mktotal_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(9,6-9,17); use=Pulse.Lib.TotalOrder.fst(9,6-9,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Pulse.Lib.TotalOrder.total_order @u2 @x3))
     (and
      (is-Pulse.Lib.TotalOrder.Mktotal_order @x1)
      (= @u2 (Pulse.Lib.TotalOrder.Mktotal_order_@0 @x1))
      (= @x3 (Pulse.Lib.TotalOrder.Mktotal_order_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Pulse.Lib.TotalOrder.total_order @u2 @x3)))
    :qid fuel_guarded_inversion_Pulse.Lib.TotalOrder.total_order))
  :named fuel_guarded_inversion_Pulse.Lib.TotalOrder.total_order))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_Pulse.Lib.Core.slprop))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_emp; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Pulse.Lib.Core.timeless_emp
   (Prims.squash (Pulse.Lib.Core.timeless (Pulse.Lib.Core.emp Dummy_value))))
  :named function_token_typing_Pulse.Lib.Core.timeless_emp))
; function token typing
;;; Fact-ids: Name Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(10,2-10,9); use=Pulse.Lib.TotalOrder.fst(10,2-10,9)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare@tok @u0)
     (Tm_arrow_940b2e8b2bf87db38862913c37996dce @u0))
    :pattern ((Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare@tok @u0))
    :qid function_token_typing_Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare))
  :named function_token_typing_Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare))
; haseq for Tm_refine_0817137556c8403efcddf9d82e1767c5
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(117,46-117,67); use=FStar.Seq.Base.fsti(117,46-117,67)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2))))
    :qid haseqTm_refine_0817137556c8403efcddf9d82e1767c5))
  :named haseqTm_refine_0817137556c8403efcddf9d82e1767c5))
; haseq for Tm_refine_0ce91af3d6762ea7d913b870f9e33a01
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1))))
    :qid haseqTm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named haseqTm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; haseq for Tm_refine_160fe7faad9a466b3cae8455bac5be60
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))))
    :qid haseqTm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named haseqTm_refine_160fe7faad9a466b3cae8455bac5be60))
; haseq for Tm_refine_1628fa8159c35bdaa68f121a383a6a00
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2))))
    :qid haseqTm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named haseqTm_refine_1628fa8159c35bdaa68f121a383a6a00))
; haseq for Tm_refine_1ba8fd8bb363097813064c67740b2de5
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2))))
    :qid haseqTm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named haseqTm_refine_1ba8fd8bb363097813064c67740b2de5))
; haseq for Tm_refine_207024d2522be2ff59992eb07d6dc785
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,30-38,31); use=FStar.SizeT.fsti(38,30-38,31)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.SizeT.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x0))))
    :qid haseqTm_refine_207024d2522be2ff59992eb07d6dc785))
  :named haseqTm_refine_207024d2522be2ff59992eb07d6dc785))
; haseq for Tm_refine_2ba3c396db0f8da46e306c3240572295
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(276,53-276,82); use=FStar.Seq.Properties.fsti(276,53-276,82)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2ba3c396db0f8da46e306c3240572295))
  :named haseqTm_refine_2ba3c396db0f8da46e306c3240572295))
; haseq for Tm_refine_2de20c066034c13bf76e9c0b94f4806c
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))))
    :qid haseqTm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named haseqTm_refine_2de20c066034c13bf76e9c0b94f4806c))
; haseq for Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1))))
    :qid haseqTm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named haseqTm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named haseqTm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; haseq for Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(143,74-143,101); use=FStar.Seq.Base.fsti(143,74-143,101)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
  :named haseqTm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
; haseq for Tm_refine_7df43cb9feb536df62477b7b30ce1682
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_7df43cb9feb536df62477b7b30ce1682))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1))))
    :qid haseqTm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named haseqTm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
; haseq for Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named haseqTm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
; haseq for Tm_refine_cc0abff8026303d2626cb79040e5c59e
;;; Fact-ids: Name Pulse.Lib.InsertionSort.ordered; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.InsertionSort.fst(38,6-38,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cc0abff8026303d2626cb79040e5c59e @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cc0abff8026303d2626cb79040e5c59e @u0 @x1 @x2))))
    :qid haseqTm_refine_cc0abff8026303d2626cb79040e5c59e))
  :named haseqTm_refine_cc0abff8026303d2626cb79040e5c59e))
; haseq for Tm_refine_d0e26b5396345241439382488d6d50cb
;;; Fact-ids: Name FStar.SizeT.sub; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(119,24-119,25); use=FStar.SizeT.fsti(119,24-119,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d0e26b5396345241439382488d6d50cb @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.SizeT.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d0e26b5396345241439382488d6d50cb @x0 @x1))))
    :qid haseqTm_refine_d0e26b5396345241439382488d6d50cb))
  :named haseqTm_refine_d0e26b5396345241439382488d6d50cb))
; haseq for Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2))))
    :qid haseqTm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named haseqTm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; haseq for Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982
;;; Fact-ids: Name Pulse.Lib.TotalOrder.total_order; Namespace Pulse.Lib.TotalOrder; Name Pulse.Lib.TotalOrder.Mktotal_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(11,22-15,3); use=Pulse.Lib.TotalOrder.fst(11,22-15,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982 @u0 @x1 @x2))))
    :qid haseqTm_refine_d7ac964e93ed768e3b6dc5dc2457c982))
  :named haseqTm_refine_d7ac964e93ed768e3b6dc5dc2457c982))
; int inversion
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Prims.int) (is-BoxInt @x1))
    :pattern ((HasTypeFuel @u0 @x1 Prims.int))
    :qid int_inversion))
  :named int_inversion))
; int typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (forall ((@u0 Int)) (! (HasType (BoxInt @u0) Prims.int) :pattern ((BoxInt @u0)) :qid int_typing))
  :named int_typing))
; interpretation_Tm_abs_06dd0c028daeb9c8e8f862effae0c83a
;;; Fact-ids: Name Pulse.Lib.InsertionSort.ordered; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(35,11-38,35); use=Pulse.Lib.InsertionSort.fst(35,11-38,35)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_06dd0c028daeb9c8e8f862effae0c83a @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (Prims.l_imp
      (Prims.l_and
       (Prims.l_and
        (Prims.l_and
         (Prims.b2t (Prims.op_LessThanOrEqual (BoxInt 0) @x4))
         (Prims.b2t (Prims.op_LessThan @x4 (FStar.Seq.Base.length @u1 @x2 @x5))))
        (Prims.b2t (Prims.op_LessThanOrEqual (BoxInt 0) @x0)))
       (Prims.b2t (Prims.op_LessThan @x0 (FStar.Seq.Base.length @u1 @x2 @x3))))
      (Prims.b2t
       (Pulse.Lib.TotalOrder.op_Less_Equals_Question
        @u1
        @x2
        @x6
        (FStar.Seq.Base.index @u1 @x2 @x5 @x4)
        (FStar.Seq.Base.index @u1 @x2 @x3 @x0)))))
    :pattern ((ApplyTT (Tm_abs_06dd0c028daeb9c8e8f862effae0c83a @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_06dd0c028daeb9c8e8f862effae0c83a))
  :named interpretation_Tm_abs_06dd0c028daeb9c8e8f862effae0c83a))
; interpretation_Tm_abs_31cab0b54fa85c5557f8bb040fe07502
;;; Fact-ids: Name Pulse.Lib.InsertionSort.sorted; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(26,9-27,64); use=Pulse.Lib.InsertionSort.fsti(26,9-27,64)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_31cab0b54fa85c5557f8bb040fe07502 @u1 @x2 @x3 @x4) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_6717e09731fde2fa72ae8e2d76bc0fd4 @x0 @u1 @x2 @x3 @x4)))
    :pattern ((ApplyTT (Tm_abs_31cab0b54fa85c5557f8bb040fe07502 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_31cab0b54fa85c5557f8bb040fe07502))
  :named interpretation_Tm_abs_31cab0b54fa85c5557f8bb040fe07502))
; interpretation_Tm_abs_44e39ad77b8d0cefb684407c645e3f8c
;;; Fact-ids: Name Pulse.Lib.InsertionSort.permutation; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(20,2-20,40); use=Pulse.Lib.InsertionSort.fsti(20,2-20,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_44e39ad77b8d0cefb684407c645e3f8c @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.eq2
      U_zero
      Prims.nat
      (Pulse.Lib.InsertionSort.count @u2 @x1 @x3 @x0 @x4)
      (Pulse.Lib.InsertionSort.count @u2 @x1 @x3 @x0 @x5)))
    :pattern ((ApplyTT (Tm_abs_44e39ad77b8d0cefb684407c645e3f8c @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_44e39ad77b8d0cefb684407c645e3f8c))
  :named interpretation_Tm_abs_44e39ad77b8d0cefb684407c645e3f8c))
; interpretation_Tm_abs_57abf8d5f012ee215bf5392f06eb6ce1
;;; Fact-ids: Name Pulse.Lib.InsertionSort.inner_invariant; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(95,2-95,76); use=Pulse.Lib.InsertionSort.fst(95,2-95,76)
  (forall
    ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_57abf8d5f012ee215bf5392f06eb6ce1 @u1 @x2 @x3 @x4 @x5 @x6 @x7) @x0)
     (Prims.l_imp
      (Prims.l_and
       (Prims.b2t (Prims.op_LessThanOrEqual (BoxInt 0) @x0))
       (Prims.b2t
        (Prims.op_LessThan
         @x0
         (FStar.Seq.Base.length
          @u1
          @x2
          (FStar.Seq.Base.slice
           @u1
           @x2
           @x3
           (Prims.op_Addition (FStar.SizeT.v @x4) (BoxInt 1))
           (Prims.op_Addition (FStar.SizeT.v @x5) (BoxInt 1)))))))
      (Prims.b2t
       (Pulse.Lib.TotalOrder.op_Greater_Equals_Question
        @u1
        @x2
        @x6
        (FStar.Seq.Base.index
         @u1
         @x2
         (FStar.Seq.Base.slice
          @u1
          @x2
          @x3
          (Prims.op_Addition (FStar.SizeT.v @x4) (BoxInt 1))
          (Prims.op_Addition (FStar.SizeT.v @x5) (BoxInt 1)))
         @x0)
        @x7))))
    :pattern ((ApplyTT (Tm_abs_57abf8d5f012ee215bf5392f06eb6ce1 @u1 @x2 @x3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_57abf8d5f012ee215bf5392f06eb6ce1))
  :named interpretation_Tm_abs_57abf8d5f012ee215bf5392f06eb6ce1))
; interpretation_Tm_abs_6717e09731fde2fa72ae8e2d76bc0fd4
;;; Fact-ids: Name Pulse.Lib.InsertionSort.sorted; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(26,9-27,64); use=Pulse.Lib.InsertionSort.fsti(26,9-27,64)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_6717e09731fde2fa72ae8e2d76bc0fd4 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.l_and
       (Prims.b2t (Prims.op_LessThanOrEqual @x1 @x0))
       (Prims.b2t (Prims.op_LessThan @x0 (FStar.Seq.Base.length @u2 @x3 @x4))))
      (Prims.b2t
       (Pulse.Lib.TotalOrder.op_Less_Equals_Question
        @u2
        @x3
        @x5
        (FStar.Seq.Base.index @u2 @x3 @x4 @x1)
        (FStar.Seq.Base.index @u2 @x3 @x4 @x0)))))
    :pattern ((ApplyTT (Tm_abs_6717e09731fde2fa72ae8e2d76bc0fd4 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_6717e09731fde2fa72ae8e2d76bc0fd4))
  :named interpretation_Tm_abs_6717e09731fde2fa72ae8e2d76bc0fd4))
; interpretation_Tm_abs_a0896797622617b1f209ba31d3a2f7fe
;;; Fact-ids: Name Pulse.Lib.InsertionSort.ordered; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(35,11-38,35); use=Pulse.Lib.InsertionSort.fst(35,11-38,35)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_a0896797622617b1f209ba31d3a2f7fe @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.l_Forall
      U_zero
      (Tm_refine_cc0abff8026303d2626cb79040e5c59e @u1 @x2 @x4)
      (Tm_abs_06dd0c028daeb9c8e8f862effae0c83a @u1 @x2 @x4 @x0 @x3 @x5)))
    :pattern ((ApplyTT (Tm_abs_a0896797622617b1f209ba31d3a2f7fe @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_a0896797622617b1f209ba31d3a2f7fe))
  :named interpretation_Tm_abs_a0896797622617b1f209ba31d3a2f7fe))
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (HasType FStar.Order.order (Tm_type U_zero)) :named kinding_FStar.Order.order@tok))
;;; Fact-ids: Name Pulse.Lib.TotalOrder.total_order; Namespace Pulse.Lib.TotalOrder; Name Pulse.Lib.TotalOrder.Mktotal_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! (and
   ;; def=Pulse.Lib.TotalOrder.fst(9,6-9,17); use=Pulse.Lib.TotalOrder.fst(9,6-9,17)
   (forall ((@u0 Universe))
    (! (IsTotFun (Pulse.Lib.TotalOrder.total_order@tok @u0))
     :pattern ((Pulse.Lib.TotalOrder.total_order@tok @u0))
     :qid kinding_Pulse.Lib.TotalOrder.total_order@tok))
   ;; def=Pulse.Lib.TotalOrder.fst(9,6-9,17); use=Pulse.Lib.TotalOrder.fst(9,6-9,17)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (Pulse.Lib.TotalOrder.total_order @u0 @x1) (Tm_type @u0)))
     :pattern ((Pulse.Lib.TotalOrder.total_order @u0 @x1))
     :qid kinding_Pulse.Lib.TotalOrder.total_order@tok.1)))
  :named kinding_Pulse.Lib.TotalOrder.total_order@tok))
; kinding_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6
;;; Fact-ids: Name FStar.BitVector.is_subset_vec; Namespace FStar.BitVector
(assert
 (! (HasType Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6 (Tm_type U_zero))
  :named kinding_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
; kinding_Tm_arrow_27cc418849843b85d0602c792e95b965
;;; Fact-ids: Name FStar.Order.compare_option; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(80,34-80,66); use=FStar.Order.fst(80,22-81,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_27cc418849843b85d0602c792e95b965 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_27cc418849843b85d0602c792e95b965 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_27cc418849843b85d0602c792e95b965))
  :named kinding_Tm_arrow_27cc418849843b85d0602c792e95b965))
; kinding_Tm_arrow_940b2e8b2bf87db38862913c37996dce
;;; Fact-ids: Name Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(9,6-10,26); use=Pulse.Lib.TotalOrder.fst(9,6-10,26)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_940b2e8b2bf87db38862913c37996dce @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_940b2e8b2bf87db38862913c37996dce @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_940b2e8b2bf87db38862913c37996dce))
  :named kinding_Tm_arrow_940b2e8b2bf87db38862913c37996dce))
; kinding_Tm_arrow_c5405c44f5b7d9a019fe52a999b0646c
;;; Fact-ids: Name Pulse.Lib.InsertionSort.ordered; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.InsertionSort.fst(35,11-35,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_c5405c44f5b7d9a019fe52a999b0646c @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c5405c44f5b7d9a019fe52a999b0646c @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c5405c44f5b7d9a019fe52a999b0646c))
  :named kinding_Tm_arrow_c5405c44f5b7d9a019fe52a999b0646c))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name Pulse.Lib.InsertionSort.inner_invariant; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(95,2-95,76); use=Pulse.Lib.InsertionSort.fst(95,2-95,76)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       Prims.nat
       (Tm_abs_57abf8d5f012ee215bf5392f06eb6ce1 @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
     ;; def=Pulse.Lib.InsertionSort.fst(95,2-95,76); use=Pulse.Lib.InsertionSort.fst(95,2-95,76)
     (forall ((@x7 Term))
      (! (implies
        (and
         (HasType @x7 Prims.nat)
         ;; def=Pulse.Lib.InsertionSort.fst(95,19-95,25); use=Pulse.Lib.InsertionSort.fst(95,19-95,25)
         (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x7))
         ;; def=Pulse.Lib.InsertionSort.fst(95,29-95,47); use=Pulse.Lib.InsertionSort.fst(95,29-95,47)
         (<
          (BoxInt_proj_0 @x7)
          (BoxInt_proj_0
           (FStar.Seq.Base.length
            @u0
            @x1
            (FStar.Seq.Base.slice
             @u0
             @x1
             @x2
             (Prims.op_Addition (FStar.SizeT.v @x3) (BoxInt 1))
             (Prims.op_Addition (FStar.SizeT.v @x4) (BoxInt 1)))))))
        ;; def=Pulse.Lib.InsertionSort.fst(95,52-95,75); use=Pulse.Lib.InsertionSort.fst(95,52-95,75)
        (BoxBool_proj_0
         (Pulse.Lib.TotalOrder.op_Greater_Equals_Question
          @u0
          @x1
          @x5
          (FStar.Seq.Base.index
           @u0
           @x1
           (FStar.Seq.Base.slice
            @u0
            @x1
            @x2
            (Prims.op_Addition (FStar.SizeT.v @x3) (BoxInt 1))
            (Prims.op_Addition (FStar.SizeT.v @x4) (BoxInt 1)))
           @x7)
          @x6)))
       :qid l_quant_interp_4efb19bcc5fd76ac9785da69e0246bd6.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        Prims.nat
        (Tm_abs_57abf8d5f012ee215bf5392f06eb6ce1 @u0 @x1 @x2 @x3 @x4 @x5 @x6))))
    :qid l_quant_interp_4efb19bcc5fd76ac9785da69e0246bd6))
  :named l_quant_interp_4efb19bcc5fd76ac9785da69e0246bd6))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name Pulse.Lib.InsertionSort.ordered; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(35,2-38,35); use=Pulse.Lib.InsertionSort.fst(35,2-38,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Tm_refine_cc0abff8026303d2626cb79040e5c59e @u0 @x1 @x2)
       (Tm_abs_a0896797622617b1f209ba31d3a2f7fe @u0 @x1 @x2 @x3 @x4)))
     ;; def=Pulse.Lib.InsertionSort.fst(35,2-38,35); use=Pulse.Lib.InsertionSort.fst(35,2-38,35)
     (forall ((@x5 Term) (@x6 Term))
      (! (implies
        (and
         (HasType @x5 (Tm_refine_cc0abff8026303d2626cb79040e5c59e @u0 @x1 @x2))
         (HasType @x6 (Tm_refine_cc0abff8026303d2626cb79040e5c59e @u0 @x1 @x3))
         ;; def=Pulse.Lib.InsertionSort.fst(36,2-36,8); use=Pulse.Lib.InsertionSort.fst(36,2-36,8)
         (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x5))
         ;; def=Pulse.Lib.InsertionSort.fst(36,12-36,29); use=Pulse.Lib.InsertionSort.fst(36,12-36,29)
         (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length @u0 @x1 @x2)))
         ;; def=Pulse.Lib.InsertionSort.fst(37,2-37,8); use=Pulse.Lib.InsertionSort.fst(37,2-37,8)
         (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x6))
         ;; def=Pulse.Lib.InsertionSort.fst(37,12-37,29); use=Pulse.Lib.InsertionSort.fst(37,12-37,29)
         (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 (FStar.Seq.Base.length @u0 @x1 @x3))))
        ;; def=Pulse.Lib.InsertionSort.fst(38,2-38,35); use=Pulse.Lib.InsertionSort.fst(38,2-38,35)
        (BoxBool_proj_0
         (Pulse.Lib.TotalOrder.op_Less_Equals_Question
          @u0
          @x1
          @x4
          (FStar.Seq.Base.index @u0 @x1 @x2 @x5)
          (FStar.Seq.Base.index @u0 @x1 @x3 @x6))))
       :qid l_quant_interp_775d6b628f75e3d031fce556371e2d38.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Tm_refine_cc0abff8026303d2626cb79040e5c59e @u0 @x1 @x2)
        (Tm_abs_a0896797622617b1f209ba31d3a2f7fe @u0 @x1 @x2 @x3 @x4))))
    :qid l_quant_interp_775d6b628f75e3d031fce556371e2d38))
  :named l_quant_interp_775d6b628f75e3d031fce556371e2d38))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name Pulse.Lib.InsertionSort.sorted; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(26,2-27,64); use=Pulse.Lib.InsertionSort.fsti(26,2-27,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.l_Forall U_zero Prims.nat (Tm_abs_31cab0b54fa85c5557f8bb040fe07502 @u0 @x1 @x2 @x3)))
     ;; def=Pulse.Lib.InsertionSort.fsti(26,2-27,64); use=Pulse.Lib.InsertionSort.fsti(26,2-27,64)
     (forall ((@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x4 Prims.nat)
         (HasType @x5 Prims.nat)
         ;; def=Pulse.Lib.InsertionSort.fsti(27,2-27,8); use=Pulse.Lib.InsertionSort.fsti(27,2-27,8)
         (<= (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x5))
         ;; def=Pulse.Lib.InsertionSort.fsti(27,12-27,28); use=Pulse.Lib.InsertionSort.fsti(27,12-27,28)
         (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length @u0 @x1 @x2))))
        ;; def=Pulse.Lib.InsertionSort.fsti(27,33-27,64); use=Pulse.Lib.InsertionSort.fsti(27,33-27,64)
        (BoxBool_proj_0
         (Pulse.Lib.TotalOrder.op_Less_Equals_Question
          @u0
          @x1
          @x3
          (FStar.Seq.Base.index @u0 @x1 @x2 @x4)
          (FStar.Seq.Base.index @u0 @x1 @x2 @x5))))
       :pattern ((FStar.Seq.Base.index @u0 @x1 @x2 @x4) (FStar.Seq.Base.index @u0 @x1 @x2 @x5))
       :qid l_quant_interp_af213b06da109e708c1ce8373f545d4e.1)))
    :pattern
     ((Valid
       (Prims.l_Forall U_zero Prims.nat (Tm_abs_31cab0b54fa85c5557f8bb040fe07502 @u0 @x1 @x2 @x3))))
    :qid l_quant_interp_af213b06da109e708c1ce8373f545d4e))
  :named l_quant_interp_af213b06da109e708c1ce8373f545d4e))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name Pulse.Lib.InsertionSort.permutation; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(20,2-20,40); use=Pulse.Lib.InsertionSort.fsti(20,2-20,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_44e39ad77b8d0cefb684407c645e3f8c @x1 @u0 @x2 @x3 @x4)))
     ;; def=Pulse.Lib.InsertionSort.fsti(20,2-20,40); use=Pulse.Lib.InsertionSort.fsti(20,2-20,40)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 @x1)
        ;; def=Pulse.Lib.InsertionSort.fsti(20,16-20,40); use=Pulse.Lib.InsertionSort.fsti(20,16-20,40)
        (=
         (Pulse.Lib.InsertionSort.count @u0 @x1 @x2 @x5 @x3)
         (Pulse.Lib.InsertionSort.count @u0 @x1 @x2 @x5 @x4)))
       :qid l_quant_interp_ef3c6dd2495712ee1c900973a153538a.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_44e39ad77b8d0cefb684407c645e3f8c @x1 @u0 @x2 @x3 @x4))))
    :qid l_quant_interp_ef3c6dd2495712ee1c900973a153538a))
  :named l_quant_interp_ef3c6dd2495712ee1c900973a153538a))
; Lemma: FStar.Int.pow2_values
;;; Fact-ids: Name FStar.Int.pow2_values; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.Int.fsti(27,11-27,14); use=FStar.Int.fsti(27,11-27,14)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.Int.fsti(28,11-28,14); use=FStar.Int.fsti(28,11-28,14)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.Int.fsti(29,11-29,16); use=FStar.Int.fsti(29,11-29,16)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.Int.fsti(30,11-30,18); use=FStar.Int.fsti(30,11-30,18)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.Int.fsti(31,11-31,23); use=FStar.Int.fsti(31,11-31,23)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.Int.fsti(32,11-32,23); use=FStar.Int.fsti(32,11-32,23)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.Int.fsti(33,11-33,32); use=FStar.Int.fsti(33,11-33,32)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (implies
              (= @lb1 (BoxInt 64))
              ;; def=FStar.Int.fsti(34,11-34,33); use=FStar.Int.fsti(34,11-34,33)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.Int.pow2_values))
  :named lemma_FStar.Int.pow2_values))
; Lemma: FStar.Seq.Base.hasEq_lemma
;;; Fact-ids: Name FStar.Seq.Base.hasEq_lemma; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      ;; def=FStar.Seq.Base.fsti(163,43-163,52); use=FStar.Seq.Base.fsti(163,43-163,52)
      (Valid
       ;; def=FStar.Seq.Base.fsti(163,43-163,52); use=FStar.Seq.Base.fsti(163,43-163,52)
       (Prims.hasEq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(163,63-163,78); use=FStar.Seq.Base.fsti(163,63-163,78)
     (Valid
      ;; def=FStar.Seq.Base.fsti(163,63-163,78); use=FStar.Seq.Base.fsti(163,63-163,78)
      (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1)))
    :qid lemma_FStar.Seq.Base.hasEq_lemma))
  :named lemma_FStar.Seq.Base.hasEq_lemma))
; Lemma: FStar.Seq.Base.lemma_index_slice
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x4 @x3)))
     ;; def=FStar.Seq.Base.fsti(160,11-160,53); use=FStar.Seq.Base.fsti(160,11-160,53)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5)
      (FStar.Seq.Base.index @u0 @x1 @x2 (Prims.op_Addition @x5 @x3))))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5))
    :qid lemma_FStar.Seq.Base.lemma_index_slice))
  :named lemma_FStar.Seq.Base.lemma_index_slice))
; Lemma: FStar.Seq.Base.lemma_index_upd1
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd1; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
      (HasType @x4 @x1))
     ;; def=FStar.Seq.Base.fsti(140,11-140,37); use=FStar.Seq.Base.fsti(140,11-140,37)
     (= (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) @x3) @x4))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) @x3))
    :qid lemma_FStar.Seq.Base.lemma_index_upd1))
  :named lemma_FStar.Seq.Base.lemma_index_upd1))
; Lemma: FStar.Seq.Base.lemma_index_upd2
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd2; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(145,11-145,45); use=FStar.Seq.Base.fsti(145,11-145,45)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) @x5)
      (FStar.Seq.Base.index @u0 @x1 @x2 @x5)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) @x5))
    :qid lemma_FStar.Seq.Base.lemma_index_upd2))
  :named lemma_FStar.Seq.Base.lemma_index_upd2))
; Lemma: FStar.Seq.Base.lemma_len_slice
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_slice; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(129,11-129,41); use=FStar.Seq.Base.fsti(129,11-129,41)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
      (Prims.op_Subtraction @x4 @x3)))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_FStar.Seq.Base.lemma_len_slice))
  :named lemma_FStar.Seq.Base.lemma_len_slice))
; Lemma: FStar.Seq.Base.lemma_len_upd
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x2 @x1)))
     ;; def=FStar.Seq.Base.fsti(119,11-119,42); use=FStar.Seq.Base.fsti(119,11-119,42)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x4 @x2 @x3))
      (FStar.Seq.Base.length @u0 @x1 @x4)))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x4 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_len_upd))
  :named lemma_FStar.Seq.Base.lemma_len_upd))
; Lemma: FStar.Seq.Properties.lemma_tail_slice
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(279,11-279,52); use=FStar.Seq.Properties.fsti(279,11-279,52)
     (=
      (FStar.Seq.Properties.tail @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
      (FStar.Seq.Base.slice @u0 @x1 @x2 (Prims.op_Addition @x3 (BoxInt 1)) @x4)))
    :pattern ((FStar.Seq.Properties.tail @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_FStar.Seq.Properties.lemma_tail_slice))
  :named lemma_FStar.Seq.Properties.lemma_tail_slice))
; Lemma: FStar.Seq.Properties.slice_is_empty
;;; Fact-ids: Name FStar.Seq.Properties.slice_is_empty; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(608,11-608,37); use=FStar.Seq.Properties.fsti(608,11-608,37)
     (= (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x3) (FStar.Seq.Base.empty @u0 @x1)))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x3))
    :qid lemma_FStar.Seq.Properties.slice_is_empty))
  :named lemma_FStar.Seq.Properties.slice_is_empty))
; Lemma: FStar.Seq.Properties.slice_length
;;; Fact-ids: Name FStar.Seq.Properties.slice_length; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Properties.fsti(616,11-616,38); use=FStar.Seq.Properties.fsti(616,11-616,38)
     (= (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) (FStar.Seq.Base.length @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) (FStar.Seq.Base.length @u0 @x1 @x2)))
    :qid lemma_FStar.Seq.Properties.slice_length))
  :named lemma_FStar.Seq.Properties.slice_length))
; Lemma: FStar.Seq.Properties.slice_slice
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 Prims.nat)
      (HasType @x6 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x5 @x4 @x3)))
     ;; def=FStar.Seq.Properties.fsti(628,11-628,71); use=FStar.Seq.Properties.fsti(628,11-628,71)
     (=
      (FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6)
      (FStar.Seq.Base.slice @u0 @x1 @x2 (Prims.op_Addition @x3 @x5) (Prims.op_Addition @x3 @x6))))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6))
    :qid lemma_FStar.Seq.Properties.slice_slice))
  :named lemma_FStar.Seq.Properties.slice_slice))
; Lemma: FStar.Seq.Properties.slice_upd
;;; Fact-ids: Name FStar.Seq.Properties.slice_upd; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
      (HasType @x6 @x1)
      ;; def=FStar.Seq.Properties.fsti(105,12-105,27); use=FStar.Seq.Properties.fsti(105,12-105,27)
      (or
       ;; def=FStar.Seq.Properties.fsti(105,12-105,17); use=FStar.Seq.Properties.fsti(105,12-105,17)
       (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 @x3))
       ;; def=FStar.Seq.Properties.fsti(105,21-105,27); use=FStar.Seq.Properties.fsti(105,21-105,27)
       (<= (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x5))))
     ;; def=FStar.Seq.Properties.fsti(106,12-106,48); use=FStar.Seq.Properties.fsti(106,12-106,48)
     (=
      (FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x5 @x6) @x3 @x4)
      (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x5 @x6) @x3 @x4))
    :qid lemma_FStar.Seq.Properties.slice_upd))
  :named lemma_FStar.Seq.Properties.slice_upd))
; Lemma: FStar.Seq.Properties.upd_slice
;;; Fact-ids: Name FStar.Seq.Properties.upd_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x4 @x3))
      (HasType @x6 @x1)
      ;; def=FStar.Seq.Properties.fsti(111,12-111,21); use=FStar.Seq.Properties.fsti(111,12-111,21)
      (< (BoxInt_proj_0 (Prims.op_Addition @x3 @x5)) (BoxInt_proj_0 @x4)))
     ;; def=FStar.Seq.Properties.fsti(112,12-112,64); use=FStar.Seq.Properties.fsti(112,12-112,64)
     (=
      (FStar.Seq.Base.upd @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6)
      (FStar.Seq.Base.slice
       @u0
       @x1
       (FStar.Seq.Base.upd @u0 @x1 @x2 (Prims.op_Addition @x3 @x5) @x6)
       @x3
       @x4)))
    :pattern ((FStar.Seq.Base.upd @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6))
    :qid lemma_FStar.Seq.Properties.upd_slice))
  :named lemma_FStar.Seq.Properties.upd_slice))
; Lemma: FStar.SizeT.fits_at_least_16
;;; Fact-ids: Name FStar.SizeT.fits_at_least_16; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      ;; def=FStar.SizeT.fsti(23,14-23,20); use=FStar.SizeT.fsti(23,14-23,20)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x0))
      ;; def=FStar.SizeT.fsti(23,24-23,35); use=FStar.SizeT.fsti(23,24-23,35)
      (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (Prims.pow2.fuel_instrumented ZFuel (BoxInt 16)))))
     ;; def=FStar.SizeT.fsti(24,13-24,19); use=FStar.SizeT.fsti(24,13-24,19)
     (Valid
      ;; def=FStar.SizeT.fsti(24,13-24,19); use=FStar.SizeT.fsti(24,13-24,19)
      (FStar.SizeT.fits @x0)))
    :pattern ((FStar.SizeT.fits @x0))
    :qid lemma_FStar.SizeT.fits_at_least_16))
  :named lemma_FStar.SizeT.fits_at_least_16))
; Lemma: FStar.SizeT.fits_lte
;;; Fact-ids: Name FStar.SizeT.fits_lte; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 Prims.nat)
      ;; def=FStar.SizeT.fsti(109,13-109,19); use=FStar.SizeT.fsti(109,13-109,19)
      (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))
      ;; def=FStar.SizeT.fsti(109,23-109,29); use=FStar.SizeT.fsti(109,23-109,29)
      (Valid
       ;; def=FStar.SizeT.fsti(109,23-109,29); use=FStar.SizeT.fsti(109,23-109,29)
       (FStar.SizeT.fits @x1)))
     ;; def=FStar.SizeT.fsti(110,11-110,19); use=FStar.SizeT.fsti(110,11-110,19)
     (Valid
      ;; def=FStar.SizeT.fsti(110,11-110,19); use=FStar.SizeT.fsti(110,11-110,19)
      (FStar.SizeT.fits @x0)))
    :pattern ((FStar.SizeT.fits @x0) (FStar.SizeT.fits @x1))
    :qid lemma_FStar.SizeT.fits_lte))
  :named lemma_FStar.SizeT.fits_lte))
; Lemma: FStar.SizeT.fits_nonneg
;;; Fact-ids: Name FStar.SizeT.fits_nonneg; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 Prims.int)
      ;; def=FStar.SizeT.fsti(14,20-14,26); use=FStar.SizeT.fsti(14,20-14,26)
      (Valid
       ;; def=FStar.SizeT.fsti(14,20-14,26); use=FStar.SizeT.fsti(14,20-14,26)
       (FStar.SizeT.fits @x0)))
     ;; def=FStar.SizeT.fsti(15,19-15,25); use=FStar.SizeT.fsti(15,19-15,25)
     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
    :pattern ((FStar.SizeT.fits @x0))
    :qid lemma_FStar.SizeT.fits_nonneg))
  :named lemma_FStar.SizeT.fits_nonneg))
; Lemma: FStar.SizeT.size_uint_to_t_inj
;;; Fact-ids: Name FStar.SizeT.size_uint_to_t_inj; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 Prims.int)
      ;; def=FStar.SizeT.fsti(50,14-50,20); use=FStar.SizeT.fsti(50,14-50,20)
      (Valid
       ;; def=FStar.SizeT.fsti(50,14-50,20); use=FStar.SizeT.fsti(50,14-50,20)
       (FStar.SizeT.fits @x0)))
     ;; def=FStar.SizeT.fsti(51,13-51,33); use=FStar.SizeT.fsti(51,13-51,33)
     (= (FStar.SizeT.v (FStar.SizeT.uint_to_t @x0)) @x0))
    :pattern ((FStar.SizeT.uint_to_t @x0))
    :qid lemma_FStar.SizeT.size_uint_to_t_inj))
  :named lemma_FStar.SizeT.size_uint_to_t_inj))
; Lemma: FStar.SizeT.size_v_inj
;;; Fact-ids: Name FStar.SizeT.size_v_inj; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.SizeT.t Dummy_value))
     ;; def=FStar.SizeT.fsti(45,13-45,33); use=FStar.SizeT.fsti(45,13-45,33)
     (= (FStar.SizeT.uint_to_t (FStar.SizeT.v @x0)) @x0))
    :pattern ((FStar.SizeT.v @x0))
    :qid lemma_FStar.SizeT.size_v_inj))
  :named lemma_FStar.SizeT.size_v_inj))
; Lemma: FStar.UInt.pow2_values
;;; Fact-ids: Name FStar.UInt.pow2_values; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.UInt.fsti(27,11-27,14); use=FStar.UInt.fsti(27,11-27,14)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.UInt.fsti(28,11-28,14); use=FStar.UInt.fsti(28,11-28,14)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.UInt.fsti(29,11-29,16); use=FStar.UInt.fsti(29,11-29,16)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.UInt.fsti(30,11-30,18); use=FStar.UInt.fsti(30,11-30,18)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.UInt.fsti(31,11-31,23); use=FStar.UInt.fsti(31,11-31,23)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.UInt.fsti(32,11-32,23); use=FStar.UInt.fsti(32,11-32,23)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.UInt.fsti(33,11-33,32); use=FStar.UInt.fsti(33,11-33,32)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (ite
              (= @lb1 (BoxInt 64))
              ;; def=FStar.UInt.fsti(34,11-34,33); use=FStar.UInt.fsti(34,11-34,33)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))
              (implies
               (= @lb1 (BoxInt 128))
               ;; def=FStar.UInt.fsti(35,12-35,49); use=FStar.UInt.fsti(35,12-35,49)
               (=
                (Prims.pow2.fuel_instrumented ZFuel @x0)
                (BoxInt 340282366920938463463374607431768211456)))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.UInt.pow2_values))
  :named lemma_FStar.UInt.pow2_values))
; Lemma: Pulse.Lib.InsertionSort.slice_index
;;; Fact-ids: Name Pulse.Lib.InsertionSort.slice_index; Namespace Pulse.Lib.InsertionSort
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 Prims.nat)
      (HasType @x5 Prims.nat)
      ;; def=Pulse.Lib.InsertionSort.fst(42,12-42,18); use=Pulse.Lib.InsertionSort.fst(42,12-42,18)
      (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x4))
      ;; def=Pulse.Lib.InsertionSort.fst(42,22-42,27); use=Pulse.Lib.InsertionSort.fst(42,22-42,27)
      (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x5))
      ;; def=Pulse.Lib.InsertionSort.fst(42,31-42,48); use=Pulse.Lib.InsertionSort.fst(42,31-42,48)
      (<= (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length @u0 @x1 @x2))))
     ;; def=Pulse.Lib.InsertionSort.fst(43,12-43,71); use=Pulse.Lib.InsertionSort.fst(43,12-43,71)
     (=
      (FStar.Seq.Base.index @u0 @x1 @x2 @x4)
      (FStar.Seq.Base.index
       @u0
       @x1
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x5)
       (Prims.op_Subtraction @x4 @x3))))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x5) (FStar.Seq.Base.index @u0 @x1 @x2 @x4))
    :qid lemma_Pulse.Lib.InsertionSort.slice_index))
  :named lemma_Pulse.Lib.InsertionSort.slice_index))
; Lemma: Pulse.Lib.InsertionSort.upd_count
;;; Fact-ids: Name Pulse.Lib.InsertionSort.upd_count; Namespace Pulse.Lib.InsertionSort
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.TotalOrder.total_order @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 Prims.nat)
      (HasType @x5 @x1)
      (HasType @x6 @x1)
      ;; def=Pulse.Lib.InsertionSort.fst(11,12-11,28); use=Pulse.Lib.InsertionSort.fst(11,12-11,28)
      (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.Seq.Base.length @u0 @x1 @x3))))
     (let
       ((@lb7
         (Pulse.Lib.TotalOrder.op_Equals_Equals_Question
          @u0
          @x1
          @x2
          (FStar.Seq.Base.index @u0 @x1 @x3 @x4)
          @x5)))
      (ite
       (= @lb7 (BoxBool true))
       ;; def=Pulse.Lib.InsertionSort.fst(14,9-14,27); use=Pulse.Lib.InsertionSort.fst(14,9-14,27)
       (= (FStar.Seq.Base.upd @u0 @x1 @x3 @x4 @x5) @x3)
       (let ((@lb8 (Pulse.Lib.TotalOrder.op_Equals_Equals_Question @u0 @x1 @x2 @x6 @x5)))
        (ite
         (= @lb8 (BoxBool true))
         ;; def=Pulse.Lib.InsertionSort.fst(17,11-17,51); use=Pulse.Lib.InsertionSort.fst(17,11-17,51)
         (=
          (Pulse.Lib.InsertionSort.count.fuel_instrumented
           ZFuel
           @u0
           @x1
           @x2
           @x5
           (FStar.Seq.Base.upd @u0 @x1 @x3 @x4 @x5))
          (Prims.op_Addition
           (Pulse.Lib.InsertionSort.count.fuel_instrumented ZFuel @u0 @x1 @x2 @x5 @x3)
           (BoxInt 1)))
         (let
           ((@lb9
             (Pulse.Lib.TotalOrder.op_Equals_Equals_Question
              @u0
              @x1
              @x2
              @x6
              (FStar.Seq.Base.index @u0 @x1 @x3 @x4))))
          (ite
           (= @lb9 (BoxBool true))
           ;; def=Pulse.Lib.InsertionSort.fst(19,11-19,51); use=Pulse.Lib.InsertionSort.fst(19,11-19,51)
           (=
            (Pulse.Lib.InsertionSort.count.fuel_instrumented
             ZFuel
             @u0
             @x1
             @x2
             @x6
             (FStar.Seq.Base.upd @u0 @x1 @x3 @x4 @x5))
            (Prims.op_Subtraction
             (Pulse.Lib.InsertionSort.count.fuel_instrumented ZFuel @u0 @x1 @x2 @x6 @x3)
             (BoxInt 1)))
           ;; def=Pulse.Lib.InsertionSort.fst(20,11-20,47); use=Pulse.Lib.InsertionSort.fst(20,11-20,47)
           (=
            (Pulse.Lib.InsertionSort.count.fuel_instrumented
             ZFuel
             @u0
             @x1
             @x2
             @x6
             (FStar.Seq.Base.upd @u0 @x1 @x3 @x4 @x5))
            (Pulse.Lib.InsertionSort.count.fuel_instrumented ZFuel @u0 @x1 @x2 @x6 @x3)))))))))
    :pattern
     ((Pulse.Lib.InsertionSort.count.fuel_instrumented
       ZFuel
       @u0
       @x1
       @x2
       @x6
       (FStar.Seq.Base.upd @u0 @x1 @x3 @x4 @x5)))
    :qid lemma_Pulse.Lib.InsertionSort.upd_count))
  :named lemma_Pulse.Lib.InsertionSort.upd_count))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.tac; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(178,16-178,19); use=FStar.Tactics.Effect.fsti(178,22-178,32)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(178,16-178,19); use=FStar.Tactics.Effect.fsti(178,22-178,32)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29))
  :named non_total_function_typing_Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.V2.Derived.op_Less_Bar_Greater; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(474,13-476,27); use=FStar.Tactics.V2.Derived.fst(474,25-477,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(474,13-476,27); use=FStar.Tactics.V2.Derived.fst(474,25-477,8)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d))
  :named non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d))
; Typing for non-total arrows
;;; Fact-ids: Name Pulse.Lib.Core.hide_div; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(320,30-320,61); use=Pulse.Lib.Core.fsti(320,30-320,61)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Core.fsti(320,30-320,61); use=Pulse.Lib.Core.fsti(320,30-320,61)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (HasType @x2 Pulse.Lib.Core.slprop)
        (HasType @x3 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
       (HasType
        (Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da @x1 @x2 @x3)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da @x1 @x2 @x3)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da))
  :named non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.tac_repr; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(36,14-37,16); use=FStar.Tactics.Effect.fsti(37,2-37,24)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(36,14-37,16); use=FStar.Tactics.Effect.fsti(37,2-37,24)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f))
  :named non_total_function_typing_Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.MApply.termable; Namespace FStar.Tactics.MApply; Name FStar.Tactics.MApply.Mktermable; Namespace FStar.Tactics.MApply
(assert
 (! ;; def=FStar.Tactics.MApply.fsti(10,16-11,25); use=FStar.Tactics.MApply.fsti(11,12-11,25)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.MApply.fsti(10,16-11,25); use=FStar.Tactics.MApply.fsti(11,12-11,25)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708))
  :named non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.V2.Derived.discard; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(513,19-513,33); use=FStar.Tactics.V2.Derived.fst(513,19-513,33)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(513,19-513,33); use=FStar.Tactics.V2.Derived.fst(513,19-513,33)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d))
  :named non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.lift_div_tac; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(138,18-138,48); use=FStar.Tactics.Effect.fsti(138,44-138,57)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(138,18-138,48); use=FStar.Tactics.Effect.fsti(138,44-138,57)
    (forall ((@x1 Term) (@x2 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.pure_wp @u0 @x1)))
       (HasType (Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 @x1 @x2) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 @x1 @x2) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521))
  :named non_total_function_typing_Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Star @x0 @x1) (BoxInt (* (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid primitive_Prims.op_Star))
  :named primitive_Prims.op_Star))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(10,2-10,9); use=Pulse.Lib.TotalOrder.fst(10,2-10,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare @u0 @x1 @x2)
     (Pulse.Lib.TotalOrder.Mktotal_order_@compare @x2))
    :pattern ((Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare @u0 @x1 @x2))
    :qid proj_equation_Pulse.Lib.TotalOrder.Mktotal_order_@compare))
  :named proj_equation_Pulse.Lib.TotalOrder.Mktotal_order_@compare))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.TotalOrder.total_order; Namespace Pulse.Lib.TotalOrder; Name Pulse.Lib.TotalOrder.Mktotal_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(9,6-9,17); use=Pulse.Lib.TotalOrder.fst(9,6-9,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.TotalOrder.Mktotal_order_@0 (Pulse.Lib.TotalOrder.Mktotal_order @u0 @x1 @x2 @x3))
     @u0)
    :pattern ((Pulse.Lib.TotalOrder.Mktotal_order @u0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Lib.TotalOrder.Mktotal_order_@0))
  :named projection_inverse_Pulse.Lib.TotalOrder.Mktotal_order_@0))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.TotalOrder.total_order; Namespace Pulse.Lib.TotalOrder; Name Pulse.Lib.TotalOrder.Mktotal_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(9,6-9,17); use=Pulse.Lib.TotalOrder.fst(9,6-9,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.TotalOrder.Mktotal_order_@a (Pulse.Lib.TotalOrder.Mktotal_order @u0 @x1 @x2 @x3))
     @x1)
    :pattern ((Pulse.Lib.TotalOrder.Mktotal_order @u0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Lib.TotalOrder.Mktotal_order_@a))
  :named projection_inverse_Pulse.Lib.TotalOrder.Mktotal_order_@a))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.TotalOrder.total_order; Namespace Pulse.Lib.TotalOrder; Name Pulse.Lib.TotalOrder.Mktotal_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(9,6-9,17); use=Pulse.Lib.TotalOrder.fst(9,6-9,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.TotalOrder.Mktotal_order_@compare
      (Pulse.Lib.TotalOrder.Mktotal_order @u0 @x1 @x2 @x3))
     @x2)
    :pattern ((Pulse.Lib.TotalOrder.Mktotal_order @u0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Lib.TotalOrder.Mktotal_order_@compare))
  :named projection_inverse_Pulse.Lib.TotalOrder.Mktotal_order_@compare))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.TotalOrder.total_order; Namespace Pulse.Lib.TotalOrder; Name Pulse.Lib.TotalOrder.Mktotal_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(9,6-9,17); use=Pulse.Lib.TotalOrder.fst(9,6-9,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.TotalOrder.Mktotal_order_@properties
      (Pulse.Lib.TotalOrder.Mktotal_order @u0 @x1 @x2 @x3))
     @x3)
    :pattern ((Pulse.Lib.TotalOrder.Mktotal_order @u0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Lib.TotalOrder.Mktotal_order_@properties))
  :named projection_inverse_Pulse.Lib.TotalOrder.Mktotal_order_@properties))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(117,46-117,67); use=FStar.Seq.Base.fsti(117,46-117,67)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x4))
      ;; def=FStar.Seq.Base.fsti(117,54-117,66); use=FStar.Seq.Base.fsti(117,54-117,66)
      (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_0817137556c8403efcddf9d82e1767c5))
  :named refinement_interpretation_Tm_refine_0817137556c8403efcddf9d82e1767c5))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Base.fsti(46,37-46,47); use=FStar.Seq.Base.fsti(46,37-46,47)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) (BoxInt 0))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named refinement_interpretation_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Base.fsti(32,40-32,52)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_interpretation_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(382,68-382,87); use=FStar.Seq.Properties.fsti(382,68-382,87)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named refinement_interpretation_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(625,12-625,20); use=FStar.Seq.Properties.fsti(625,12-625,20)
      (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(625,24-625,37); use=FStar.Seq.Properties.fsti(625,24-625,37)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named refinement_interpretation_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,30-38,31); use=FStar.SizeT.fsti(38,30-38,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.SizeT.t Dummy_value))
      ;; def=FStar.SizeT.fsti(40,21-40,29); use=FStar.SizeT.fsti(40,21-40,29)
      (= (FStar.SizeT.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x2)))
    :qid refinement_interpretation_Tm_refine_207024d2522be2ff59992eb07d6dc785))
  :named refinement_interpretation_Tm_refine_207024d2522be2ff59992eb07d6dc785))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(276,53-276,82); use=FStar.Seq.Properties.fsti(276,53-276,82)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x3 @x1))
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x1 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2ba3c396db0f8da46e306c3240572295))
  :named refinement_interpretation_Tm_refine_2ba3c396db0f8da46e306c3240572295))
; refinement_interpretation
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(134,13-134,14); use=Prims.fst(134,40-134,41)
      (Valid
       ;; def=Prims.fst(134,13-134,14); use=Prims.fst(134,40-134,41)
       @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x2)))
    :qid refinement_interpretation_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_interpretation_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(158,94-158,103); use=FStar.Seq.Base.fsti(158,94-158,103)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_interpretation_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; refinement_interpretation
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! ;; def=Prims.fst(642,11-642,25); use=Prims.fst(642,11-642,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_542f9d4f129664613f2483a6c88bc7c2)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
      (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
    :qid refinement_interpretation_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
  :named refinement_interpretation_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 @x1))
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x1 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named refinement_interpretation_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(143,74-143,101); use=FStar.Seq.Base.fsti(143,74-143,101)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(143,80-143,84); use=FStar.Seq.Base.fsti(143,80-143,84)
      (not (= @x1 @x3))
      ;; def=FStar.Seq.Base.fsti(143,88-143,100); use=FStar.Seq.Base.fsti(143,88-143,100)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
  :named refinement_interpretation_Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
; refinement_interpretation
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! ;; def=Prims.fst(645,11-645,24); use=Prims.fst(645,11-645,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_774ba3f728d91ead8ef40be66c9802e5)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
    :qid refinement_interpretation_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
  :named refinement_interpretation_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(28,20-28,23); use=FStar.SizeT.fsti(28,20-28,23)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(30,21-30,27)
      (Valid
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(30,21-30,27)
       (FStar.SizeT.fits @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_7df43cb9feb536df62477b7b30ce1682))
    :qid refinement_interpretation_Tm_refine_7df43cb9feb536df62477b7b30ce1682))
  :named refinement_interpretation_Tm_refine_7df43cb9feb536df62477b7b30ce1682))
; refinement_interpretation
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! ;; def=Prims.fst(90,14-90,31); use=Prims.fst(90,14-90,31)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_9d6af3f3535473623f7aec2f0501897f)
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
      (Valid
       ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
       (Prims.hasEq U_zero @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_9d6af3f3535473623f7aec2f0501897f))
    :qid refinement_interpretation_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
  :named refinement_interpretation_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Properties.fsti(40,28-40,40)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named refinement_interpretation_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(158,60-158,66); use=FStar.Seq.Base.fsti(158,60-158,66)
      (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Base.fsti(158,70-158,83); use=FStar.Seq.Base.fsti(158,70-158,83)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named refinement_interpretation_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.InsertionSort.ordered; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.InsertionSort.fst(38,6-38,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cc0abff8026303d2626cb79040e5c59e @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
      (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.InsertionSort.fst(38,6-38,11)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cc0abff8026303d2626cb79040e5c59e @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_cc0abff8026303d2626cb79040e5c59e))
  :named refinement_interpretation_Tm_refine_cc0abff8026303d2626cb79040e5c59e))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.sub; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(119,24-119,25); use=FStar.SizeT.fsti(119,24-119,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d0e26b5396345241439382488d6d50cb @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.SizeT.t Dummy_value))
      ;; def=FStar.SizeT.fsti(121,21-121,37); use=FStar.SizeT.fsti(121,21-121,37)
      (= (FStar.SizeT.v @x1) (Prims.op_Subtraction (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d0e26b5396345241439382488d6d50cb @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_d0e26b5396345241439382488d6d50cb))
  :named refinement_interpretation_Tm_refine_d0e26b5396345241439382488d6d50cb))
; refinement_interpretation
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=Prims.fst(281,26-281,29); use=Prims.fst(281,44-281,47)
      (Valid
       ;; def=Prims.fst(281,26-281,29); use=Prims.fst(281,44-281,47)
       @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_interpretation_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.TotalOrder.total_order; Namespace Pulse.Lib.TotalOrder; Name Pulse.Lib.TotalOrder.Mktotal_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(11,22-15,3); use=Pulse.Lib.TotalOrder.fst(11,22-15,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.TotalOrder.fst(12,4-12,73); use=Pulse.Lib.TotalOrder.fst(12,4-12,73)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x3) (HasType @x6 @x3))
         ;; def=Pulse.Lib.TotalOrder.fst(12,44-12,72); use=Pulse.Lib.TotalOrder.fst(12,44-12,72)
         (iff
          ;; def=Pulse.Lib.TotalOrder.fst(12,44-12,60); use=Pulse.Lib.TotalOrder.fst(12,44-12,60)
          (BoxBool_proj_0 (FStar.Order.eq (ApplyTT (ApplyTT @x4 @x5) @x6)))
          ;; def=Pulse.Lib.TotalOrder.fst(12,66-12,72); use=Pulse.Lib.TotalOrder.fst(12,66-12,72)
          (= @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT @x4 @x5) @x6))
        :qid refinement_interpretation_Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982.1))
      ;; def=Pulse.Lib.TotalOrder.fst(13,4-13,117); use=Pulse.Lib.TotalOrder.fst(13,4-13,117)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x5 @x3)
          (HasType @x6 @x3)
          (HasType @x7 @x3)
          ;; def=Pulse.Lib.TotalOrder.fst(13,59-13,75); use=Pulse.Lib.TotalOrder.fst(13,59-13,75)
          (BoxBool_proj_0 (FStar.Order.lt (ApplyTT (ApplyTT @x4 @x5) @x6)))
          ;; def=Pulse.Lib.TotalOrder.fst(13,79-13,95); use=Pulse.Lib.TotalOrder.fst(13,79-13,95)
          (BoxBool_proj_0 (FStar.Order.lt (ApplyTT (ApplyTT @x4 @x6) @x7))))
         ;; def=Pulse.Lib.TotalOrder.fst(13,100-13,116); use=Pulse.Lib.TotalOrder.fst(13,100-13,116)
         (BoxBool_proj_0 (FStar.Order.lt (ApplyTT (ApplyTT @x4 @x5) @x7))))
        :pattern ((ApplyTT (ApplyTT @x4 @x5) @x6) (ApplyTT (ApplyTT @x4 @x6) @x7))
        :qid refinement_interpretation_Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982.2))
      ;; def=Pulse.Lib.TotalOrder.fst(14,4-14,84); use=Pulse.Lib.TotalOrder.fst(14,4-14,84)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x3) (HasType @x6 @x3))
         ;; def=Pulse.Lib.TotalOrder.fst(14,44-14,83); use=Pulse.Lib.TotalOrder.fst(14,44-14,83)
         (=
          (ApplyTT (ApplyTT @x4 @x5) @x6)
          (Pulse.Lib.TotalOrder.flip_order (ApplyTT (ApplyTT @x4 @x6) @x5))))
        :pattern ((ApplyTT (ApplyTT @x4 @x5) @x6))
        :qid refinement_interpretation_Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982.3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982))
  :named refinement_interpretation_Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(117,46-117,67); use=FStar.Seq.Base.fsti(117,46-117,67)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0817137556c8403efcddf9d82e1767c5))
  :named refinement_kinding_Tm_refine_0817137556c8403efcddf9d82e1767c5))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named refinement_kinding_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named refinement_kinding_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,30-38,31); use=FStar.SizeT.fsti(38,30-38,31)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_207024d2522be2ff59992eb07d6dc785))
  :named refinement_kinding_Tm_refine_207024d2522be2ff59992eb07d6dc785))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(276,53-276,82); use=FStar.Seq.Properties.fsti(276,53-276,82)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2ba3c396db0f8da46e306c3240572295))
  :named refinement_kinding_Tm_refine_2ba3c396db0f8da46e306c3240572295))
; refinement kinding
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named refinement_kinding_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(143,74-143,101); use=FStar.Seq.Base.fsti(143,74-143,101)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
  :named refinement_kinding_Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
; refinement kinding
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_7df43cb9feb536df62477b7b30ce1682 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_7df43cb9feb536df62477b7b30ce1682))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named refinement_kinding_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named refinement_kinding_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.InsertionSort.ordered; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.InsertionSort.fst(38,6-38,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_cc0abff8026303d2626cb79040e5c59e @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cc0abff8026303d2626cb79040e5c59e @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cc0abff8026303d2626cb79040e5c59e))
  :named refinement_kinding_Tm_refine_cc0abff8026303d2626cb79040e5c59e))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.sub; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(119,24-119,25); use=FStar.SizeT.fsti(119,24-119,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_d0e26b5396345241439382488d6d50cb @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d0e26b5396345241439382488d6d50cb @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d0e26b5396345241439382488d6d50cb))
  :named refinement_kinding_Tm_refine_d0e26b5396345241439382488d6d50cb))
; refinement kinding
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.TotalOrder.total_order; Namespace Pulse.Lib.TotalOrder; Name Pulse.Lib.TotalOrder.Mktotal_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(11,22-15,3); use=Pulse.Lib.TotalOrder.fst(11,22-15,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982))
  :named refinement_kinding_Tm_refine_d7ac964e93ed768e3b6dc5dc2457c982))
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.TotalOrder.total_order; Namespace Pulse.Lib.TotalOrder; Name Pulse.Lib.TotalOrder.Mktotal_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(9,6-9,17); use=Pulse.Lib.TotalOrder.fst(9,6-9,17)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.TotalOrder.Mktotal_order @u1 @x2 @x3 @x4)
      (Pulse.Lib.TotalOrder.total_order @u1 @x5))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Lib.TotalOrder.Mktotal_order @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (Pulse.Lib.TotalOrder.Mktotal_order @u1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.TotalOrder.Mktotal_order @u1 @x2 @x3 @x4)
       (Pulse.Lib.TotalOrder.total_order @u1 @x5)))
    :qid subterm_ordering_Pulse.Lib.TotalOrder.Mktotal_order))
  :named subterm_ordering_Pulse.Lib.TotalOrder.Mktotal_order))
; Typing correspondence of token to term
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasType @x1 Prims.nat) (HasType (Prims.pow2.fuel_instrumented @u0 @x1) Prims.pos))
    :pattern ((Prims.pow2.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Prims.pow2.fuel_instrumented))
  :named token_correspondence_Prims.pow2.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Lib.InsertionSort.count; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(9,8-9,13); use=Pulse.Lib.InsertionSort.fsti(9,8-9,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Pulse.Lib.TotalOrder.total_order @u1 @x2))
      (HasType @x4 @x2)
      (HasType @x5 (FStar.Seq.Base.seq @u1 @x2)))
     (HasType (Pulse.Lib.InsertionSort.count.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5) Prims.nat))
    :pattern ((Pulse.Lib.InsertionSort.count.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5))
    :qid token_correspondence_Pulse.Lib.InsertionSort.count.fuel_instrumented))
  :named token_correspondence_Pulse.Lib.InsertionSort.count.fuel_instrumented))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(10,2-10,9); use=Pulse.Lib.TotalOrder.fst(10,2-10,9)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.TotalOrder.fst(10,2-10,9); use=Pulse.Lib.TotalOrder.fst(10,2-10,9)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT
        (ApplyTT (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare@tok @u0) @x1)
        @x2)
       (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare @u0 @x1 @x2))
      :pattern
       ((ApplyTT
         (ApplyTT (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare@tok @u0) @x1)
         @x2))
      :pattern ((Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare @u0 @x1 @x2))
      :qid token_correspondence_Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare.1))
    :pattern ((Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare@tok @u0))
    :qid token_correspondence_Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare))
  :named token_correspondence_Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare))
; name-token correspondence
;;; Fact-ids: Name Pulse.Lib.TotalOrder.total_order; Namespace Pulse.Lib.TotalOrder; Name Pulse.Lib.TotalOrder.Mktotal_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(9,6-9,17); use=Pulse.Lib.TotalOrder.fst(9,6-9,17)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (Pulse.Lib.TotalOrder.total_order@tok @u0) @x1)
     (Pulse.Lib.TotalOrder.total_order @u0 @x1))
    :pattern ((ApplyTT (Pulse.Lib.TotalOrder.total_order@tok @u0) @x1))
    :pattern ((Pulse.Lib.TotalOrder.total_order @u0 @x1))
    :qid token_correspondence_Pulse.Lib.TotalOrder.total_order@tok))
  :named token_correspondence_Pulse.Lib.TotalOrder.total_order@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Order.eq; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(39,4-39,6); use=FStar.Order.fst(39,4-39,6)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 FStar.Order.order) (HasType (FStar.Order.eq @x0) Prims.bool))
    :pattern ((FStar.Order.eq @x0))
    :qid typing_FStar.Order.eq))
  :named typing_FStar.Order.eq))
; free var typing
;;; Fact-ids: Name FStar.Order.le; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(26,4-26,6); use=FStar.Order.fst(26,4-26,6)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 FStar.Order.order) (HasType (FStar.Order.le @x0) Prims.bool))
    :pattern ((FStar.Order.le @x0))
    :qid typing_FStar.Order.le))
  :named typing_FStar.Order.le))
; free var typing
;;; Fact-ids: Name FStar.Order.lt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(36,4-36,6); use=FStar.Order.fst(36,4-36,6)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 FStar.Order.order) (HasType (FStar.Order.lt @x0) Prims.bool))
    :pattern ((FStar.Order.lt @x0))
    :qid typing_FStar.Order.lt))
  :named typing_FStar.Order.lt))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,4-46,9); use=FStar.Seq.Base.fsti(46,4-46,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Seq.Base.empty @u0 @x1) (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1)))
    :pattern ((FStar.Seq.Base.empty @u0 @x1))
    :qid typing_FStar.Seq.Base.empty))
  :named typing_FStar.Seq.Base.empty))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,4-32,9); use=FStar.Seq.Base.fsti(32,4-32,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     (HasType (FStar.Seq.Base.index @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Seq.Base.index @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.index))
  :named typing_FStar.Seq.Base.index))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.length; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(26,4-26,10); use=FStar.Seq.Base.fsti(26,4-26,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.Seq.Base.length @u0 @x1 @x2))
    :qid typing_FStar.Seq.Base.length))
  :named typing_FStar.Seq.Base.length))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Seq.Base.seq @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid typing_FStar.Seq.Base.seq))
  :named typing_FStar.Seq.Base.seq))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,4-64,9); use=FStar.Seq.Base.fsti(64,4-64,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x3 @x1 @x2)))
     (HasType (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Base.slice))
  :named typing_FStar.Seq.Base.slice))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(56,4-56,7); use=FStar.Seq.Base.fsti(56,4-56,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Base.upd))
  :named typing_FStar.Seq.Base.upd))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,4-40,8); use=FStar.Seq.Properties.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (HasType (FStar.Seq.Properties.head @u0 @x1 @x2) @x1))
    :pattern ((FStar.Seq.Properties.head @u0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.head))
  :named typing_FStar.Seq.Properties.head))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.tail; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(42,4-42,8); use=FStar.Seq.Properties.fsti(42,4-42,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (HasType (FStar.Seq.Properties.tail @u0 @x1 @x2) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Properties.tail @u0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.tail))
  :named typing_FStar.Seq.Properties.tail))
; free var typing
;;; Fact-ids: Name FStar.SizeT.fits; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(11,4-11,8); use=FStar.SizeT.fsti(11,4-11,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (FStar.SizeT.fits @x0) Prims.prop))
    :pattern ((FStar.SizeT.fits @x0))
    :qid typing_FStar.SizeT.fits))
  :named typing_FStar.SizeT.fits))
; free var typing
;;; Fact-ids: Name FStar.SizeT.sub; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(119,4-119,7); use=FStar.SizeT.fsti(119,4-119,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.SizeT.fsti(120,12-120,24); use=FStar.SizeT.fsti(120,12-120,24)
      (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (FStar.SizeT.v @x1)))
      (HasType @x0 (FStar.SizeT.t Dummy_value))
      (HasType @x1 (FStar.SizeT.t Dummy_value)))
     (HasType (FStar.SizeT.sub @x0 @x1) (Tm_refine_d0e26b5396345241439382488d6d50cb @x0 @x1)))
    :pattern ((FStar.SizeT.sub @x0 @x1))
    :qid typing_FStar.SizeT.sub))
  :named typing_FStar.SizeT.sub))
; free var typing
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(9,4-9,5); use=FStar.SizeT.fsti(9,4-9,5)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.SizeT.t @u0) Prims.eqtype)
    :pattern ((FStar.SizeT.t @u0))
    :qid typing_FStar.SizeT.t))
  :named typing_FStar.SizeT.t))
; free var typing
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,4-38,13); use=FStar.SizeT.fsti(38,4-38,13)
  (forall ((@x0 Term))
   (! (implies
     (and
      ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(39,12-39,20)
      (Valid
       ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(39,12-39,20)
       (FStar.SizeT.fits @x0))
      (HasType @x0 Prims.int))
     (HasType (FStar.SizeT.uint_to_t @x0) (Tm_refine_207024d2522be2ff59992eb07d6dc785 @x0)))
    :pattern ((FStar.SizeT.uint_to_t @x0))
    :qid typing_FStar.SizeT.uint_to_t))
  :named typing_FStar.SizeT.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(28,4-28,5); use=FStar.SizeT.fsti(28,4-28,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.SizeT.t Dummy_value))
     (HasType (FStar.SizeT.v @x0) Tm_refine_7df43cb9feb536df62477b7b30ce1682))
    :pattern ((FStar.SizeT.v @x0))
    :qid typing_FStar.SizeT.v))
  :named typing_FStar.SizeT.v))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! ;; def=Prims.fst(160,11-160,14); use=Prims.fst(160,11-160,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 @x1))
     (HasType (Prims.eq2 @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid typing_Prims.eq2))
  :named typing_Prims.eq2))
; free var typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named typing_Prims.eqtype))
; free var typing
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
; free var typing
;;; Fact-ids: Name Prims.hasEq; Namespace Prims
(assert
 (! ;; def=Prims.fst(86,5-86,10); use=Prims.fst(86,5-86,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Prims.hasEq @u0 @x1) Prims.prop))
    :pattern ((Prims.hasEq @u0 @x1))
    :qid typing_Prims.hasEq))
  :named typing_Prims.hasEq))
; free var typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,11-264,19); use=Prims.fst(264,11-264,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
     (HasType (Prims.l_Forall @u0 @x1 @x2) Prims.prop))
    :pattern ((Prims.l_Forall @u0 @x1 @x2))
    :qid typing_Prims.l_Forall))
  :named typing_Prims.l_Forall))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! ;; def=Prims.fst(172,11-172,16); use=Prims.fst(172,11-172,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (implies (Valid @x0) (HasType @x1 Prims.prop)))
     (HasType (Prims.l_and @x0 @x1) Prims.prop))
    :pattern ((Prims.l_and @x0 @x1))
    :qid typing_Prims.l_and))
  :named typing_Prims.l_and))
; free var typing
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! ;; def=Prims.fst(186,11-186,16); use=Prims.fst(186,11-186,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (implies (Valid @x0) (HasType @x1 Prims.prop)))
     (HasType (Prims.l_imp @x0 @x1) Prims.prop))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid typing_Prims.l_imp))
  :named typing_Prims.l_imp))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; free var typing
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Addition @x0 @x1) Prims.int))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid typing_Prims.op_Addition))
  :named typing_Prims.op_Addition))
; free var typing
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
     (HasType (Prims.op_Equality @x0 @x1 @x2) Prims.bool))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid typing_Prims.op_Equality))
  :named typing_Prims.op_Equality))
; free var typing
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_LessThan @x0 @x1) Prims.bool))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid typing_Prims.op_LessThan))
  :named typing_Prims.op_LessThan))
; free var typing
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_LessThanOrEqual @x0 @x1) Prims.bool))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid typing_Prims.op_LessThanOrEqual))
  :named typing_Prims.op_LessThanOrEqual))
; free var typing
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
; free var typing
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Star @x0 @x1) Prims.int))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid typing_Prims.op_Star))
  :named typing_Prims.op_Star))
; free var typing
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Subtraction @x0 @x1) Prims.int))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid typing_Prims.op_Subtraction))
  :named typing_Prims.op_Subtraction))
; free var typing
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
     (HasType (Prims.op_disEquality @x0 @x1 @x2) Prims.bool))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid typing_Prims.op_disEquality))
  :named typing_Prims.op_disEquality))
; free var typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named typing_Prims.pos))
; free var typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; free var typing
;;; Fact-ids: Name Prims.pure_post; Namespace Prims
(assert
 (! ;; def=Prims.fst(282,4-282,13); use=Prims.fst(282,4-282,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Prims.pure_post @u0 @x1) (Tm_type @u0)))
    :pattern ((Prims.pure_post @u0 @x1))
    :qid typing_Prims.pure_post))
  :named typing_Prims.pure_post))
; free var typing
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,4-281,14); use=Prims.fst(281,4-281,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.prop))
     (HasType (Prims.pure_post_ @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((Prims.pure_post_ @u0 @x1 @x2))
    :qid typing_Prims.pure_post_))
  :named typing_Prims.pure_post_))
; free var typing
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.emp; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(77,4-77,7); use=Pulse.Lib.Core.fsti(77,4-77,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp @u0) Pulse.Lib.Core.slprop)
    :pattern ((Pulse.Lib.Core.emp @u0))
    :qid typing_Pulse.Lib.Core.emp))
  :named typing_Pulse.Lib.Core.emp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.slprop))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(73,4-73,12); use=Pulse.Lib.Core.fsti(73,4-73,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.slprop)
     (HasType (Pulse.Lib.Core.timeless @x0) Prims.prop))
    :pattern ((Pulse.Lib.Core.timeless @x0))
    :qid typing_Pulse.Lib.Core.timeless))
  :named typing_Pulse.Lib.Core.timeless))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_emp; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Pulse.Lib.Core.timeless_emp
   (Prims.squash (Pulse.Lib.Core.timeless (Pulse.Lib.Core.emp Dummy_value))))
  :named typing_Pulse.Lib.Core.timeless_emp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.InsertionSort.count; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(9,8-9,13); use=Pulse.Lib.InsertionSort.fsti(9,8-9,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.TotalOrder.total_order @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (Pulse.Lib.InsertionSort.count @u0 @x1 @x2 @x3 @x4) Prims.nat))
    :pattern ((Pulse.Lib.InsertionSort.count @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.InsertionSort.count))
  :named typing_Pulse.Lib.InsertionSort.count))
; free var typing
;;; Fact-ids: Name Pulse.Lib.InsertionSort.inner_invariant; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(74,4-74,19); use=Pulse.Lib.InsertionSort.fst(74,4-74,19)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.TotalOrder.total_order @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x5 @x1)
      (HasType @x6 (FStar.SizeT.t Dummy_value))
      (HasType @x7 (FStar.SizeT.t Dummy_value))
      (HasType @x8 Prims.bool))
     (HasType
      (Pulse.Lib.InsertionSort.inner_invariant @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      Prims.prop))
    :pattern ((Pulse.Lib.InsertionSort.inner_invariant @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_Pulse.Lib.InsertionSort.inner_invariant))
  :named typing_Pulse.Lib.InsertionSort.inner_invariant))
; free var typing
;;; Fact-ids: Name Pulse.Lib.InsertionSort.ordered; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(31,4-31,11); use=Pulse.Lib.InsertionSort.fst(31,4-31,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.TotalOrder.total_order @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (Pulse.Lib.InsertionSort.ordered @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((Pulse.Lib.InsertionSort.ordered @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.InsertionSort.ordered))
  :named typing_Pulse.Lib.InsertionSort.ordered))
; free var typing
;;; Fact-ids: Name Pulse.Lib.InsertionSort.permutation; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(16,4-16,15); use=Pulse.Lib.InsertionSort.fsti(16,4-16,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.TotalOrder.total_order @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (Pulse.Lib.InsertionSort.permutation @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((Pulse.Lib.InsertionSort.permutation @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.InsertionSort.permutation))
  :named typing_Pulse.Lib.InsertionSort.permutation))
; free var typing
;;; Fact-ids: Name Pulse.Lib.InsertionSort.sorted; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(22,4-22,10); use=Pulse.Lib.InsertionSort.fsti(22,4-22,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.TotalOrder.total_order @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (Pulse.Lib.InsertionSort.sorted @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((Pulse.Lib.InsertionSort.sorted @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.InsertionSort.sorted))
  :named typing_Pulse.Lib.InsertionSort.sorted))
; free var typing
;;; Fact-ids: Name Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(10,2-10,9); use=Pulse.Lib.TotalOrder.fst(10,2-10,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.TotalOrder.total_order @u0 @x1)))
     (HasType
      (Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare @u0 @x1 @x2)
      (Tm_arrow_27cc418849843b85d0602c792e95b965 @x1 @u0)))
    :pattern ((Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare @u0 @x1 @x2))
    :qid typing_Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare))
  :named typing_Pulse.Lib.TotalOrder.__proj__Mktotal_order__item__compare))
; free var typing
;;; Fact-ids: Name Pulse.Lib.TotalOrder.flip_order; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(3,4-3,14); use=Pulse.Lib.TotalOrder.fst(3,4-3,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Order.order)
     (HasType (Pulse.Lib.TotalOrder.flip_order @x0) FStar.Order.order))
    :pattern ((Pulse.Lib.TotalOrder.flip_order @x0))
    :qid typing_Pulse.Lib.TotalOrder.flip_order))
  :named typing_Pulse.Lib.TotalOrder.flip_order))
; free var typing
;;; Fact-ids: Name Pulse.Lib.TotalOrder.op_Equals_Equals_Question; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(21,6-21,9); use=Pulse.Lib.TotalOrder.fst(21,6-21,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.TotalOrder.total_order @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (Pulse.Lib.TotalOrder.op_Equals_Equals_Question @u0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((Pulse.Lib.TotalOrder.op_Equals_Equals_Question @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.TotalOrder.op_Equals_Equals_Question))
  :named typing_Pulse.Lib.TotalOrder.op_Equals_Equals_Question))
; free var typing
;;; Fact-ids: Name Pulse.Lib.TotalOrder.op_Greater_Equals_Question; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(22,7-22,9); use=Pulse.Lib.TotalOrder.fst(22,7-22,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.TotalOrder.total_order @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (Pulse.Lib.TotalOrder.op_Greater_Equals_Question @u0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((Pulse.Lib.TotalOrder.op_Greater_Equals_Question @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.TotalOrder.op_Greater_Equals_Question))
  :named typing_Pulse.Lib.TotalOrder.op_Greater_Equals_Question))
; free var typing
;;; Fact-ids: Name Pulse.Lib.TotalOrder.op_Greater_Question; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(20,7-20,8); use=Pulse.Lib.TotalOrder.fst(20,7-20,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.TotalOrder.total_order @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (Pulse.Lib.TotalOrder.op_Greater_Question @u0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((Pulse.Lib.TotalOrder.op_Greater_Question @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.TotalOrder.op_Greater_Question))
  :named typing_Pulse.Lib.TotalOrder.op_Greater_Question))
; free var typing
;;; Fact-ids: Name Pulse.Lib.TotalOrder.op_Less_Equals_Question; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(19,6-19,9); use=Pulse.Lib.TotalOrder.fst(19,6-19,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.TotalOrder.total_order @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (Pulse.Lib.TotalOrder.op_Less_Equals_Question @u0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((Pulse.Lib.TotalOrder.op_Less_Equals_Question @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.TotalOrder.op_Less_Equals_Question))
  :named typing_Pulse.Lib.TotalOrder.op_Less_Equals_Question))
; free var typing
;;; Fact-ids: Name Pulse.Lib.TotalOrder.op_Less_Question; Namespace Pulse.Lib.TotalOrder
(assert
 (! ;; def=Pulse.Lib.TotalOrder.fst(18,6-18,8); use=Pulse.Lib.TotalOrder.fst(18,6-18,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.TotalOrder.total_order @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (Pulse.Lib.TotalOrder.op_Less_Question @u0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((Pulse.Lib.TotalOrder.op_Less_Question @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.TotalOrder.op_Less_Question))
  :named typing_Pulse.Lib.TotalOrder.op_Less_Question))
; typing_Tm_abs_06dd0c028daeb9c8e8f862effae0c83a
;;; Fact-ids: Name Pulse.Lib.InsertionSort.ordered; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(35,11-38,35); use=Pulse.Lib.InsertionSort.fst(35,11-38,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_06dd0c028daeb9c8e8f862effae0c83a @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_arrow_c5405c44f5b7d9a019fe52a999b0646c @u0 @x1 @x2))
    :pattern ((Tm_abs_06dd0c028daeb9c8e8f862effae0c83a @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_06dd0c028daeb9c8e8f862effae0c83a))
  :named typing_Tm_abs_06dd0c028daeb9c8e8f862effae0c83a))
; typing_Tm_abs_31cab0b54fa85c5557f8bb040fe07502
;;; Fact-ids: Name Pulse.Lib.InsertionSort.sorted; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(26,9-27,64); use=Pulse.Lib.InsertionSort.fsti(26,9-27,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_31cab0b54fa85c5557f8bb040fe07502 @u0 @x1 @x2 @x3)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_31cab0b54fa85c5557f8bb040fe07502 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_31cab0b54fa85c5557f8bb040fe07502))
  :named typing_Tm_abs_31cab0b54fa85c5557f8bb040fe07502))
; typing_Tm_abs_44e39ad77b8d0cefb684407c645e3f8c
;;; Fact-ids: Name Pulse.Lib.InsertionSort.permutation; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(20,2-20,40); use=Pulse.Lib.InsertionSort.fsti(20,2-20,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_44e39ad77b8d0cefb684407c645e3f8c @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_44e39ad77b8d0cefb684407c645e3f8c @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_44e39ad77b8d0cefb684407c645e3f8c))
  :named typing_Tm_abs_44e39ad77b8d0cefb684407c645e3f8c))
; typing_Tm_abs_57abf8d5f012ee215bf5392f06eb6ce1
;;; Fact-ids: Name Pulse.Lib.InsertionSort.inner_invariant; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(95,2-95,76); use=Pulse.Lib.InsertionSort.fst(95,2-95,76)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_57abf8d5f012ee215bf5392f06eb6ce1 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_57abf8d5f012ee215bf5392f06eb6ce1 @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_57abf8d5f012ee215bf5392f06eb6ce1))
  :named typing_Tm_abs_57abf8d5f012ee215bf5392f06eb6ce1))
; typing_Tm_abs_6717e09731fde2fa72ae8e2d76bc0fd4
;;; Fact-ids: Name Pulse.Lib.InsertionSort.sorted; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fsti(26,9-27,64); use=Pulse.Lib.InsertionSort.fsti(26,9-27,64)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_6717e09731fde2fa72ae8e2d76bc0fd4 @x0 @u1 @x2 @x3 @x4)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_6717e09731fde2fa72ae8e2d76bc0fd4 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_6717e09731fde2fa72ae8e2d76bc0fd4))
  :named typing_Tm_abs_6717e09731fde2fa72ae8e2d76bc0fd4))
; typing_Tm_abs_a0896797622617b1f209ba31d3a2f7fe
;;; Fact-ids: Name Pulse.Lib.InsertionSort.ordered; Namespace Pulse.Lib.InsertionSort
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(35,11-38,35); use=Pulse.Lib.InsertionSort.fst(35,11-38,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_a0896797622617b1f209ba31d3a2f7fe @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_c5405c44f5b7d9a019fe52a999b0646c @u0 @x1 @x2))
    :pattern ((Tm_abs_a0896797622617b1f209ba31d3a2f7fe @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_a0896797622617b1f209ba31d3a2f7fe))
  :named typing_Tm_abs_a0896797622617b1f209ba31d3a2f7fe))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (HasType FStar.Order.Eq@tok FStar.Order.order) :named typing_tok_FStar.Order.Eq@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (HasType FStar.Order.Gt@tok FStar.Order.order) :named typing_tok_FStar.Order.Gt@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (HasType FStar.Order.Lt@tok FStar.Order.order) :named typing_tok_FStar.Order.Lt@tok))
; unit inversion
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Prims.unit) (= @x1 Tm_unit))
    :pattern ((HasTypeFuel @u0 @x1 Prims.unit))
    :qid unit_inversion))
  :named unit_inversion))
; unit typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Tm_unit Prims.unit) :named unit_typing))
; well-founded ordering on nat (alt)
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      (HasTypeFuel @u0 @x2 Prims.int)
      (> (BoxInt_proj_0 @x1) 0)
      (>= (BoxInt_proj_0 @x2) 0)
      (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1)))
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 Prims.int)
      (HasTypeFuel @u0 @x2 Prims.int)
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 @x1)))
    :qid well-founded-ordering-on-nat))
  :named well-founded-ordering-on-nat))
(push) ;; push{1
; universe local constant
(declare-fun uu___520 () Universe)
(declare-fun label_11 () Bool)
(declare-fun label_10 () Bool)
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun
 Tm_refine_59e39c37fa2d4ecd9dada645aff47eff
 (Universe Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(106,4-108,66); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (HasType
     (Tm_refine_59e39c37fa2d4ecd9dada645aff47eff @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_59e39c37fa2d4ecd9dada645aff47eff @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_59e39c37fa2d4ecd9dada645aff47eff))
  :named refinement_kinding_Tm_refine_59e39c37fa2d4ecd9dada645aff47eff))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(106,4-108,66); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_59e39c37fa2d4ecd9dada645aff47eff @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.InsertionSort.fst(106,4-106,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
      (Valid
       ;; def=Pulse.Lib.InsertionSort.fst(106,4-106,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
       (Pulse.Lib.InsertionSort.inner_invariant @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 (BoxBool false)))
      ;; def=Pulse.Lib.InsertionSort.fst(107,4-107,33); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
      (BoxBool_proj_0
       (Pulse.Lib.TotalOrder.op_Greater_Question
        @u2
        @x3
        @x4
        (FStar.Seq.Base.index @u2 @x3 @x6 (FStar.SizeT.v @x8))
        @x7))
      ;; def=Pulse.Lib.InsertionSort.fst(108,4-108,66); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
      (=
       @x10
       (FStar.Seq.Base.upd
        @u2
        @x3
        @x6
        (Prims.op_Addition (FStar.SizeT.v @x8) (BoxInt 1))
        (FStar.Seq.Base.index @u2 @x3 @x6 (FStar.SizeT.v @x8))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_59e39c37fa2d4ecd9dada645aff47eff @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_59e39c37fa2d4ecd9dada645aff47eff))
  :named refinement_interpretation_Tm_refine_59e39c37fa2d4ecd9dada645aff47eff))
; haseq for Tm_refine_59e39c37fa2d4ecd9dada645aff47eff
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.InsertionSort.fst(106,4-108,66); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_59e39c37fa2d4ecd9dada645aff47eff @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_59e39c37fa2d4ecd9dada645aff47eff @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_59e39c37fa2d4ecd9dada645aff47eff))
  :named haseqTm_refine_59e39c37fa2d4ecd9dada645aff47eff))
; Encoding query formula : forall (t: Type)
;   (_: Pulse.Lib.TotalOrder.total_order t)
;   (s: FStar.Seq.Base.seq t)
;   (s0: FStar.Seq.Base.seq t)
;   (s1: FStar.Seq.Base.seq t)
;   (key: t)
;   (vi: FStar.SizeT.t)
;   (vj: FStar.SizeT.t).
;   (Pulse.Lib.InsertionSort.inner_invariant s s0 key vi vj false ==>
;     (forall (pure_result: Prims.nat).
;         FStar.SizeT.fits pure_result ==>
;         FStar.SizeT.v vi == pure_result ==> FStar.SizeT.v vi < FStar.Seq.Base.length s0)) /\
;   (Pulse.Lib.InsertionSort.inner_invariant s s0 key vi vj false /\
;     FStar.Seq.Base.index s0 (FStar.SizeT.v vi) >? key ==>
;     (forall (pure_result: Prims.nat).
;         FStar.SizeT.fits pure_result ==>
;         FStar.SizeT.v vi == pure_result ==>
;         (forall (return_val: Prims.nat).
;             return_val == FStar.SizeT.v vi ==>
;             FStar.SizeT.v vi == return_val ==>
;             (forall (any_result: Prims.int).
;                 FStar.SizeT.v vi + 1 == any_result ==>
;                 FStar.SizeT.v vi + 1 >= 0 /\
;                 (forall (return_val: Prims.nat).
;                     return_val == FStar.SizeT.v vi + 1 ==>
;                     FStar.SizeT.v vi + 1 == return_val ==>
;                     FStar.SizeT.v vi + 1 < FStar.Seq.Base.length s0 /\
;                     (forall (return_val: n: Prims.nat{n < FStar.Seq.Base.length s0}).
;                         return_val == FStar.SizeT.v vi + 1 ==>
;                         FStar.SizeT.v vi + 1 == return_val ==>
;                         (forall (pure_result: Prims.nat).
;                             FStar.SizeT.fits pure_result ==>
;                             FStar.SizeT.v vi == pure_result ==>
;                             FStar.SizeT.v vi < FStar.Seq.Base.length s0))))))) /\
;   (forall (any_result: Prims.prop).
;       Pulse.Lib.InsertionSort.inner_invariant s s0 key vi vj false /\
;       (FStar.Seq.Base.index s0 (FStar.SizeT.v vi) >? key) /\
;       (s1 ==
;         FStar.Seq.Base.upd s0 (FStar.SizeT.v vi + 1) (FStar.Seq.Base.index s0 (FStar.SizeT.v vi))) ==
;       any_result ==>
;       (Pulse.Lib.InsertionSort.inner_invariant s s0 key vi vj false ==>
;         (forall (pure_result: Prims.nat).
;             FStar.SizeT.fits pure_result ==>
;             FStar.SizeT.v vi == pure_result ==> FStar.SizeT.v vi < FStar.Seq.Base.length s0)) /\
;       (Pulse.Lib.InsertionSort.inner_invariant s s0 key vi vj false /\
;         FStar.Seq.Base.index s0 (FStar.SizeT.v vi) >? key ==>
;         (forall (pure_result: Prims.nat).
;             FStar.SizeT.fits pure_result ==>
;             FStar.SizeT.v vi == pure_result ==>
;             (forall (return_val: Prims.nat).
;                 return_val == FStar.SizeT.v vi ==>
;                 FStar.SizeT.v vi == return_val ==>
;                 (forall (any_result: Prims.int).
;                     FStar.SizeT.v vi + 1 == any_result ==>
;                     FStar.SizeT.v vi + 1 >= 0 /\
;                     (forall (return_val: Prims.nat).
;                         return_val == FStar.SizeT.v vi + 1 ==>
;                         FStar.SizeT.v vi + 1 == return_val ==>
;                         FStar.SizeT.v vi + 1 < FStar.Seq.Base.length s0 /\
;                         (forall (return_val: n: Prims.nat{n < FStar.Seq.Base.length s0}).
;                             return_val == FStar.SizeT.v vi + 1 ==>
;                             FStar.SizeT.v vi + 1 == return_val ==>
;                             (forall (pure_result: Prims.nat).
;                                 FStar.SizeT.fits pure_result ==>
;                                 FStar.SizeT.v vi == pure_result ==>
;                                 FStar.SizeT.v vi < FStar.Seq.Base.length s0))))))) /\
;       (forall (_:
;           Prims.squash (Pulse.Lib.InsertionSort.inner_invariant s s0 key vi vj false /\
;               FStar.Seq.Base.index s0 (FStar.SizeT.v vi) >? key /\
;               s1 ==
;               FStar.Seq.Base.upd s0
;                 (FStar.SizeT.v vi + 1)
;                 (FStar.Seq.Base.index s0 (FStar.SizeT.v vi)))).
;           (* - Could not prove post-condition *)
;           forall (k: Prims.pure_post FStar.SizeT.t).
;             (forall (x: FStar.SizeT.t). {:pattern Prims.guard_free (k x)} k x) ==>
;             ~(vi = (FStar.SizeT.uint_to_t 0 <: FStar.SizeT.t) = true) ==>
;             (forall (b: Prims.bool).
;                 vi = (FStar.SizeT.uint_to_t 0 <: FStar.SizeT.t) == b ==> FStar.SizeT.v vi >= 1))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.Lib.InsertionSort.inner_invariant s s0 key vi vj false /\
;       FStar.Seq.Base.index s0 (FStar.SizeT.v vi) >? key /\
;       s1 ==
;       FStar.Seq.Base.upd s0 (FStar.SizeT.v vi + 1) (FStar.Seq.Base.index s0 (FStar.SizeT.v vi)) /\
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.InsertionSort.inner_invariant s
;             s1
;             key
;             (match vi = (FStar.SizeT.uint_to_t 0 <: FStar.SizeT.t) with
;               | true -> FStar.SizeT.uint_to_t 0 <: FStar.SizeT.t
;               | _ -> FStar.SizeT.sub vi (FStar.SizeT.uint_to_t 1 <: FStar.SizeT.t))
;             vj
;             (vi = (FStar.SizeT.uint_to_t 0 <: FStar.SizeT.t)) ==>
;           p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let step_inner_invariant’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___520))
       (HasType @x1 (Pulse.Lib.TotalOrder.total_order uu___520 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___520 @x0))
       (HasType @x3 (FStar.Seq.Base.seq uu___520 @x0))
       (HasType @x4 (FStar.Seq.Base.seq uu___520 @x0))
       (HasType @x5 @x0)
       (HasType @x6 (FStar.SizeT.t Dummy_value))
       (HasType @x7 (FStar.SizeT.t Dummy_value)))
      ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
      (and
       (implies
        ;; def=Pulse.Lib.InsertionSort.fst(106,4-106,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
        (Valid
         ;; def=Pulse.Lib.InsertionSort.fst(106,4-106,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
         (Pulse.Lib.InsertionSort.inner_invariant
          uu___520
          @x0
          @x1
          @x2
          @x3
          @x5
          @x6
          @x7
          (BoxBool false)))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
        (forall ((@x8 Term))
         (! (implies
           (and
            (HasType @x8 Prims.nat)
            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
            (Valid
             ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
             (FStar.SizeT.fits @x8))
            ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
            (= (FStar.SizeT.v @x6) @x8))
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.InsertionSort.fst(107,17-107,26)
           (or
            label_1
            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
            (<
             (BoxInt_proj_0 (FStar.SizeT.v @x6))
             (BoxInt_proj_0 (FStar.Seq.Base.length uu___520 @x0 @x3)))))
          :qid @query.1)))
       (implies
        ;; def=Pulse.Lib.InsertionSort.fst(106,4-107,33); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
        (and
         ;; def=Pulse.Lib.InsertionSort.fst(106,4-106,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
         (Valid
          ;; def=Pulse.Lib.InsertionSort.fst(106,4-106,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
          (Pulse.Lib.InsertionSort.inner_invariant
           uu___520
           @x0
           @x1
           @x2
           @x3
           @x5
           @x6
           @x7
           (BoxBool false)))
         ;; def=Pulse.Lib.InsertionSort.fst(107,4-107,33); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
         (BoxBool_proj_0
          (Pulse.Lib.TotalOrder.op_Greater_Question
           uu___520
           @x0
           @x1
           (FStar.Seq.Base.index uu___520 @x0 @x3 (FStar.SizeT.v @x6))
           @x5)))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
        (forall ((@x8 Term))
         (! (implies
           (and
            (HasType @x8 Prims.nat)
            ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
            (Valid
             ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
             (FStar.SizeT.fits @x8))
            ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
            (= (FStar.SizeT.v @x6) @x8))
           ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
           (forall ((@x9 Term))
            (! (implies
              (and
               (HasType @x9 Prims.nat)
               ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
               (= @x9 (FStar.SizeT.v @x6))
               ;; def=Pulse.Lib.InsertionSort.fst(106,4-108,66); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
               (= (FStar.SizeT.v @x6) @x9))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
              (forall ((@x10 Term))
               (! (implies
                 (and
                  (HasType @x10 Prims.int)
                  ;; def=Pulse.Lib.InsertionSort.fst(108,22-108,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                  (= (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)) @x10))
                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                 (and
                  ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.InsertionSort.fst(108,22-108,33)
                  (or
                   label_2
                   ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                   (>=
                    (BoxInt_proj_0 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))
                    (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                  (forall ((@x11 Term))
                   (! (implies
                     (and
                      (HasType @x11 Prims.nat)
                      ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                      (= @x11 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))
                      ;; def=FStar.Seq.Base.fsti(56,31-56,50); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                      (= (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)) @x11))
                     ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                     (and
                      ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.InsertionSort.fst(108,21-108,41)
                      (or
                       label_3
                       ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                       (<
                        (BoxInt_proj_0 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))
                        (BoxInt_proj_0 (FStar.Seq.Base.length uu___520 @x0 @x3))))
                      ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                      (forall ((@x12 Term))
                       (! (implies
                         (and
                          (HasType
                           @x12
                           (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___520 @x0 @x3))
                          ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                          (= @x12 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))
                          ;; def=FStar.Seq.Base.fsti(56,31-56,32); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                          (= (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)) @x12))
                         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                         (forall ((@x13 Term))
                          (! (implies
                            (and
                             (HasType @x13 Prims.nat)
                             ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                             (Valid
                              ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                              (FStar.SizeT.fits @x13))
                             ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                             (= (FStar.SizeT.v @x6) @x13))
                            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.InsertionSort.fst(108,56-108,65)
                            (or
                             label_4
                             ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                             (<
                              (BoxInt_proj_0 (FStar.SizeT.v @x6))
                              (BoxInt_proj_0 (FStar.Seq.Base.length uu___520 @x0 @x3)))))
                           :qid @query.7)))
                        :qid @query.6))))
                    :qid @query.5))))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2)))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.prop)
           ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
           (=
            (Prims.l_and
             (Prims.l_and
              (Pulse.Lib.InsertionSort.inner_invariant
               uu___520
               @x0
               @x1
               @x2
               @x3
               @x5
               @x6
               @x7
               (BoxBool false))
              (Prims.b2t
               (Pulse.Lib.TotalOrder.op_Greater_Question
                uu___520
                @x0
                @x1
                (FStar.Seq.Base.index uu___520 @x0 @x3 (FStar.SizeT.v @x6))
                @x5)))
             (Prims.eq2
              uu___520
              (FStar.Seq.Base.seq uu___520 @x0)
              @x4
              (FStar.Seq.Base.upd
               uu___520
               @x0
               @x3
               (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1))
               (FStar.Seq.Base.index uu___520 @x0 @x3 (FStar.SizeT.v @x6)))))
            @x8))
          ;; def=Pulse.Lib.InsertionSort.fst(113,2-113,4); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
          (and
           (implies
            ;; def=Pulse.Lib.InsertionSort.fst(106,4-106,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
            (Valid
             ;; def=Pulse.Lib.InsertionSort.fst(106,4-106,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
             (Pulse.Lib.InsertionSort.inner_invariant
              uu___520
              @x0
              @x1
              @x2
              @x3
              @x5
              @x6
              @x7
              (BoxBool false)))
            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
            (forall ((@x9 Term))
             (! (implies
               (and
                (HasType @x9 Prims.nat)
                ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                (Valid
                 ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                 (FStar.SizeT.fits @x9))
                ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                (= (FStar.SizeT.v @x6) @x9))
               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.InsertionSort.fst(104,2-104,7)
               (or
                label_5
                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                (<
                 (BoxInt_proj_0 (FStar.SizeT.v @x6))
                 (BoxInt_proj_0 (FStar.Seq.Base.length uu___520 @x0 @x3)))))
              :qid @query.9)))
           (implies
            ;; def=Pulse.Lib.InsertionSort.fst(106,4-107,33); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
            (and
             ;; def=Pulse.Lib.InsertionSort.fst(106,4-106,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
             (Valid
              ;; def=Pulse.Lib.InsertionSort.fst(106,4-106,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
              (Pulse.Lib.InsertionSort.inner_invariant
               uu___520
               @x0
               @x1
               @x2
               @x3
               @x5
               @x6
               @x7
               (BoxBool false)))
             ;; def=Pulse.Lib.InsertionSort.fst(107,4-107,33); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
             (BoxBool_proj_0
              (Pulse.Lib.TotalOrder.op_Greater_Question
               uu___520
               @x0
               @x1
               (FStar.Seq.Base.index uu___520 @x0 @x3 (FStar.SizeT.v @x6))
               @x5)))
            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
            (forall ((@x9 Term))
             (! (implies
               (and
                (HasType @x9 Prims.nat)
                ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                (Valid
                 ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                 (FStar.SizeT.fits @x9))
                ;; def=FStar.SizeT.fsti(28,20-28,23); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                (= (FStar.SizeT.v @x6) @x9))
               ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
               (forall ((@x10 Term))
                (! (implies
                  (and
                   (HasType @x10 Prims.nat)
                   ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                   (= @x10 (FStar.SizeT.v @x6))
                   ;; def=Pulse.Lib.InsertionSort.fst(104,2-104,7); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                   (= (FStar.SizeT.v @x6) @x10))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                  (forall ((@x11 Term))
                   (! (implies
                     (and
                      (HasType @x11 Prims.int)
                      ;; def=Pulse.Lib.InsertionSort.fst(108,22-108,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                      (= (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)) @x11))
                     ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                     (and
                      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.InsertionSort.fst(104,2-104,7)
                      (or
                       label_6
                       ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                       (>=
                        (BoxInt_proj_0 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))
                        (BoxInt_proj_0 (BoxInt 0))))
                      ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                      (forall ((@x12 Term))
                       (! (implies
                         (and
                          (HasType @x12 Prims.nat)
                          ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                          (= @x12 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))
                          ;; def=FStar.Seq.Base.fsti(56,31-56,50); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                          (= (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)) @x12))
                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                         (and
                          ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.InsertionSort.fst(104,2-104,7)
                          (or
                           label_7
                           ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                           (<
                            (BoxInt_proj_0 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))
                            (BoxInt_proj_0 (FStar.Seq.Base.length uu___520 @x0 @x3))))
                          ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                          (forall ((@x13 Term))
                           (! (implies
                             (and
                              (HasType
                               @x13
                               (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___520 @x0 @x3))
                              ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                              (= @x13 (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)))
                              ;; def=FStar.Seq.Base.fsti(56,31-56,32); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                              (= (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1)) @x13))
                             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                             (forall ((@x14 Term))
                              (! (implies
                                (and
                                 (HasType @x14 Prims.nat)
                                 ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                                 (Valid
                                  ;; def=FStar.SizeT.fsti(30,21-30,27); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                                  (FStar.SizeT.fits @x14))
                                 ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                                 (= (FStar.SizeT.v @x6) @x14))
                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.InsertionSort.fst(104,2-104,7)
                                (or
                                 label_8
                                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                                 (<
                                  (BoxInt_proj_0 (FStar.SizeT.v @x6))
                                  (BoxInt_proj_0 (FStar.Seq.Base.length uu___520 @x0 @x3)))))
                               :qid @query.15)))
                            :qid @query.14))))
                        :qid @query.13))))
                    :qid @query.12)))
                 :qid @query.11)))
              :qid @query.10)))
           ;; def=Pulse.Lib.InsertionSort.fst(113,2-113,4); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
           (forall ((@x9 Term))
            (! (implies
              (HasType
               @x9
               (Tm_refine_59e39c37fa2d4ecd9dada645aff47eff uu___520 @x0 @x1 @x2 @x3 @x5 @x6 @x7 @x4))
              ;; def=Pulse.Lib.InsertionSort.fst(113,2-113,4); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
              (forall ((@x10 Term))
               (! (implies
                 (and
                  (HasType @x10 (Prims.pure_post U_zero (FStar.SizeT.t Dummy_value)))
                  ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                  (forall ((@x11 Term))
                   (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                     (ApplyTT @x10 @x11))
                    :pattern ((ApplyTT @x10 @x11))
                    :qid @query.18))
                  ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                  (not
                   ;; def=Pulse.Lib.InsertionSort.fst(110,17-110,25); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                   (=
                    (Prims.op_Equality
                     (FStar.SizeT.t Dummy_value)
                     @x6
                     (FStar.SizeT.uint_to_t (BoxInt 0)))
                    (BoxBool true))))
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                 (forall ((@x11 Term))
                  (! (implies
                    (and
                     (HasType @x11 Prims.bool)
                     ;; def=Pulse.Lib.InsertionSort.fst(110,17-110,54); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                     (=
                      (Prims.op_Equality
                       (FStar.SizeT.t Dummy_value)
                       @x6
                       (FStar.SizeT.uint_to_t (BoxInt 0)))
                      @x11))
                    ;; def=FStar.SizeT.fsti(120,12-120,24); use=Pulse.Lib.InsertionSort.fst(109,11-112,41)
                    (or
                     label_9
                     ;; def=FStar.SizeT.fsti(120,12-120,24); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                     (>= (BoxInt_proj_0 (FStar.SizeT.v @x6)) (BoxInt_proj_0 (BoxInt 1)))))
                   :qid @query.19)))
                :qid @query.17)))
             :qid @query.16))))
         :qid @query.8))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.InsertionSort.fst(106,4-106,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
           (Valid
            ;; def=Pulse.Lib.InsertionSort.fst(106,4-106,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
            (Pulse.Lib.InsertionSort.inner_invariant
             uu___520
             @x0
             @x1
             @x2
             @x3
             @x5
             @x6
             @x7
             (BoxBool false)))
           ;; def=Pulse.Lib.InsertionSort.fst(107,4-107,33); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
           (BoxBool_proj_0
            (Pulse.Lib.TotalOrder.op_Greater_Question
             uu___520
             @x0
             @x1
             (FStar.Seq.Base.index uu___520 @x0 @x3 (FStar.SizeT.v @x6))
             @x5))
           ;; def=Pulse.Lib.InsertionSort.fst(108,4-108,66); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
           (=
            @x4
            (FStar.Seq.Base.upd
             uu___520
             @x0
             @x3
             (Prims.op_Addition (FStar.SizeT.v @x6) (BoxInt 1))
             (FStar.Seq.Base.index uu___520 @x0 @x3 (FStar.SizeT.v @x6))))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
           (forall ((@x9 Term))
            (! (implies
              (and
               (or label_10 (HasType @x9 Prims.unit))
               ;; def=Pulse.Lib.InsertionSort.fst(112,4-112,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
               (or
                label_11
                ;; def=Pulse.Lib.InsertionSort.fst(112,4-112,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                (Valid
                 ;; def=Pulse.Lib.InsertionSort.fst(112,4-112,40); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                 (Pulse.Lib.InsertionSort.inner_invariant
                  uu___520
                  @x0
                  @x1
                  @x2
                  @x4
                  @x5
                  (let
                    ((@lb10
                      (Prims.op_Equality
                       (FStar.SizeT.t Dummy_value)
                       @x6
                       (FStar.SizeT.uint_to_t (BoxInt 0)))))
                   (ite
                    (= @lb10 (BoxBool true))
                    (FStar.SizeT.uint_to_t (BoxInt 0))
                    (FStar.SizeT.sub @x6 (FStar.SizeT.uint_to_t (BoxInt 1)))))
                  @x7
                  (Prims.op_Equality
                   (FStar.SizeT.t Dummy_value)
                   @x6
                   (FStar.SizeT.uint_to_t (BoxInt 0)))))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
               (ApplyTT @x8 @x9)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.InsertionSort.fst(113,2-113,4)
                (ApplyTT @x8 @x9)))
             :qid @query.21)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x9 Term))
           (! (implies
             (HasType @x9 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x8 @x9)))
            :qid @query.22)))
         :qid @query.20))))
     :qid @query)))
  :named @query))
(set-option :rlimit 12500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_11")
(echo "label_10")
(echo "label_9")
(echo "label_8")
(echo "label_7")
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.InsertionSort.step_inner_invariant, 1)
; STATUS: unsat
