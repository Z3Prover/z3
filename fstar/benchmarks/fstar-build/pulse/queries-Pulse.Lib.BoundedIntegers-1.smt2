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

(declare-fun FStar.Pervasives.id (Universe Term Term) Term)
(declare-fun FStar.Pervasives.id@tok (Universe) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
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
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.gt (Term Term Term) Term)
(declare-fun FStar.UInt.gte (Term Term Term) Term)
(declare-fun FStar.UInt.lt (Term Term Term) Term)
(declare-fun FStar.UInt.lte (Term Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.mod (Term Term Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun FStar.UInt64.add (Term Term) Term)
(declare-fun FStar.UInt64.div (Term Term) Term)
(declare-fun FStar.UInt64.gt (Term Term) Term)
(declare-fun FStar.UInt64.gte (Term Term) Term)
(declare-fun FStar.UInt64.lt (Term Term) Term)
(declare-fun FStar.UInt64.lte (Term Term) Term)
(declare-fun FStar.UInt64.rem (Term Term) Term)
(declare-fun FStar.UInt64.sub (Term Term) Term)
(declare-fun FStar.UInt64.t (Dummy_sort) Term)
(declare-fun FStar.UInt64.uint_to_t (Term) Term)
(declare-fun FStar.UInt64.uint_to_t@tok () Term)
(declare-fun FStar.UInt64.v (Term) Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.unit () Term)
; Constructor
(declare-fun
 Pulse.Lib.BoundedIntegers.Mkbounded_int
 (Term Term Term Term Term Term Term Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun Pulse.Lib.BoundedIntegers.Mkbounded_int_@fits (Term) Term)
; Projector
(declare-fun Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Greater (Term) Term)
; Projector
(declare-fun Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Greater_Equals (Term) Term)
; Projector
(declare-fun Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Less (Term) Term)
; Projector
(declare-fun Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Less_Equals (Term) Term)
; Projector
(declare-fun Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Percent (Term) Term)
; Projector
(declare-fun Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Plus (Term) Term)
; Projector
(declare-fun Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Slash (Term) Term)
; Projector
(declare-fun Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Subtraction (Term) Term)
; Projector
(declare-fun Pulse.Lib.BoundedIntegers.Mkbounded_int_@properties (Term) Term)
; Projector
(declare-fun Pulse.Lib.BoundedIntegers.Mkbounded_int_@t (Term) Term)
; Projector
(declare-fun Pulse.Lib.BoundedIntegers.Mkbounded_int_@u (Term) Term)
; Projector
(declare-fun Pulse.Lib.BoundedIntegers.Mkbounded_int_@v (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals (Term Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v (Term Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok () Term)
; Constructor
(declare-fun Pulse.Lib.BoundedIntegers.bounded_int (Term) Term)
; token
(declare-fun Pulse.Lib.BoundedIntegers.bounded_int@tok () Term)
(declare-fun Pulse.Lib.BoundedIntegers.bounded_int_int (Dummy_sort) Term)
(declare-fun Pulse.Lib.BoundedIntegers.fits_t (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Less_Equals (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Less_Equals@tok () Term)
(declare-fun Tm_abs_14d2b0d0c0696de9a0d700b4311e2a43 () Term)
(declare-fun Tm_abs_1c3d850187beb6f47c1eff641b705f9f () Term)
(declare-fun Tm_abs_3ac41043f5916fda181399393c3d8ba1 () Term)
(declare-fun Tm_abs_418a951de73adf75d5647448ca1e33ee () Term)
(declare-fun Tm_abs_5daa361d85b984667fcfe2934a74c971 (Term) Term)
(declare-fun Tm_abs_6e8f37545bcb7de59c31a09ae7dc7709 () Term)
(declare-fun Tm_abs_8154ab71284c4a913019d0826babcbe6 () Term)
(declare-fun Tm_abs_cb2beec7a4fef604eeb3399dd7af7404 () Term)
(declare-fun Tm_abs_d5877b1288b93e8d3523f2652f6bfc84 () Term)
(declare-fun Tm_abs_e55f1efb8e787e6fd29c4794771ae0d5 () Term)
(declare-fun Tm_abs_f8b7175ad4f28c0bc3c11371abe1d18d () Term)
; x: FStar.UInt.uint_t 64 -> Prims.Pure t
(declare-fun Tm_arrow_0a7b550d26d1f7783c7c5e1990842388 () Term)
; x: t -> y: t -> Pure t
(declare-fun Tm_arrow_2005f98983732b42c0f32f1443ef819b (Term Term Term) Term)
; x: t -> y: t -> b: bool{b = (v x < v y)}
(declare-fun Tm_arrow_24d0be923ae50efe135f765200d37e4c (Term Term) Term)
; x: int -> y: int -> b: bool{b = (id x >= id y)}
(declare-fun Tm_arrow_2c388bd9024dc5968f2ac2051d66cbf1 () Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> b: bool{b = (projectee.v x <= projectee.v y)}
(declare-fun Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb (Term) Term)
; _: int -> int
(declare-fun Tm_arrow_35447810753695c4fe25c93af1251992 () Term)
; x: Prims.int -> Prims.prop
(declare-fun Tm_arrow_3a9c22ddc54716caa0276c05e792d97e () Term)
; x: t -> y: t -> b: bool{b = (projectee.v x <= projectee.v y)}
(declare-fun Tm_arrow_421ed44d5cef1378ccfe6887cb389f0d (Term Term) Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> b: bool{b = (projectee.v x <= projectee.v y)}
(declare-fun Tm_arrow_4cc22664b24a0bdea04f18df60ce348c () Term)
; x: t -> y: t -> Pure t
(declare-fun Tm_arrow_530f1c37a4f2c431d2660f2074118d65 (Term Term Term) Term)
; x: t -> y: t -> b: bool{b = (v x >= v y)}
(declare-fun Tm_arrow_54b8876c0a1e8c57aef13421643e1d3a (Term Term) Term)
; x: t -> y: t -> Pure t
(declare-fun Tm_arrow_74580e67f2a221c32ffcc01efe687ba2 (Term Term Term) Term)
; y: t -> b: bool{b = (projectee.v x <= projectee.v y)}
(declare-fun Tm_arrow_900bb2b062a91e576fa30134a2272842 (Term Term Term) Term)
; x: int -> y: int -> b: bool{b = (id x <= id y)}
(declare-fun Tm_arrow_9c7bc8eabfde210a1ed7e3e28b25a4ce () Term)
; projectee: bounded_int t -> _: t -> Prims.GTot int
(declare-fun Tm_arrow_a3365891894ca320d60c158b491d11f2 () Term)
; x: int -> y: int -> b: bool{b = (id x < id y)}
(declare-fun Tm_arrow_af12f091eaaf81dbb449a28881c2ba47 () Term)
; x: t -> y: t -> b: bool{b = (v x <= v y)}
(declare-fun Tm_arrow_b4fefcca33ccc8c5d81e439723e070d8 (Term Term) Term)
; x: t -> y: t -> b: bool{b = (v x > v y)}
(declare-fun Tm_arrow_d1aab6c34ff8dc39b5e738c12653f09a (Term Term) Term)
; x: a -> a
(declare-fun Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c (Universe) Term)
; x: t -> y: t -> Pure t
(declare-fun Tm_arrow_eb8d68000fa1e0056852ddf256510a92 (Term Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; x: int -> y: int -> b: bool{b = (id x > id y)}
(declare-fun Tm_arrow_eeff071be6ff47cb4eb178b42d7b6750 () Term)
; x: t -> y: t -> b: bool{b = (projectee.v x <= projectee.v y)}
(declare-fun Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982 (Term Term) Term)
; _: fits_t fits -> Prims.GTot t
(declare-fun Tm_ghost_arrow_5b3eb9b369fd60dbe26832458f1fbb6d (Term Term) Term)
; _: t -> Prims.GTot int
(declare-fun Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b (Term) Term)
(declare-fun Tm_refine_06f2bf4950bb76094f7b7f43daea2409 (Term Term) Term)
(declare-fun Tm_refine_0722e9115d2a1be8d90527397d01011c (Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_273f2eed36c66721a570d133ceb0e799 (Term Term Term Term) Term)
(declare-fun Tm_refine_2905e4cd1a81244ae97dc5c62563e060 (Term Term) Term)
(declare-fun Tm_refine_2c9509c4fdf356ea8b390762a509ebbb (Term) Term)
(declare-fun Tm_refine_2cdd0b779b7e65376ec1ec73cce4cdb4 (Term Term Term) Term)
(declare-fun Tm_refine_32d3ffa59ff922666b66efa200e0f77d (Term Term Term) Term)
(declare-fun Tm_refine_3794f0be703da817a572380f72b813d3 (Term Term Term Term) Term)
(declare-fun Tm_refine_38ce9442adebae4d75bbe3c281dbb3a6 (Term Term Term) Term)
(declare-fun Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 (Term) Term)
(declare-fun Tm_refine_4db8ba22c4504a66577a2159dcc603cd (Term Term) Term)
(declare-fun Tm_refine_50c22e3613053f7070cbf8fb7d96f9c3 (Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_55034eb0b7285efc4cb3be441d0a887c (Term Term Term) Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_92f2f20f00cb8521034edbe18626f521 (Term Term) Term)
(declare-fun Tm_refine_94d25b6e0041d543efd58300424ecc37 () Term)
(declare-fun Tm_refine_9b6814fd42e45bedf339f7a6d66952ad (Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_9d7ec74f4769f0fc0a7fcc42f2112ab2 (Term Term) Term)
(declare-fun Tm_refine_af6a22a26901b935247847c8aec50b22 (Term Term) Term)
(declare-fun Tm_refine_b0da9631d68d0c14bcd2b23c747e4caa (Term Term Term Term) Term)
(declare-fun Tm_refine_b307cb6c61c347a04b3f6a6705bcf010 (Term Term Term Term) Term)
(declare-fun Tm_refine_bc552b2c624e2add758b3ac761c0c563 (Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
(declare-fun Tm_refine_f8b109cf0bbd087eb4f8cc452f586057 (Term Term Term Term) Term)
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
(define-fun is-Pulse.Lib.BoundedIntegers.Mkbounded_int ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 182)
  (=
   __@x0
   (Pulse.Lib.BoundedIntegers.Mkbounded_int
    (Pulse.Lib.BoundedIntegers.Mkbounded_int_@t __@x0)
    (Pulse.Lib.BoundedIntegers.Mkbounded_int_@fits __@x0)
    (Pulse.Lib.BoundedIntegers.Mkbounded_int_@v __@x0)
    (Pulse.Lib.BoundedIntegers.Mkbounded_int_@u __@x0)
    (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Plus __@x0)
    (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Subtraction __@x0)
    (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Less __@x0)
    (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Less_Equals __@x0)
    (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Greater __@x0)
    (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Greater_Equals __@x0)
    (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Percent __@x0)
    (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Slash __@x0)
    (Pulse.Lib.BoundedIntegers.Mkbounded_int_@properties __@x0)))))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (= (Prims.pow2 @x0) (Prims.pow2.fuel_instrumented MaxFuel @x0))
    :pattern ((Prims.pow2 @x0))
    :qid @fuel_correspondence_Prims.pow2.fuel_instrumented))
  :named @fuel_correspondence_Prims.pow2.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (= (Prims.pow2.fuel_instrumented (SFuel @u0) @x1) (Prims.pow2.fuel_instrumented ZFuel @x1))
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_Prims.pow2.fuel_instrumented))
  :named @fuel_irrelevance_Prims.pow2.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.id @u0 @x1 @x2) (ApplyTT (ApplyTT (FStar.Pervasives.id@tok @u0) @x1) @x2))
    :pattern ((FStar.Pervasives.id @u0 @x1 @x2))
    :qid @kick_partial_app_ac213afe5012518243c31fde38e79523))
  :named @kick_partial_app_ac213afe5012518243c31fde38e79523))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok))
  :named @kick_partial_app_d084e57418f793d30d90436f652a4683))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_unsigned; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_unsigned; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.op_Less_Equals@tok))
  :named @kick_partial_app_ece060e1c458b5017dc7976f616a1676))
; interpretation_Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c
;;; Fact-ids: Name FStar.Pervasives.id; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(130,9-130,16); use=FStar.Pervasives.fsti(130,12-130,28)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c @u1))
     (and
      ;; def=FStar.Pervasives.fsti(130,9-130,16); use=FStar.Pervasives.fsti(130,12-130,28)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Pervasives_interpretation_Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.fsti(130,9-130,16); use=FStar.Pervasives.fsti(130,12-130,28)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Pervasives_interpretation_Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c @u1)))
    :qid FStar.Pervasives_interpretation_Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c))
  :named FStar.Pervasives_interpretation_Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c))
; interpretation_Tm_arrow_3a9c22ddc54716caa0276c05e792d97e
;;; Fact-ids: Name FStar.UInt32.fits; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(53,12-53,23); use=FStar.UInt32.fsti(53,12-53,23)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_3a9c22ddc54716caa0276c05e792d97e)
     (and
      ;; def=FStar.UInt32.fsti(53,12-53,23); use=FStar.UInt32.fsti(53,12-53,23)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.UInt32_interpretation_Tm_arrow_3a9c22ddc54716caa0276c05e792d97e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_3a9c22ddc54716caa0276c05e792d97e))
    :qid FStar.UInt32_interpretation_Tm_arrow_3a9c22ddc54716caa0276c05e792d97e))
  :named FStar.UInt32_interpretation_Tm_arrow_3a9c22ddc54716caa0276c05e792d97e))
; interpretation_Tm_arrow_0a7b550d26d1f7783c7c5e1990842388
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,17-57,35); use=FStar.UInt64.fsti(57,17-57,35)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_0a7b550d26d1f7783c7c5e1990842388)
     (and
      ;; def=FStar.UInt64.fsti(57,17-57,35); use=FStar.UInt64.fsti(57,17-57,35)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.UInt.uint_t (BoxInt 64)))
         (HasType (ApplyTT @x0 @x1) (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.UInt64_interpretation_Tm_arrow_0a7b550d26d1f7783c7c5e1990842388.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_0a7b550d26d1f7783c7c5e1990842388))
    :qid FStar.UInt64_interpretation_Tm_arrow_0a7b550d26d1f7783c7c5e1990842388))
  :named FStar.UInt64_interpretation_Tm_arrow_0a7b550d26d1f7783c7c5e1990842388))
; interpretation_Tm_arrow_35447810753695c4fe25c93af1251992
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,14-526,28); use=Prims.fst(526,14-526,28)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_35447810753695c4fe25c93af1251992)
     (and
      ;; def=Prims.fst(526,14-526,28); use=Prims.fst(526,14-526,28)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (HasType (ApplyTT @x0 @x1) Prims.int))
        :pattern ((ApplyTT @x0 @x1))
        :qid Prims_interpretation_Tm_arrow_35447810753695c4fe25c93af1251992.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_35447810753695c4fe25c93af1251992))
    :qid Prims_interpretation_Tm_arrow_35447810753695c4fe25c93af1251992))
  :named Prims_interpretation_Tm_arrow_35447810753695c4fe25c93af1251992))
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
; interpretation_Tm_arrow_2005f98983732b42c0f32f1443ef819b
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(30,15-30,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2005f98983732b42c0f32f1443ef819b @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(30,15-30,33)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(30,44-30,60); use=Pulse.Lib.BoundedIntegers.fst(30,44-30,60)
          (Valid
           ;; def=Pulse.Lib.BoundedIntegers.fst(30,44-30,60); use=Pulse.Lib.BoundedIntegers.fst(30,44-30,60)
           (ApplyTT @x1 (Prims.op_Subtraction (ApplyTT @x2 @x4) (ApplyTT @x2 @x5))))
          (HasType @x4 @x3)
          (HasType @x5 @x3))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_b0da9631d68d0c14bcd2b23c747e4caa @x2 @x4 @x5 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2005f98983732b42c0f32f1443ef819b.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(30,15-30,33)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x3) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2005f98983732b42c0f32f1443ef819b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2005f98983732b42c0f32f1443ef819b @x1 @x2 @x3)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2005f98983732b42c0f32f1443ef819b))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2005f98983732b42c0f32f1443ef819b))
; interpretation_Tm_arrow_24d0be923ae50efe135f765200d37e4c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-31,52); use=Pulse.Lib.BoundedIntegers.fst(31,15-31,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_24d0be923ae50efe135f765200d37e4c @x1 @x2))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-31,52); use=Pulse.Lib.BoundedIntegers.fst(31,15-31,52)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (Tm_refine_2cdd0b779b7e65376ec1ec73cce4cdb4 @x2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_24d0be923ae50efe135f765200d37e4c.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-31,52); use=Pulse.Lib.BoundedIntegers.fst(31,15-31,52)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_24d0be923ae50efe135f765200d37e4c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_24d0be923ae50efe135f765200d37e4c @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_24d0be923ae50efe135f765200d37e4c))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_24d0be923ae50efe135f765200d37e4c))
; interpretation_Tm_arrow_2c388bd9024dc5968f2ac2051d66cbf1
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Prims.fst(520,17-520,20); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2c388bd9024dc5968f2ac2051d66cbf1)
     (and
      ;; def=Prims.fst(520,17-520,20); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_50c22e3613053f7070cbf8fb7d96f9c3 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2c388bd9024dc5968f2ac2051d66cbf1.1))
      (IsTotFun @x0)
      ;; def=Prims.fst(520,17-520,20); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2c388bd9024dc5968f2ac2051d66cbf1.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_2c388bd9024dc5968f2ac2051d66cbf1))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2c388bd9024dc5968f2ac2051d66cbf1))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2c388bd9024dc5968f2ac2051d66cbf1))
; interpretation_Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb @x1))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,8)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Pulse.Lib.BoundedIntegers.bounded_int @x1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_421ed44d5cef1378ccfe6887cb389f0d @x1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb @x1)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb))
; interpretation_Tm_arrow_421ed44d5cef1378ccfe6887cb389f0d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_421ed44d5cef1378ccfe6887cb389f0d @x1 @x2))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,8)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_900bb2b062a91e576fa30134a2272842 @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_421ed44d5cef1378ccfe6887cb389f0d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_421ed44d5cef1378ccfe6887cb389f0d @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_421ed44d5cef1378ccfe6887cb389f0d))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_421ed44d5cef1378ccfe6887cb389f0d))
; interpretation_Tm_arrow_4cc22664b24a0bdea04f18df60ce348c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,8)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_4cc22664b24a0bdea04f18df60ce348c)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,8)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_4cc22664b24a0bdea04f18df60ce348c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_4cc22664b24a0bdea04f18df60ce348c))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_4cc22664b24a0bdea04f18df60ce348c))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_4cc22664b24a0bdea04f18df60ce348c))
; interpretation_Tm_arrow_530f1c37a4f2c431d2660f2074118d65
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(29,15-29,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_530f1c37a4f2c431d2660f2074118d65 @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(29,15-29,33)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(29,44-29,60)
          (Valid
           ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(29,44-29,60)
           (ApplyTT @x1 (Prims.op_Addition (ApplyTT @x2 @x4) (ApplyTT @x2 @x5))))
          (HasType @x4 @x3)
          (HasType @x5 @x3))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_f8b109cf0bbd087eb4f8cc452f586057 @x2 @x4 @x5 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_530f1c37a4f2c431d2660f2074118d65.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(29,15-29,33)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x3) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_530f1c37a4f2c431d2660f2074118d65.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_530f1c37a4f2c431d2660f2074118d65 @x1 @x2 @x3)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_530f1c37a4f2c431d2660f2074118d65))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_530f1c37a4f2c431d2660f2074118d65))
; interpretation_Tm_arrow_54b8876c0a1e8c57aef13421643e1d3a
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-34,54); use=Pulse.Lib.BoundedIntegers.fst(34,16-34,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_54b8876c0a1e8c57aef13421643e1d3a @x1 @x2))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-34,54); use=Pulse.Lib.BoundedIntegers.fst(34,16-34,54)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (Tm_refine_32d3ffa59ff922666b66efa200e0f77d @x2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_54b8876c0a1e8c57aef13421643e1d3a.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-34,54); use=Pulse.Lib.BoundedIntegers.fst(34,16-34,54)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_54b8876c0a1e8c57aef13421643e1d3a.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_54b8876c0a1e8c57aef13421643e1d3a @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_54b8876c0a1e8c57aef13421643e1d3a))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_54b8876c0a1e8c57aef13421643e1d3a))
; interpretation_Tm_arrow_74580e67f2a221c32ffcc01efe687ba2
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(36,15-36,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_74580e67f2a221c32ffcc01efe687ba2 @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(36,15-36,33)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(36,44-36,52); use=Pulse.Lib.BoundedIntegers.fst(36,44-36,52)
          (not (= (ApplyTT @x1 @x5) (BoxInt 0)))
          ;; def=Pulse.Lib.BoundedIntegers.fst(36,56-36,72); use=Pulse.Lib.BoundedIntegers.fst(36,56-36,72)
          (Valid
           ;; def=Pulse.Lib.BoundedIntegers.fst(36,56-36,72); use=Pulse.Lib.BoundedIntegers.fst(36,56-36,72)
           (ApplyTT @x2 (Prims.op_Division (ApplyTT @x1 @x4) (ApplyTT @x1 @x5))))
          (HasType @x4 @x3)
          (HasType @x5 @x3))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_3794f0be703da817a572380f72b813d3 @x1 @x4 @x5 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_74580e67f2a221c32ffcc01efe687ba2.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(36,15-36,33)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x3) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_74580e67f2a221c32ffcc01efe687ba2.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_74580e67f2a221c32ffcc01efe687ba2 @x1 @x2 @x3)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_74580e67f2a221c32ffcc01efe687ba2))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_74580e67f2a221c32ffcc01efe687ba2))
; interpretation_Tm_arrow_900bb2b062a91e576fa30134a2272842
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_900bb2b062a91e576fa30134a2272842 @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,8)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_b307cb6c61c347a04b3f6a6705bcf010 @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_900bb2b062a91e576fa30134a2272842.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_900bb2b062a91e576fa30134a2272842 @x1 @x2 @x3)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_900bb2b062a91e576fa30134a2272842))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_900bb2b062a91e576fa30134a2272842))
; interpretation_Tm_arrow_9c7bc8eabfde210a1ed7e3e28b25a4ce
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Prims.fst(520,17-520,20); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_9c7bc8eabfde210a1ed7e3e28b25a4ce)
     (and
      ;; def=Prims.fst(520,17-520,20); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_af6a22a26901b935247847c8aec50b22 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_9c7bc8eabfde210a1ed7e3e28b25a4ce.1))
      (IsTotFun @x0)
      ;; def=Prims.fst(520,17-520,20); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_9c7bc8eabfde210a1ed7e3e28b25a4ce.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_9c7bc8eabfde210a1ed7e3e28b25a4ce))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_9c7bc8eabfde210a1ed7e3e28b25a4ce))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_9c7bc8eabfde210a1ed7e3e28b25a4ce))
; interpretation_Tm_arrow_a3365891894ca320d60c158b491d11f2
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-27,21); use=Pulse.Lib.BoundedIntegers.fst(25,6-27,21)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_a3365891894ca320d60c158b491d11f2)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-27,21); use=Pulse.Lib.BoundedIntegers.fst(25,6-27,21)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 (Pulse.Lib.BoundedIntegers.bounded_int @x1)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b @x1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_a3365891894ca320d60c158b491d11f2.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-27,21); use=Pulse.Lib.BoundedIntegers.fst(25,6-27,21)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_a3365891894ca320d60c158b491d11f2.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_a3365891894ca320d60c158b491d11f2))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_a3365891894ca320d60c158b491d11f2))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_a3365891894ca320d60c158b491d11f2))
; interpretation_Tm_arrow_af12f091eaaf81dbb449a28881c2ba47
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Prims.fst(520,17-520,20); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_af12f091eaaf81dbb449a28881c2ba47)
     (and
      ;; def=Prims.fst(520,17-520,20); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_92f2f20f00cb8521034edbe18626f521 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_af12f091eaaf81dbb449a28881c2ba47.1))
      (IsTotFun @x0)
      ;; def=Prims.fst(520,17-520,20); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_af12f091eaaf81dbb449a28881c2ba47.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_af12f091eaaf81dbb449a28881c2ba47))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_af12f091eaaf81dbb449a28881c2ba47))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_af12f091eaaf81dbb449a28881c2ba47))
; interpretation_Tm_arrow_b4fefcca33ccc8c5d81e439723e070d8
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-32,54); use=Pulse.Lib.BoundedIntegers.fst(32,16-32,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b4fefcca33ccc8c5d81e439723e070d8 @x1 @x2))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-32,54); use=Pulse.Lib.BoundedIntegers.fst(32,16-32,54)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (Tm_refine_55034eb0b7285efc4cb3be441d0a887c @x2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b4fefcca33ccc8c5d81e439723e070d8.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-32,54); use=Pulse.Lib.BoundedIntegers.fst(32,16-32,54)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b4fefcca33ccc8c5d81e439723e070d8.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b4fefcca33ccc8c5d81e439723e070d8 @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b4fefcca33ccc8c5d81e439723e070d8))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b4fefcca33ccc8c5d81e439723e070d8))
; interpretation_Tm_arrow_d1aab6c34ff8dc39b5e738c12653f09a
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-33,52); use=Pulse.Lib.BoundedIntegers.fst(33,15-33,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d1aab6c34ff8dc39b5e738c12653f09a @x1 @x2))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-33,52); use=Pulse.Lib.BoundedIntegers.fst(33,15-33,52)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (Tm_refine_38ce9442adebae4d75bbe3c281dbb3a6 @x2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_d1aab6c34ff8dc39b5e738c12653f09a.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-33,52); use=Pulse.Lib.BoundedIntegers.fst(33,15-33,52)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_d1aab6c34ff8dc39b5e738c12653f09a.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d1aab6c34ff8dc39b5e738c12653f09a @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_d1aab6c34ff8dc39b5e738c12653f09a))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_d1aab6c34ff8dc39b5e738c12653f09a))
; interpretation_Tm_arrow_eb8d68000fa1e0056852ddf256510a92
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(35,15-35,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eb8d68000fa1e0056852ddf256510a92 @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(35,15-35,33)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(35,44-35,74); use=Pulse.Lib.BoundedIntegers.fst(35,44-35,74)
          (> (BoxInt_proj_0 (ApplyTT @x1 @x5)) (BoxInt_proj_0 (BoxInt 0)))
          ;; def=Pulse.Lib.BoundedIntegers.fst(35,78-35,94); use=Pulse.Lib.BoundedIntegers.fst(35,78-35,94)
          (Valid
           ;; def=Pulse.Lib.BoundedIntegers.fst(35,78-35,94); use=Pulse.Lib.BoundedIntegers.fst(35,78-35,94)
           (ApplyTT @x2 (Prims.op_Modulus (ApplyTT @x1 @x4) (ApplyTT @x1 @x5))))
          (HasType @x4 @x3)
          (HasType @x5 @x3))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_273f2eed36c66721a570d133ceb0e799 @x1 @x4 @x5 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_eb8d68000fa1e0056852ddf256510a92.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(35,15-35,33)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x3) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_eb8d68000fa1e0056852ddf256510a92.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eb8d68000fa1e0056852ddf256510a92 @x1 @x2 @x3)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_eb8d68000fa1e0056852ddf256510a92))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_eb8d68000fa1e0056852ddf256510a92))
; interpretation_Tm_arrow_eeff071be6ff47cb4eb178b42d7b6750
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Prims.fst(520,17-520,20); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_eeff071be6ff47cb4eb178b42d7b6750)
     (and
      ;; def=Prims.fst(520,17-520,20); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_9d7ec74f4769f0fc0a7fcc42f2112ab2 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_eeff071be6ff47cb4eb178b42d7b6750.1))
      (IsTotFun @x0)
      ;; def=Prims.fst(520,17-520,20); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_eeff071be6ff47cb4eb178b42d7b6750.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_eeff071be6ff47cb4eb178b42d7b6750))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_eeff071be6ff47cb4eb178b42d7b6750))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_eeff071be6ff47cb4eb178b42d7b6750))
; interpretation_Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982 @x1 @x2))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,54)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (Tm_refine_b307cb6c61c347a04b3f6a6705bcf010 @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,54)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982 @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982))
; interpretation_Tm_ghost_arrow_5b3eb9b369fd60dbe26832458f1fbb6d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-28,19); use=Pulse.Lib.BoundedIntegers.fst(28,8-28,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_5b3eb9b369fd60dbe26832458f1fbb6d @x1 @x2))
     ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-28,19); use=Pulse.Lib.BoundedIntegers.fst(28,8-28,29)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 (Pulse.Lib.BoundedIntegers.fits_t @x1))
        (HasType (ApplyTT @x0 @x3) @x2))
       :pattern ((ApplyTT @x0 @x3))
       :qid
        Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_5b3eb9b369fd60dbe26832458f1fbb6d.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_5b3eb9b369fd60dbe26832458f1fbb6d @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_5b3eb9b369fd60dbe26832458f1fbb6d))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_5b3eb9b369fd60dbe26832458f1fbb6d))
; interpretation_Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-27,21); use=Pulse.Lib.BoundedIntegers.fst(27,8-27,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b @x1))
     ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-27,21); use=Pulse.Lib.BoundedIntegers.fst(27,8-27,21)
     (forall ((@x2 Term))
      (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.int))
       :pattern ((ApplyTT @x0 @x2))
       :qid
        Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b @x1)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b))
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
; Constructor distinct
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(47,8-47,9); use=FStar.UInt64.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt64.t @u0)))
    :pattern ((FStar.UInt64.t @u0))
    :qid constructor_distinct_FStar.UInt64.t))
  :named constructor_distinct_FStar.UInt64.t))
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
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     182
     (Term_constr_id
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12)))
    :pattern
     ((Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid constructor_distinct_Pulse.Lib.BoundedIntegers.Mkbounded_int))
  :named constructor_distinct_Pulse.Lib.BoundedIntegers.Mkbounded_int))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall ((@x0 Term))
   (! (= 144 (Term_constr_id (Pulse.Lib.BoundedIntegers.bounded_int @x0)))
    :pattern ((Pulse.Lib.BoundedIntegers.bounded_int @x0))
    :qid constructor_distinct_Pulse.Lib.BoundedIntegers.bounded_int))
  :named constructor_distinct_Pulse.Lib.BoundedIntegers.bounded_int))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13)
      (Pulse.Lib.BoundedIntegers.bounded_int @x14))
     (and
      (HasTypeFuel @u0 @x14 Prims.eqtype)
      (HasTypeFuel @u0 @x2 Tm_arrow_3a9c22ddc54716caa0276c05e792d97e)
      (HasTypeFuel @u0 @x3 (Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b @x14))
      (HasTypeFuel @u0 @x4 (Tm_ghost_arrow_5b3eb9b369fd60dbe26832458f1fbb6d @x2 @x14))
      (HasTypeFuel @u0 @x5 (Tm_arrow_530f1c37a4f2c431d2660f2074118d65 @x2 @x3 @x14))
      (HasTypeFuel @u0 @x6 (Tm_arrow_2005f98983732b42c0f32f1443ef819b @x2 @x3 @x14))
      (HasTypeFuel @u0 @x7 (Tm_arrow_24d0be923ae50efe135f765200d37e4c @x14 @x3))
      (HasTypeFuel @u0 @x8 (Tm_arrow_b4fefcca33ccc8c5d81e439723e070d8 @x14 @x3))
      (HasTypeFuel @u0 @x9 (Tm_arrow_d1aab6c34ff8dc39b5e738c12653f09a @x14 @x3))
      (HasTypeFuel @u0 @x10 (Tm_arrow_54b8876c0a1e8c57aef13421643e1d3a @x14 @x3))
      (HasTypeFuel @u0 @x11 (Tm_arrow_eb8d68000fa1e0056852ddf256510a92 @x3 @x2 @x14))
      (HasTypeFuel @u0 @x12 (Tm_arrow_74580e67f2a221c32ffcc01efe687ba2 @x3 @x2 @x14))
      (HasTypeFuel @u0 @x13 (Tm_refine_9b6814fd42e45bedf339f7a6d66952ad @x14 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.BoundedIntegers.Mkbounded_int
        @x1
        @x2
        @x3
        @x4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13)
       (Pulse.Lib.BoundedIntegers.bounded_int @x14)))
    :qid data_elim_Pulse.Lib.BoundedIntegers.Mkbounded_int))
  :named data_elim_Pulse.Lib.BoundedIntegers.Mkbounded_int))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.eqtype)
      (HasTypeFuel @u0 @x2 Tm_arrow_3a9c22ddc54716caa0276c05e792d97e)
      (HasTypeFuel @u0 @x3 (Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b @x1))
      (HasTypeFuel @u0 @x4 (Tm_ghost_arrow_5b3eb9b369fd60dbe26832458f1fbb6d @x2 @x1))
      (HasTypeFuel @u0 @x5 (Tm_arrow_530f1c37a4f2c431d2660f2074118d65 @x2 @x3 @x1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_2005f98983732b42c0f32f1443ef819b @x2 @x3 @x1))
      (HasTypeFuel @u0 @x7 (Tm_arrow_24d0be923ae50efe135f765200d37e4c @x1 @x3))
      (HasTypeFuel @u0 @x8 (Tm_arrow_b4fefcca33ccc8c5d81e439723e070d8 @x1 @x3))
      (HasTypeFuel @u0 @x9 (Tm_arrow_d1aab6c34ff8dc39b5e738c12653f09a @x1 @x3))
      (HasTypeFuel @u0 @x10 (Tm_arrow_54b8876c0a1e8c57aef13421643e1d3a @x1 @x3))
      (HasTypeFuel @u0 @x11 (Tm_arrow_eb8d68000fa1e0056852ddf256510a92 @x3 @x2 @x1))
      (HasTypeFuel @u0 @x12 (Tm_arrow_74580e67f2a221c32ffcc01efe687ba2 @x3 @x2 @x1))
      (HasTypeFuel @u0 @x13 (Tm_refine_9b6814fd42e45bedf339f7a6d66952ad @x1 @x2 @x3)))
     (HasTypeFuel
      @u0
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13)
      (Pulse.Lib.BoundedIntegers.bounded_int @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Lib.BoundedIntegers.Mkbounded_int
        @x1
        @x2
        @x3
        @x4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13)
       (Pulse.Lib.BoundedIntegers.bounded_int @x1)))
    :qid data_typing_intro_Pulse.Lib.BoundedIntegers.Mkbounded_int@tok))
  :named data_typing_intro_Pulse.Lib.BoundedIntegers.Mkbounded_int@tok))
; Equation for FStar.Pervasives.id
;;; Fact-ids: Name FStar.Pervasives.id; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(130,4-130,6); use=FStar.Pervasives.fsti(130,4-130,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.id @u0 @x1 @x2) @x2)
    :pattern ((FStar.Pervasives.id @u0 @x1 @x2))
    :qid equation_FStar.Pervasives.id))
  :named equation_FStar.Pervasives.id))
; Equation for FStar.UInt.fits
;;; Fact-ids: Name FStar.UInt.fits; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(48,4-48,8); use=FStar.UInt.fsti(48,4-48,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt.fits @x0 @x1)
     (Prims.op_AmpAmp
      (Prims.op_LessThanOrEqual (FStar.UInt.min_int @x1) @x0)
      (Prims.op_LessThanOrEqual @x0 (FStar.UInt.max_int @x1))))
    :pattern ((FStar.UInt.fits @x0 @x1))
    :qid equation_FStar.UInt.fits))
  :named equation_FStar.UInt.fits))
; Equation for FStar.UInt.gt
;;; Fact-ids: Name FStar.UInt.gt; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(167,4-167,6); use=FStar.UInt.fsti(167,4-167,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.gt @x0 @x1 @x2) (Prims.op_GreaterThan @x1 @x2))
    :pattern ((FStar.UInt.gt @x0 @x1 @x2))
    :qid equation_FStar.UInt.gt))
  :named equation_FStar.UInt.gt))
; Equation for FStar.UInt.gte
;;; Fact-ids: Name FStar.UInt.gte; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(168,4-168,7); use=FStar.UInt.fsti(168,4-168,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.gte @x0 @x1 @x2) (Prims.op_GreaterThanOrEqual @x1 @x2))
    :pattern ((FStar.UInt.gte @x0 @x1 @x2))
    :qid equation_FStar.UInt.gte))
  :named equation_FStar.UInt.gte))
; Equation for FStar.UInt.lt
;;; Fact-ids: Name FStar.UInt.lt; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(169,4-169,6); use=FStar.UInt.fsti(169,4-169,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.lt @x0 @x1 @x2) (Prims.op_LessThan @x1 @x2))
    :pattern ((FStar.UInt.lt @x0 @x1 @x2))
    :qid equation_FStar.UInt.lt))
  :named equation_FStar.UInt.lt))
; Equation for FStar.UInt.lte
;;; Fact-ids: Name FStar.UInt.lte; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(170,4-170,7); use=FStar.UInt.fsti(170,4-170,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.lte @x0 @x1 @x2) (Prims.op_LessThanOrEqual @x1 @x2))
    :pattern ((FStar.UInt.lte @x0 @x1 @x2))
    :qid equation_FStar.UInt.lte))
  :named equation_FStar.UInt.lte))
; Equation for FStar.UInt.max_int
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,4-45,11); use=FStar.UInt.fsti(45,4-45,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.max_int @x0) (Prims.op_Subtraction (Prims.pow2 @x0) (BoxInt 1)))
    :pattern ((FStar.UInt.max_int @x0))
    :qid equation_FStar.UInt.max_int))
  :named equation_FStar.UInt.max_int))
; Equation for FStar.UInt.min_int
;;; Fact-ids: Name FStar.UInt.min_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(46,4-46,11); use=FStar.UInt.fsti(46,4-46,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.min_int @x0) (BoxInt 0))
    :pattern ((FStar.UInt.min_int @x0))
    :qid equation_FStar.UInt.min_int))
  :named equation_FStar.UInt.min_int))
; Equation for FStar.UInt.mod
;;; Fact-ids: Name FStar.UInt.mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(161,4-161,7); use=FStar.UInt.fsti(161,4-161,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.mod @x0 @x1 @x2)
     (Prims.op_Subtraction @x1 (Prims.op_Star (Prims.op_Division @x1 @x2) @x2)))
    :pattern ((FStar.UInt.mod @x0 @x1 @x2))
    :qid equation_FStar.UInt.mod))
  :named equation_FStar.UInt.mod))
; Equation for FStar.UInt.size
;;; Fact-ids: Name FStar.UInt.size; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(49,4-49,8); use=FStar.UInt.fsti(49,4-49,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.size @x0 @x1) (Prims.b2t (FStar.UInt.fits @x0 @x1)))
    :pattern ((FStar.UInt.size @x0 @x1))
    :qid equation_FStar.UInt.size))
  :named equation_FStar.UInt.size))
; Equation for FStar.UInt.uint_t
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.uint_t @x0) (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid equation_FStar.UInt.uint_t))
  :named equation_FStar.UInt.uint_t))
; Equation for FStar.UInt64.gt
;;; Fact-ids: Name FStar.UInt64.gt; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(240,4-240,6); use=FStar.UInt64.fsti(240,4-240,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt64.gt @x0 @x1)
     (FStar.UInt.gt (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))
    :pattern ((FStar.UInt64.gt @x0 @x1))
    :qid equation_FStar.UInt64.gt))
  :named equation_FStar.UInt64.gt))
; Equation for FStar.UInt64.gte
;;; Fact-ids: Name FStar.UInt64.gte; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(243,4-243,7); use=FStar.UInt64.fsti(243,4-243,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt64.gte @x0 @x1)
     (FStar.UInt.gte (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))
    :pattern ((FStar.UInt64.gte @x0 @x1))
    :qid equation_FStar.UInt64.gte))
  :named equation_FStar.UInt64.gte))
; Equation for FStar.UInt64.lt
;;; Fact-ids: Name FStar.UInt64.lt; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(246,4-246,6); use=FStar.UInt64.fsti(246,4-246,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt64.lt @x0 @x1)
     (FStar.UInt.lt (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))
    :pattern ((FStar.UInt64.lt @x0 @x1))
    :qid equation_FStar.UInt64.lt))
  :named equation_FStar.UInt64.lt))
; Equation for FStar.UInt64.lte
;;; Fact-ids: Name FStar.UInt64.lte; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(249,4-249,7); use=FStar.UInt64.fsti(249,4-249,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt64.lte @x0 @x1)
     (FStar.UInt.lte (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))
    :pattern ((FStar.UInt64.lte @x0 @x1))
    :qid equation_FStar.UInt64.lte))
  :named equation_FStar.UInt64.lte))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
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
; Equation for Pulse.Lib.BoundedIntegers.bounded_int_int
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(46,9-46,24); use=Pulse.Lib.BoundedIntegers.fst(46,9-46,24)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.BoundedIntegers.fst(46,9-46,24); use=Pulse.Lib.BoundedIntegers.fst(46,9-46,24)
     (Pulse.Lib.BoundedIntegers.bounded_int_int @u0)
     (Pulse.Lib.BoundedIntegers.Mkbounded_int
      Prims.int
      Tm_abs_e55f1efb8e787e6fd29c4794771ae0d5
      Tm_abs_f8b7175ad4f28c0bc3c11371abe1d18d
      Tm_abs_f8b7175ad4f28c0bc3c11371abe1d18d
      Tm_abs_d5877b1288b93e8d3523f2652f6bfc84
      Tm_abs_8154ab71284c4a913019d0826babcbe6
      Tm_abs_418a951de73adf75d5647448ca1e33ee
      Tm_abs_6e8f37545bcb7de59c31a09ae7dc7709
      Tm_abs_1c3d850187beb6f47c1eff641b705f9f
      Tm_abs_14d2b0d0c0696de9a0d700b4311e2a43
      Tm_abs_3ac41043f5916fda181399393c3d8ba1
      Tm_abs_cb2beec7a4fef604eeb3399dd7af7404
      Tm_unit))
    :pattern
     (;; def=Pulse.Lib.BoundedIntegers.fst(46,9-46,24); use=Pulse.Lib.BoundedIntegers.fst(46,9-46,24)
      (Pulse.Lib.BoundedIntegers.bounded_int_int @u0))
    :qid equation_Pulse.Lib.BoundedIntegers.bounded_int_int))
  :named equation_Pulse.Lib.BoundedIntegers.bounded_int_int))
; Equation for Pulse.Lib.BoundedIntegers.fits_t
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(22,4-22,10); use=Pulse.Lib.BoundedIntegers.fst(22,4-22,10)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.BoundedIntegers.fits_t @x0) (Tm_refine_2c9509c4fdf356ea8b390762a509ebbb @x0))
    :pattern ((Pulse.Lib.BoundedIntegers.fits_t @x0))
    :qid equation_Pulse.Lib.BoundedIntegers.fits_t))
  :named equation_Pulse.Lib.BoundedIntegers.fits_t))
; Equation for Pulse.Lib.BoundedIntegers.op_Less_Equals
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,6-32,8); use=Pulse.Lib.BoundedIntegers.fst(32,6-32,8)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.op_Less_Equals @x0)
     (Tm_abs_5daa361d85b984667fcfe2934a74c971 @x0))
    :pattern ((Pulse.Lib.BoundedIntegers.op_Less_Equals @x0))
    :qid equation_Pulse.Lib.BoundedIntegers.op_Less_Equals))
  :named equation_Pulse.Lib.BoundedIntegers.op_Less_Equals))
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
; fresh token
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (= 145 (Term_constr_id Pulse.Lib.BoundedIntegers.bounded_int@tok))
  :named fresh_token_Pulse.Lib.BoundedIntegers.bounded_int@tok))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Pulse.Lib.BoundedIntegers.bounded_int @x2))
     (and
      (is-Pulse.Lib.BoundedIntegers.Mkbounded_int @x1)
      (= @x2 (Pulse.Lib.BoundedIntegers.Mkbounded_int_@t @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Pulse.Lib.BoundedIntegers.bounded_int @x2)))
    :qid fuel_guarded_inversion_Pulse.Lib.BoundedIntegers.bounded_int))
  :named fuel_guarded_inversion_Pulse.Lib.BoundedIntegers.bounded_int))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.id; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(130,4-130,6); use=FStar.Pervasives.fsti(130,4-130,6)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Pervasives.id@tok @u0) (Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c @u0))
    :pattern ((FStar.Pervasives.id@tok @u0))
    :qid function_token_typing_FStar.Pervasives.id))
  :named function_token_typing_FStar.Pervasives.id))
; function token typing
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,4-57,13); use=FStar.UInt64.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.UInt64.uint_to_t@tok Tm_arrow_0a7b550d26d1f7783c7c5e1990842388))
     ;; def=FStar.UInt64.fsti(57,4-57,13); use=FStar.UInt64.fsti(57,4-57,13)
     (forall ((@x1 Term))
      (! (= (ApplyTT FStar.UInt64.uint_to_t@tok @x1) (FStar.UInt64.uint_to_t @x1))
       :pattern ((FStar.UInt64.uint_to_t @x1))
       :qid function_token_typing_FStar.UInt64.uint_to_t.1)))
    :pattern ((ApplyTT @x0 FStar.UInt64.uint_to_t@tok))
    :qid function_token_typing_FStar.UInt64.uint_to_t))
  :named function_token_typing_FStar.UInt64.uint_to_t))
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
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named function_token_typing_Prims.nonzero))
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
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(27,4-27,5); use=Pulse.Lib.BoundedIntegers.fst(27,4-27,5)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok
       Tm_arrow_a3365891894ca320d60c158b491d11f2))
     ;; def=Pulse.Lib.BoundedIntegers.fst(27,4-27,5); use=Pulse.Lib.BoundedIntegers.fst(27,4-27,5)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x1) @x2)
        (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v @x1 @x2))
       :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v @x1 @x2))
       :qid function_token_typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok))
    :qid function_token_typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v))
  :named function_token_typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v))
; function token typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,6-32,8); use=Pulse.Lib.BoundedIntegers.fst(32,6-32,8)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       Pulse.Lib.BoundedIntegers.op_Less_Equals@tok
       Tm_arrow_4cc22664b24a0bdea04f18df60ce348c))
     ;; def=Pulse.Lib.BoundedIntegers.fst(32,6-32,8); use=Pulse.Lib.BoundedIntegers.fst(32,6-32,8)
     (forall ((@x1 Term))
      (! (=
        (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok @x1)
        (Pulse.Lib.BoundedIntegers.op_Less_Equals @x1))
       :pattern ((Pulse.Lib.BoundedIntegers.op_Less_Equals @x1))
       :qid function_token_typing_Pulse.Lib.BoundedIntegers.op_Less_Equals.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.BoundedIntegers.op_Less_Equals@tok))
    :qid function_token_typing_Pulse.Lib.BoundedIntegers.op_Less_Equals))
  :named function_token_typing_Pulse.Lib.BoundedIntegers.op_Less_Equals))
; haseq for Tm_refine_06f2bf4950bb76094f7b7f43daea2409
;;; Fact-ids: Name FStar.UInt64.rem; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(176,37-176,38); use=FStar.UInt64.fsti(176,37-176,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_06f2bf4950bb76094f7b7f43daea2409 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_06f2bf4950bb76094f7b7f43daea2409 @x0 @x1))))
    :qid haseqTm_refine_06f2bf4950bb76094f7b7f43daea2409))
  :named haseqTm_refine_06f2bf4950bb76094f7b7f43daea2409))
; haseq for Tm_refine_0722e9115d2a1be8d90527397d01011c
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))))
    :qid haseqTm_refine_0722e9115d2a1be8d90527397d01011c))
  :named haseqTm_refine_0722e9115d2a1be8d90527397d01011c))
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; haseq for Tm_refine_273f2eed36c66721a570d133ceb0e799
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(35,32-35,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_273f2eed36c66721a570d133ceb0e799 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero @x3)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_273f2eed36c66721a570d133ceb0e799 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_273f2eed36c66721a570d133ceb0e799))
  :named haseqTm_refine_273f2eed36c66721a570d133ceb0e799))
; haseq for Tm_refine_2905e4cd1a81244ae97dc5c62563e060
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(167,37-167,38); use=FStar.UInt64.fsti(167,37-167,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2905e4cd1a81244ae97dc5c62563e060 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2905e4cd1a81244ae97dc5c62563e060 @x0 @x1))))
    :qid haseqTm_refine_2905e4cd1a81244ae97dc5c62563e060))
  :named haseqTm_refine_2905e4cd1a81244ae97dc5c62563e060))
; haseq for Tm_refine_2c9509c4fdf356ea8b390762a509ebbb
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(22,32-22,48); use=Pulse.Lib.BoundedIntegers.fst(22,32-22,48)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c9509c4fdf356ea8b390762a509ebbb @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c9509c4fdf356ea8b390762a509ebbb @x0))))
    :qid haseqTm_refine_2c9509c4fdf356ea8b390762a509ebbb))
  :named haseqTm_refine_2c9509c4fdf356ea8b390762a509ebbb))
; haseq for Tm_refine_2cdd0b779b7e65376ec1ec73cce4cdb4
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(31,27-31,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2cdd0b779b7e65376ec1ec73cce4cdb4 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2cdd0b779b7e65376ec1ec73cce4cdb4 @x0 @x1 @x2))))
    :qid haseqTm_refine_2cdd0b779b7e65376ec1ec73cce4cdb4))
  :named haseqTm_refine_2cdd0b779b7e65376ec1ec73cce4cdb4))
; haseq for Tm_refine_32d3ffa59ff922666b66efa200e0f77d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(34,28-34,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_32d3ffa59ff922666b66efa200e0f77d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_32d3ffa59ff922666b66efa200e0f77d @x0 @x1 @x2))))
    :qid haseqTm_refine_32d3ffa59ff922666b66efa200e0f77d))
  :named haseqTm_refine_32d3ffa59ff922666b66efa200e0f77d))
; haseq for Tm_refine_3794f0be703da817a572380f72b813d3
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(36,32-36,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3794f0be703da817a572380f72b813d3 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero @x3)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3794f0be703da817a572380f72b813d3 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3794f0be703da817a572380f72b813d3))
  :named haseqTm_refine_3794f0be703da817a572380f72b813d3))
; haseq for Tm_refine_38ce9442adebae4d75bbe3c281dbb3a6
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(33,27-33,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_38ce9442adebae4d75bbe3c281dbb3a6 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_38ce9442adebae4d75bbe3c281dbb3a6 @x0 @x1 @x2))))
    :qid haseqTm_refine_38ce9442adebae4d75bbe3c281dbb3a6))
  :named haseqTm_refine_38ce9442adebae4d75bbe3c281dbb3a6))
; haseq for Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0))))
    :qid haseqTm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named haseqTm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
; haseq for Tm_refine_4db8ba22c4504a66577a2159dcc603cd
;;; Fact-ids: Name FStar.UInt64.sub; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(115,27-115,28); use=FStar.UInt64.fsti(115,27-115,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4db8ba22c4504a66577a2159dcc603cd @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4db8ba22c4504a66577a2159dcc603cd @x0 @x1))))
    :qid haseqTm_refine_4db8ba22c4504a66577a2159dcc603cd))
  :named haseqTm_refine_4db8ba22c4504a66577a2159dcc603cd))
; haseq for Tm_refine_50c22e3613053f7070cbf8fb7d96f9c3
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_50c22e3613053f7070cbf8fb7d96f9c3 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_50c22e3613053f7070cbf8fb7d96f9c3 @x0 @x1))))
    :qid haseqTm_refine_50c22e3613053f7070cbf8fb7d96f9c3))
  :named haseqTm_refine_50c22e3613053f7070cbf8fb7d96f9c3))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_55034eb0b7285efc4cb3be441d0a887c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(32,28-32,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_55034eb0b7285efc4cb3be441d0a887c @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_55034eb0b7285efc4cb3be441d0a887c @x0 @x1 @x2))))
    :qid haseqTm_refine_55034eb0b7285efc4cb3be441d0a887c))
  :named haseqTm_refine_55034eb0b7285efc4cb3be441d0a887c))
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
; haseq for Tm_refine_92f2f20f00cb8521034edbe18626f521
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_92f2f20f00cb8521034edbe18626f521 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_92f2f20f00cb8521034edbe18626f521 @x0 @x1))))
    :qid haseqTm_refine_92f2f20f00cb8521034edbe18626f521))
  :named haseqTm_refine_92f2f20f00cb8521034edbe18626f521))
; haseq for Tm_refine_94d25b6e0041d543efd58300424ecc37
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_94d25b6e0041d543efd58300424ecc37))
   (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
  :named haseqTm_refine_94d25b6e0041d543efd58300424ecc37))
; haseq for Tm_refine_9b6814fd42e45bedf339f7a6d66952ad
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(38,23-40,5); use=Pulse.Lib.BoundedIntegers.fst(38,23-40,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9b6814fd42e45bedf339f7a6d66952ad @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9b6814fd42e45bedf339f7a6d66952ad @x0 @x1 @x2))))
    :qid haseqTm_refine_9b6814fd42e45bedf339f7a6d66952ad))
  :named haseqTm_refine_9b6814fd42e45bedf339f7a6d66952ad))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_9d7ec74f4769f0fc0a7fcc42f2112ab2
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9d7ec74f4769f0fc0a7fcc42f2112ab2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9d7ec74f4769f0fc0a7fcc42f2112ab2 @x0 @x1))))
    :qid haseqTm_refine_9d7ec74f4769f0fc0a7fcc42f2112ab2))
  :named haseqTm_refine_9d7ec74f4769f0fc0a7fcc42f2112ab2))
; haseq for Tm_refine_af6a22a26901b935247847c8aec50b22
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_af6a22a26901b935247847c8aec50b22 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_af6a22a26901b935247847c8aec50b22 @x0 @x1))))
    :qid haseqTm_refine_af6a22a26901b935247847c8aec50b22))
  :named haseqTm_refine_af6a22a26901b935247847c8aec50b22))
; haseq for Tm_refine_b0da9631d68d0c14bcd2b23c747e4caa
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(30,32-30,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b0da9631d68d0c14bcd2b23c747e4caa @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero @x3)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b0da9631d68d0c14bcd2b23c747e4caa @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b0da9631d68d0c14bcd2b23c747e4caa))
  :named haseqTm_refine_b0da9631d68d0c14bcd2b23c747e4caa))
; haseq for Tm_refine_b307cb6c61c347a04b3f6a6705bcf010
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(32,28-32,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b307cb6c61c347a04b3f6a6705bcf010 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b307cb6c61c347a04b3f6a6705bcf010 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b307cb6c61c347a04b3f6a6705bcf010))
  :named haseqTm_refine_b307cb6c61c347a04b3f6a6705bcf010))
; haseq for Tm_refine_bc552b2c624e2add758b3ac761c0c563
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,27-87,28); use=FStar.UInt64.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1))))
    :qid haseqTm_refine_bc552b2c624e2add758b3ac761c0c563))
  :named haseqTm_refine_bc552b2c624e2add758b3ac761c0c563))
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
; haseq for Tm_refine_f13070840248fced9d9d60d77bdae3ec
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0))))
    :qid haseqTm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named haseqTm_refine_f13070840248fced9d9d60d77bdae3ec))
; haseq for Tm_refine_f8b109cf0bbd087eb4f8cc452f586057
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(29,32-29,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f8b109cf0bbd087eb4f8cc452f586057 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero @x3)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f8b109cf0bbd087eb4f8cc452f586057 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f8b109cf0bbd087eb4f8cc452f586057))
  :named haseqTm_refine_f8b109cf0bbd087eb4f8cc452f586057))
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
; interpretation_Tm_abs_14d2b0d0c0696de9a0d700b4311e2a43
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(55,25-55,56); use=Pulse.Lib.BoundedIntegers.fst(55,25-55,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_14d2b0d0c0696de9a0d700b4311e2a43 @x0) @x1)
     (Prims.op_GreaterThanOrEqual @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_14d2b0d0c0696de9a0d700b4311e2a43 @x0) @x1))
    :qid interpretation_Tm_abs_14d2b0d0c0696de9a0d700b4311e2a43))
  :named interpretation_Tm_abs_14d2b0d0c0696de9a0d700b4311e2a43))
; interpretation_Tm_abs_1c3d850187beb6f47c1eff641b705f9f
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(54,24-54,48); use=Pulse.Lib.BoundedIntegers.fst(54,24-54,48)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_1c3d850187beb6f47c1eff641b705f9f @x0) @x1)
     (Prims.op_GreaterThan @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_1c3d850187beb6f47c1eff641b705f9f @x0) @x1))
    :qid interpretation_Tm_abs_1c3d850187beb6f47c1eff641b705f9f))
  :named interpretation_Tm_abs_1c3d850187beb6f47c1eff641b705f9f))
; interpretation_Tm_abs_3ac41043f5916fda181399393c3d8ba1
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(56,24-56,44); use=Pulse.Lib.BoundedIntegers.fst(56,24-56,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_3ac41043f5916fda181399393c3d8ba1 @x0) @x1)
     (Prims.op_Modulus @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_3ac41043f5916fda181399393c3d8ba1 @x0) @x1))
    :qid interpretation_Tm_abs_3ac41043f5916fda181399393c3d8ba1))
  :named interpretation_Tm_abs_3ac41043f5916fda181399393c3d8ba1))
; interpretation_Tm_abs_418a951de73adf75d5647448ca1e33ee
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(52,24-52,45); use=Pulse.Lib.BoundedIntegers.fst(52,24-52,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_418a951de73adf75d5647448ca1e33ee @x0) @x1)
     (Prims.op_LessThan @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_418a951de73adf75d5647448ca1e33ee @x0) @x1))
    :qid interpretation_Tm_abs_418a951de73adf75d5647448ca1e33ee))
  :named interpretation_Tm_abs_418a951de73adf75d5647448ca1e33ee))
; interpretation_Tm_abs_5daa361d85b984667fcfe2934a74c971
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,0-42,1); use=Pulse.Lib.BoundedIntegers.fst(25,0-42,1)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_5daa361d85b984667fcfe2934a74c971 @x1) @x0)
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals @x1 @x0))
    :pattern ((ApplyTT (Tm_abs_5daa361d85b984667fcfe2934a74c971 @x1) @x0))
    :qid interpretation_Tm_abs_5daa361d85b984667fcfe2934a74c971))
  :named interpretation_Tm_abs_5daa361d85b984667fcfe2934a74c971))
; interpretation_Tm_abs_6e8f37545bcb7de59c31a09ae7dc7709
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(53,25-53,53); use=Pulse.Lib.BoundedIntegers.fst(53,25-53,53)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_6e8f37545bcb7de59c31a09ae7dc7709 @x0) @x1)
     (Prims.op_LessThanOrEqual @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_6e8f37545bcb7de59c31a09ae7dc7709 @x0) @x1))
    :qid interpretation_Tm_abs_6e8f37545bcb7de59c31a09ae7dc7709))
  :named interpretation_Tm_abs_6e8f37545bcb7de59c31a09ae7dc7709))
; interpretation_Tm_abs_8154ab71284c4a913019d0826babcbe6
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(51,24-51,48); use=Pulse.Lib.BoundedIntegers.fst(51,24-51,48)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_8154ab71284c4a913019d0826babcbe6 @x0) @x1)
     (Prims.op_Subtraction @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_8154ab71284c4a913019d0826babcbe6 @x0) @x1))
    :qid interpretation_Tm_abs_8154ab71284c4a913019d0826babcbe6))
  :named interpretation_Tm_abs_8154ab71284c4a913019d0826babcbe6))
; interpretation_Tm_abs_cb2beec7a4fef604eeb3399dd7af7404
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(57,24-57,45); use=Pulse.Lib.BoundedIntegers.fst(57,24-57,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_cb2beec7a4fef604eeb3399dd7af7404 @x0) @x1)
     (Prims.op_Division @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_cb2beec7a4fef604eeb3399dd7af7404 @x0) @x1))
    :qid interpretation_Tm_abs_cb2beec7a4fef604eeb3399dd7af7404))
  :named interpretation_Tm_abs_cb2beec7a4fef604eeb3399dd7af7404))
; interpretation_Tm_abs_d5877b1288b93e8d3523f2652f6bfc84
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(50,24-50,45); use=Pulse.Lib.BoundedIntegers.fst(50,24-50,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_d5877b1288b93e8d3523f2652f6bfc84 @x0) @x1)
     (Prims.op_Addition @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_d5877b1288b93e8d3523f2652f6bfc84 @x0) @x1))
    :qid interpretation_Tm_abs_d5877b1288b93e8d3523f2652f6bfc84))
  :named interpretation_Tm_abs_d5877b1288b93e8d3523f2652f6bfc84))
; interpretation_Tm_abs_e55f1efb8e787e6fd29c4794771ae0d5
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(47,21-47,25); use=Pulse.Lib.BoundedIntegers.fst(47,21-47,25)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_e55f1efb8e787e6fd29c4794771ae0d5 @x0) Prims.l_True)
    :pattern ((ApplyTT Tm_abs_e55f1efb8e787e6fd29c4794771ae0d5 @x0))
    :qid interpretation_Tm_abs_e55f1efb8e787e6fd29c4794771ae0d5))
  :named interpretation_Tm_abs_e55f1efb8e787e6fd29c4794771ae0d5))
; interpretation_Tm_abs_f8b7175ad4f28c0bc3c11371abe1d18d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=FStar.Pervasives.fsti(130,31-130,32); use=Pulse.Lib.BoundedIntegers.fst(48,8-48,10)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_f8b7175ad4f28c0bc3c11371abe1d18d @x0) @x0)
    :pattern ((ApplyTT Tm_abs_f8b7175ad4f28c0bc3c11371abe1d18d @x0))
    :qid interpretation_Tm_abs_f8b7175ad4f28c0bc3c11371abe1d18d))
  :named interpretation_Tm_abs_f8b7175ad4f28c0bc3c11371abe1d18d))
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Pulse.Lib.BoundedIntegers.bounded_int@tok)
   ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.eqtype)
      (HasType (Pulse.Lib.BoundedIntegers.bounded_int @x0) (Tm_type U_zero)))
     :pattern ((Pulse.Lib.BoundedIntegers.bounded_int @x0))
     :qid kinding_Pulse.Lib.BoundedIntegers.bounded_int@tok)))
  :named kinding_Pulse.Lib.BoundedIntegers.bounded_int@tok))
; kinding_Tm_arrow_0a7b550d26d1f7783c7c5e1990842388
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! (HasType Tm_arrow_0a7b550d26d1f7783c7c5e1990842388 (Tm_type U_zero))
  :named kinding_Tm_arrow_0a7b550d26d1f7783c7c5e1990842388))
; kinding_Tm_arrow_2005f98983732b42c0f32f1443ef819b
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(30,15-30,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_2005f98983732b42c0f32f1443ef819b @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_2005f98983732b42c0f32f1443ef819b @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_2005f98983732b42c0f32f1443ef819b))
  :named kinding_Tm_arrow_2005f98983732b42c0f32f1443ef819b))
; kinding_Tm_arrow_24d0be923ae50efe135f765200d37e4c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-31,52); use=Pulse.Lib.BoundedIntegers.fst(31,15-31,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_24d0be923ae50efe135f765200d37e4c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_24d0be923ae50efe135f765200d37e4c @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_24d0be923ae50efe135f765200d37e4c))
  :named kinding_Tm_arrow_24d0be923ae50efe135f765200d37e4c))
; kinding_Tm_arrow_2c388bd9024dc5968f2ac2051d66cbf1
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_2c388bd9024dc5968f2ac2051d66cbf1 (Tm_type U_zero))
  :named kinding_Tm_arrow_2c388bd9024dc5968f2ac2051d66cbf1))
; kinding_Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,8)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb))
  :named kinding_Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb))
; kinding_Tm_arrow_35447810753695c4fe25c93af1251992
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! (HasType Tm_arrow_35447810753695c4fe25c93af1251992 (Tm_type U_zero))
  :named kinding_Tm_arrow_35447810753695c4fe25c93af1251992))
; kinding_Tm_arrow_3a9c22ddc54716caa0276c05e792d97e
;;; Fact-ids: Name FStar.UInt32.fits; Namespace FStar.UInt32
(assert
 (! (HasType Tm_arrow_3a9c22ddc54716caa0276c05e792d97e (Tm_type U_zero))
  :named kinding_Tm_arrow_3a9c22ddc54716caa0276c05e792d97e))
; kinding_Tm_arrow_421ed44d5cef1378ccfe6887cb389f0d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_421ed44d5cef1378ccfe6887cb389f0d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_421ed44d5cef1378ccfe6887cb389f0d @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_421ed44d5cef1378ccfe6887cb389f0d))
  :named kinding_Tm_arrow_421ed44d5cef1378ccfe6887cb389f0d))
; kinding_Tm_arrow_4cc22664b24a0bdea04f18df60ce348c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_4cc22664b24a0bdea04f18df60ce348c (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_4cc22664b24a0bdea04f18df60ce348c))
; kinding_Tm_arrow_530f1c37a4f2c431d2660f2074118d65
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(29,15-29,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_530f1c37a4f2c431d2660f2074118d65 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_530f1c37a4f2c431d2660f2074118d65 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_530f1c37a4f2c431d2660f2074118d65))
  :named kinding_Tm_arrow_530f1c37a4f2c431d2660f2074118d65))
; kinding_Tm_arrow_54b8876c0a1e8c57aef13421643e1d3a
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-34,54); use=Pulse.Lib.BoundedIntegers.fst(34,16-34,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_54b8876c0a1e8c57aef13421643e1d3a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_54b8876c0a1e8c57aef13421643e1d3a @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_54b8876c0a1e8c57aef13421643e1d3a))
  :named kinding_Tm_arrow_54b8876c0a1e8c57aef13421643e1d3a))
; kinding_Tm_arrow_74580e67f2a221c32ffcc01efe687ba2
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(36,15-36,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_74580e67f2a221c32ffcc01efe687ba2 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_74580e67f2a221c32ffcc01efe687ba2 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_74580e67f2a221c32ffcc01efe687ba2))
  :named kinding_Tm_arrow_74580e67f2a221c32ffcc01efe687ba2))
; kinding_Tm_arrow_900bb2b062a91e576fa30134a2272842
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_900bb2b062a91e576fa30134a2272842 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_900bb2b062a91e576fa30134a2272842 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_900bb2b062a91e576fa30134a2272842))
  :named kinding_Tm_arrow_900bb2b062a91e576fa30134a2272842))
; kinding_Tm_arrow_9c7bc8eabfde210a1ed7e3e28b25a4ce
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_9c7bc8eabfde210a1ed7e3e28b25a4ce (Tm_type U_zero))
  :named kinding_Tm_arrow_9c7bc8eabfde210a1ed7e3e28b25a4ce))
; kinding_Tm_arrow_a3365891894ca320d60c158b491d11f2
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_a3365891894ca320d60c158b491d11f2 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_a3365891894ca320d60c158b491d11f2))
; kinding_Tm_arrow_af12f091eaaf81dbb449a28881c2ba47
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_af12f091eaaf81dbb449a28881c2ba47 (Tm_type U_zero))
  :named kinding_Tm_arrow_af12f091eaaf81dbb449a28881c2ba47))
; kinding_Tm_arrow_b4fefcca33ccc8c5d81e439723e070d8
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-32,54); use=Pulse.Lib.BoundedIntegers.fst(32,16-32,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_b4fefcca33ccc8c5d81e439723e070d8 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_b4fefcca33ccc8c5d81e439723e070d8 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_b4fefcca33ccc8c5d81e439723e070d8))
  :named kinding_Tm_arrow_b4fefcca33ccc8c5d81e439723e070d8))
; kinding_Tm_arrow_d1aab6c34ff8dc39b5e738c12653f09a
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-33,52); use=Pulse.Lib.BoundedIntegers.fst(33,15-33,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_d1aab6c34ff8dc39b5e738c12653f09a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_d1aab6c34ff8dc39b5e738c12653f09a @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_d1aab6c34ff8dc39b5e738c12653f09a))
  :named kinding_Tm_arrow_d1aab6c34ff8dc39b5e738c12653f09a))
; kinding_Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c
;;; Fact-ids: Name FStar.Pervasives.id; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(130,9-130,16); use=FStar.Pervasives.fsti(130,12-130,28)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c))
  :named kinding_Tm_arrow_e60895f7617d4c9231e6c1f8a91cd71c))
; kinding_Tm_arrow_eb8d68000fa1e0056852ddf256510a92
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(35,15-35,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eb8d68000fa1e0056852ddf256510a92 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_eb8d68000fa1e0056852ddf256510a92 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_eb8d68000fa1e0056852ddf256510a92))
  :named kinding_Tm_arrow_eb8d68000fa1e0056852ddf256510a92))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; kinding_Tm_arrow_eeff071be6ff47cb4eb178b42d7b6750
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_eeff071be6ff47cb4eb178b42d7b6750 (Tm_type U_zero))
  :named kinding_Tm_arrow_eeff071be6ff47cb4eb178b42d7b6750))
; kinding_Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982))
  :named kinding_Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982))
; kinding_Tm_ghost_arrow_5b3eb9b369fd60dbe26832458f1fbb6d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-28,19); use=Pulse.Lib.BoundedIntegers.fst(28,8-28,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_ghost_arrow_5b3eb9b369fd60dbe26832458f1fbb6d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_5b3eb9b369fd60dbe26832458f1fbb6d @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_5b3eb9b369fd60dbe26832458f1fbb6d))
  :named kinding_Tm_ghost_arrow_5b3eb9b369fd60dbe26832458f1fbb6d))
; kinding_Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-27,21); use=Pulse.Lib.BoundedIntegers.fst(27,8-27,21)
  (forall ((@x0 Term))
   (! (HasType (Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b @x0) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b))
  :named kinding_Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b))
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
; Lemma: FStar.UInt64.uv_inv
;;; Fact-ids: Name FStar.UInt64.uv_inv; Namespace FStar.UInt64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt64.t Dummy_value))
     ;; def=FStar.UInt64.fsti(63,11-63,33); use=FStar.UInt64.fsti(63,11-63,33)
     (= (FStar.UInt64.uint_to_t (FStar.UInt64.v @x0)) @x0))
    :pattern ((FStar.UInt64.v @x0))
    :qid lemma_FStar.UInt64.uv_inv))
  :named lemma_FStar.UInt64.uv_inv))
; Lemma: FStar.UInt64.vu_inv
;;; Fact-ids: Name FStar.UInt64.vu_inv; Namespace FStar.UInt64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
     ;; def=FStar.UInt64.fsti(68,11-68,33); use=FStar.UInt64.fsti(68,11-68,33)
     (= (FStar.UInt64.v (FStar.UInt64.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt64.uint_to_t @x0))
    :qid lemma_FStar.UInt64.vu_inv))
  :named lemma_FStar.UInt64.vu_inv))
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
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_Division; Namespace Prims
(assert
 (! ;; def=Prims.fst(665,4-665,15); use=Prims.fst(665,4-665,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxInt_proj_0 @x1) 0))
     (= (Prims.op_Division @x0 @x1) (BoxInt (div (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))))
    :pattern ((Prims.op_Division @x0 @x1))
    :qid primitive_Prims.op_Division))
  :named primitive_Prims.op_Division))
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
;;; Fact-ids: Name Prims.op_GreaterThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(544,4-544,25); use=Prims.fst(544,4-544,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Prims.op_GreaterThanOrEqual @x0 @x1)
     (BoxBool (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_GreaterThanOrEqual))
  :named primitive_Prims.op_GreaterThanOrEqual))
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
;;; Fact-ids: Name Prims.op_Modulus; Namespace Prims
(assert
 (! ;; def=Prims.fst(659,4-659,14); use=Prims.fst(659,4-659,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxInt_proj_0 @x1) 0))
     (= (Prims.op_Modulus @x0 @x1) (BoxInt (mod (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid primitive_Prims.op_Modulus))
  :named primitive_Prims.op_Modulus))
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
; Projector equation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,6-32,8); use=Pulse.Lib.BoundedIntegers.fst(32,6-32,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals @x0 @x1)
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Less_Equals @x1))
    :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals @x0 @x1))
    :qid proj_equation_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Less_Equals))
  :named proj_equation_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Less_Equals))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(27,4-27,5); use=Pulse.Lib.BoundedIntegers.fst(27,4-27,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v @x0 @x1)
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@v @x1))
    :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v @x0 @x1))
    :qid proj_equation_Pulse.Lib.BoundedIntegers.Mkbounded_int_@v))
  :named proj_equation_Pulse.Lib.BoundedIntegers.Mkbounded_int_@v))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@fits
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
     @x1)
    :pattern
     ((Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@fits))
  :named projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@fits))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Greater
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
     @x8)
    :pattern
     ((Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Greater))
  :named projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Greater))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Greater_Equals
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
     @x9)
    :pattern
     ((Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Greater_Equals))
  :named projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Greater_Equals))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Less
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
     @x6)
    :pattern
     ((Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Less))
  :named projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Less))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Less_Equals
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
     @x7)
    :pattern
     ((Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Less_Equals))
  :named projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Less_Equals))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Percent
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
     @x10)
    :pattern
     ((Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Percent))
  :named projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Percent))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Plus
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
     @x4)
    :pattern
     ((Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Plus))
  :named projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Plus))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Slash
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
     @x11)
    :pattern
     ((Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Slash))
  :named projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Slash))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Subtraction
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
     @x5)
    :pattern
     ((Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Subtraction))
  :named projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Subtraction))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@properties
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
     @x12)
    :pattern
     ((Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@properties))
  :named projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@properties))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@t
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
     @x0)
    :pattern
     ((Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@t))
  :named projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@t))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@u
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
     @x3)
    :pattern
     ((Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@u))
  :named projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@u))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@v
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
     @x2)
    :pattern
     ((Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@v))
  :named projection_inverse_Pulse.Lib.BoundedIntegers.Mkbounded_int_@v))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.rem; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(176,37-176,38); use=FStar.UInt64.fsti(176,37-176,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_06f2bf4950bb76094f7b7f43daea2409 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(178,21-178,53); use=FStar.UInt64.fsti(178,21-178,53)
      (= (FStar.UInt.mod (BoxInt 64) (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)) (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_06f2bf4950bb76094f7b7f43daea2409 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_06f2bf4950bb76094f7b7f43daea2409))
  :named refinement_interpretation_Tm_refine_06f2bf4950bb76094f7b7f43daea2409))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t @x2))
      ;; def=FStar.UInt.fsti(142,42-142,48); use=FStar.UInt.fsti(142,42-142,48)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x2)))
    :qid refinement_interpretation_Tm_refine_0722e9115d2a1be8d90527397d01011c))
  :named refinement_interpretation_Tm_refine_0722e9115d2a1be8d90527397d01011c))
; refinement_interpretation
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! ;; def=Prims.fst(648,15-648,29); use=Prims.fst(648,15-648,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(648,22-648,28); use=Prims.fst(648,22-648,28)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
    :qid refinement_interpretation_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
  :named refinement_interpretation_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(35,32-35,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_273f2eed36c66721a570d133ceb0e799 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=Pulse.Lib.BoundedIntegers.fst(35,114-35,130); use=Pulse.Lib.BoundedIntegers.fst(35,114-35,130)
      (= (ApplyTT @x2 @x1) (Prims.op_Modulus (ApplyTT @x2 @x3) (ApplyTT @x2 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_273f2eed36c66721a570d133ceb0e799 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_273f2eed36c66721a570d133ceb0e799))
  :named refinement_interpretation_Tm_refine_273f2eed36c66721a570d133ceb0e799))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(167,37-167,38); use=FStar.UInt64.fsti(167,37-167,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2905e4cd1a81244ae97dc5c62563e060 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(169,21-169,36); use=FStar.UInt64.fsti(169,21-169,36)
      (= (Prims.op_Division (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)) (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2905e4cd1a81244ae97dc5c62563e060 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2905e4cd1a81244ae97dc5c62563e060))
  :named refinement_interpretation_Tm_refine_2905e4cd1a81244ae97dc5c62563e060))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(22,32-22,48); use=Pulse.Lib.BoundedIntegers.fst(22,32-22,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c9509c4fdf356ea8b390762a509ebbb @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Pulse.Lib.BoundedIntegers.fst(22,40-22,46); use=Pulse.Lib.BoundedIntegers.fst(22,40-22,46)
      (Valid
       ;; def=Pulse.Lib.BoundedIntegers.fst(22,40-22,46); use=Pulse.Lib.BoundedIntegers.fst(22,40-22,46)
       (ApplyTT @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c9509c4fdf356ea8b390762a509ebbb @x2)))
    :qid refinement_interpretation_Tm_refine_2c9509c4fdf356ea8b390762a509ebbb))
  :named refinement_interpretation_Tm_refine_2c9509c4fdf356ea8b390762a509ebbb))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(31,27-31,52)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2cdd0b779b7e65376ec1ec73cce4cdb4 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Pulse.Lib.BoundedIntegers.fst(31,36-31,51)
      (= @x1 (Prims.op_LessThan (ApplyTT @x2 @x3) (ApplyTT @x2 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2cdd0b779b7e65376ec1ec73cce4cdb4 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_2cdd0b779b7e65376ec1ec73cce4cdb4))
  :named refinement_interpretation_Tm_refine_2cdd0b779b7e65376ec1ec73cce4cdb4))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(34,28-34,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_32d3ffa59ff922666b66efa200e0f77d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Pulse.Lib.BoundedIntegers.fst(34,37-34,53)
      (= @x1 (Prims.op_GreaterThanOrEqual (ApplyTT @x2 @x3) (ApplyTT @x2 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_32d3ffa59ff922666b66efa200e0f77d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_32d3ffa59ff922666b66efa200e0f77d))
  :named refinement_interpretation_Tm_refine_32d3ffa59ff922666b66efa200e0f77d))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(36,32-36,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3794f0be703da817a572380f72b813d3 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=Pulse.Lib.BoundedIntegers.fst(36,92-36,108); use=Pulse.Lib.BoundedIntegers.fst(36,92-36,108)
      (= (ApplyTT @x2 @x1) (Prims.op_Division (ApplyTT @x2 @x3) (ApplyTT @x2 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3794f0be703da817a572380f72b813d3 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3794f0be703da817a572380f72b813d3))
  :named refinement_interpretation_Tm_refine_3794f0be703da817a572380f72b813d3))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(33,27-33,52)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_38ce9442adebae4d75bbe3c281dbb3a6 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Pulse.Lib.BoundedIntegers.fst(33,36-33,51)
      (= @x1 (Prims.op_GreaterThan (ApplyTT @x2 @x3) (ApplyTT @x2 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_38ce9442adebae4d75bbe3c281dbb3a6 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_38ce9442adebae4d75bbe3c281dbb3a6))
  :named refinement_interpretation_Tm_refine_38ce9442adebae4d75bbe3c281dbb3a6))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.UInt64.fsti(59,21-59,28)
      (= (FStar.UInt64.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x2)))
    :qid refinement_interpretation_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named refinement_interpretation_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.sub; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(115,27-115,28); use=FStar.UInt64.fsti(115,27-115,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4db8ba22c4504a66577a2159dcc603cd @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(117,21-117,36); use=FStar.UInt64.fsti(117,21-117,36)
      (= (Prims.op_Subtraction (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)) (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4db8ba22c4504a66577a2159dcc603cd @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_4db8ba22c4504a66577a2159dcc603cd))
  :named refinement_interpretation_Tm_refine_4db8ba22c4504a66577a2159dcc603cd))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_50c22e3613053f7070cbf8fb7d96f9c3 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
      (=
       @x1
       (Prims.op_GreaterThanOrEqual
        (ApplyTT (ApplyTT (FStar.Pervasives.id@tok U_zero) Prims.int) @x2)
        (ApplyTT (ApplyTT (FStar.Pervasives.id@tok U_zero) Prims.int) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_50c22e3613053f7070cbf8fb7d96f9c3 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_50c22e3613053f7070cbf8fb7d96f9c3))
  :named refinement_interpretation_Tm_refine_50c22e3613053f7070cbf8fb7d96f9c3))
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
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(32,28-32,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_55034eb0b7285efc4cb3be441d0a887c @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Pulse.Lib.BoundedIntegers.fst(32,37-32,53)
      (= @x1 (Prims.op_LessThanOrEqual (ApplyTT @x2 @x3) (ApplyTT @x2 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_55034eb0b7285efc4cb3be441d0a887c @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_55034eb0b7285efc4cb3be441d0a887c))
  :named refinement_interpretation_Tm_refine_55034eb0b7285efc4cb3be441d0a887c))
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
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_92f2f20f00cb8521034edbe18626f521 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
      (=
       @x1
       (Prims.op_LessThan
        (ApplyTT (ApplyTT (FStar.Pervasives.id@tok U_zero) Prims.int) @x2)
        (ApplyTT (ApplyTT (FStar.Pervasives.id@tok U_zero) Prims.int) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_92f2f20f00cb8521034edbe18626f521 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_92f2f20f00cb8521034edbe18626f521))
  :named refinement_interpretation_Tm_refine_92f2f20f00cb8521034edbe18626f521))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(167,14-167,29); use=FStar.UInt64.fsti(167,14-167,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_94d25b6e0041d543efd58300424ecc37)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(167,19-167,27); use=FStar.UInt64.fsti(167,19-167,27)
      (not (= (FStar.UInt64.v @x1) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_94d25b6e0041d543efd58300424ecc37))
    :qid refinement_interpretation_Tm_refine_94d25b6e0041d543efd58300424ecc37))
  :named refinement_interpretation_Tm_refine_94d25b6e0041d543efd58300424ecc37))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(38,23-40,5); use=Pulse.Lib.BoundedIntegers.fst(38,23-40,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9b6814fd42e45bedf339f7a6d66952ad @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.BoundedIntegers.fst(38,23-40,5); use=Pulse.Lib.BoundedIntegers.fst(38,23-40,5)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x2)
         ;; def=Pulse.Lib.BoundedIntegers.fst(39,36-39,46); use=Pulse.Lib.BoundedIntegers.fst(39,36-39,46)
         (Valid
          ;; def=Pulse.Lib.BoundedIntegers.fst(39,36-39,46); use=Pulse.Lib.BoundedIntegers.fst(39,36-39,46)
          (ApplyTT @x3 (ApplyTT @x4 @x5))))
        :pattern ((ApplyTT @x4 @x5))
        :qid refinement_interpretation_Tm_refine_9b6814fd42e45bedf339f7a6d66952ad.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9b6814fd42e45bedf339f7a6d66952ad @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_9b6814fd42e45bedf339f7a6d66952ad))
  :named refinement_interpretation_Tm_refine_9b6814fd42e45bedf339f7a6d66952ad))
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
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9d7ec74f4769f0fc0a7fcc42f2112ab2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
      (=
       @x1
       (Prims.op_GreaterThan
        (ApplyTT (ApplyTT (FStar.Pervasives.id@tok U_zero) Prims.int) @x2)
        (ApplyTT (ApplyTT (FStar.Pervasives.id@tok U_zero) Prims.int) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9d7ec74f4769f0fc0a7fcc42f2112ab2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_9d7ec74f4769f0fc0a7fcc42f2112ab2))
  :named refinement_interpretation_Tm_refine_9d7ec74f4769f0fc0a7fcc42f2112ab2))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af6a22a26901b935247847c8aec50b22 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
      (=
       @x1
       (Prims.op_LessThanOrEqual
        (ApplyTT (ApplyTT (FStar.Pervasives.id@tok U_zero) Prims.int) @x2)
        (ApplyTT (ApplyTT (FStar.Pervasives.id@tok U_zero) Prims.int) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_af6a22a26901b935247847c8aec50b22 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_af6a22a26901b935247847c8aec50b22))
  :named refinement_interpretation_Tm_refine_af6a22a26901b935247847c8aec50b22))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(30,32-30,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b0da9631d68d0c14bcd2b23c747e4caa @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=Pulse.Lib.BoundedIntegers.fst(30,80-30,96); use=Pulse.Lib.BoundedIntegers.fst(30,80-30,96)
      (= (ApplyTT @x2 @x1) (Prims.op_Subtraction (ApplyTT @x2 @x3) (ApplyTT @x2 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b0da9631d68d0c14bcd2b23c747e4caa @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b0da9631d68d0c14bcd2b23c747e4caa))
  :named refinement_interpretation_Tm_refine_b0da9631d68d0c14bcd2b23c747e4caa))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(32,28-32,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b307cb6c61c347a04b3f6a6705bcf010 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Pulse.Lib.BoundedIntegers.fst(32,37-32,53)
      (=
       @x1
       (Prims.op_LessThanOrEqual
        (ApplyTT
         (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x2) @x3)
         @x4)
        (ApplyTT
         (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x2) @x3)
         @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b307cb6c61c347a04b3f6a6705bcf010 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b307cb6c61c347a04b3f6a6705bcf010))
  :named refinement_interpretation_Tm_refine_b307cb6c61c347a04b3f6a6705bcf010))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,27-87,28); use=FStar.UInt64.fsti(87,27-87,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(89,21-89,36); use=FStar.UInt64.fsti(89,21-89,36)
      (= (Prims.op_Addition (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)) (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
  :named refinement_interpretation_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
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
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (Valid
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (FStar.UInt.size @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x2)))
    :qid refinement_interpretation_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_interpretation_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(29,32-29,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f8b109cf0bbd087eb4f8cc452f586057 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=Pulse.Lib.BoundedIntegers.fst(29,80-29,96); use=Pulse.Lib.BoundedIntegers.fst(29,80-29,96)
      (= (ApplyTT @x2 @x1) (Prims.op_Addition (ApplyTT @x2 @x3) (ApplyTT @x2 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f8b109cf0bbd087eb4f8cc452f586057 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f8b109cf0bbd087eb4f8cc452f586057))
  :named refinement_interpretation_Tm_refine_f8b109cf0bbd087eb4f8cc452f586057))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.rem; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(176,37-176,38); use=FStar.UInt64.fsti(176,37-176,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_06f2bf4950bb76094f7b7f43daea2409 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_06f2bf4950bb76094f7b7f43daea2409 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_06f2bf4950bb76094f7b7f43daea2409))
  :named refinement_kinding_Tm_refine_06f2bf4950bb76094f7b7f43daea2409))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0722e9115d2a1be8d90527397d01011c))
  :named refinement_kinding_Tm_refine_0722e9115d2a1be8d90527397d01011c))
; refinement kinding
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(35,32-35,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_273f2eed36c66721a570d133ceb0e799 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_273f2eed36c66721a570d133ceb0e799 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_273f2eed36c66721a570d133ceb0e799))
  :named refinement_kinding_Tm_refine_273f2eed36c66721a570d133ceb0e799))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(167,37-167,38); use=FStar.UInt64.fsti(167,37-167,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2905e4cd1a81244ae97dc5c62563e060 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2905e4cd1a81244ae97dc5c62563e060 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2905e4cd1a81244ae97dc5c62563e060))
  :named refinement_kinding_Tm_refine_2905e4cd1a81244ae97dc5c62563e060))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(22,32-22,48); use=Pulse.Lib.BoundedIntegers.fst(22,32-22,48)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2c9509c4fdf356ea8b390762a509ebbb @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c9509c4fdf356ea8b390762a509ebbb @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c9509c4fdf356ea8b390762a509ebbb))
  :named refinement_kinding_Tm_refine_2c9509c4fdf356ea8b390762a509ebbb))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(31,27-31,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_2cdd0b779b7e65376ec1ec73cce4cdb4 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2cdd0b779b7e65376ec1ec73cce4cdb4 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2cdd0b779b7e65376ec1ec73cce4cdb4))
  :named refinement_kinding_Tm_refine_2cdd0b779b7e65376ec1ec73cce4cdb4))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(34,28-34,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_32d3ffa59ff922666b66efa200e0f77d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_32d3ffa59ff922666b66efa200e0f77d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_32d3ffa59ff922666b66efa200e0f77d))
  :named refinement_kinding_Tm_refine_32d3ffa59ff922666b66efa200e0f77d))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(36,32-36,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3794f0be703da817a572380f72b813d3 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3794f0be703da817a572380f72b813d3 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3794f0be703da817a572380f72b813d3))
  :named refinement_kinding_Tm_refine_3794f0be703da817a572380f72b813d3))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(33,27-33,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_38ce9442adebae4d75bbe3c281dbb3a6 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_38ce9442adebae4d75bbe3c281dbb3a6 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_38ce9442adebae4d75bbe3c281dbb3a6))
  :named refinement_kinding_Tm_refine_38ce9442adebae4d75bbe3c281dbb3a6))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named refinement_kinding_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.sub; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(115,27-115,28); use=FStar.UInt64.fsti(115,27-115,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_4db8ba22c4504a66577a2159dcc603cd @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4db8ba22c4504a66577a2159dcc603cd @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4db8ba22c4504a66577a2159dcc603cd))
  :named refinement_kinding_Tm_refine_4db8ba22c4504a66577a2159dcc603cd))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_50c22e3613053f7070cbf8fb7d96f9c3 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_50c22e3613053f7070cbf8fb7d96f9c3 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_50c22e3613053f7070cbf8fb7d96f9c3))
  :named refinement_kinding_Tm_refine_50c22e3613053f7070cbf8fb7d96f9c3))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(32,28-32,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_55034eb0b7285efc4cb3be441d0a887c @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_55034eb0b7285efc4cb3be441d0a887c @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_55034eb0b7285efc4cb3be441d0a887c))
  :named refinement_kinding_Tm_refine_55034eb0b7285efc4cb3be441d0a887c))
; refinement kinding
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_92f2f20f00cb8521034edbe18626f521 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_92f2f20f00cb8521034edbe18626f521 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_92f2f20f00cb8521034edbe18626f521))
  :named refinement_kinding_Tm_refine_92f2f20f00cb8521034edbe18626f521))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! (HasType Tm_refine_94d25b6e0041d543efd58300424ecc37 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_94d25b6e0041d543efd58300424ecc37))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(38,23-40,5); use=Pulse.Lib.BoundedIntegers.fst(38,23-40,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_9b6814fd42e45bedf339f7a6d66952ad @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9b6814fd42e45bedf339f7a6d66952ad @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9b6814fd42e45bedf339f7a6d66952ad))
  :named refinement_kinding_Tm_refine_9b6814fd42e45bedf339f7a6d66952ad))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_9d7ec74f4769f0fc0a7fcc42f2112ab2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9d7ec74f4769f0fc0a7fcc42f2112ab2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9d7ec74f4769f0fc0a7fcc42f2112ab2))
  :named refinement_kinding_Tm_refine_9d7ec74f4769f0fc0a7fcc42f2112ab2))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(47,4-58,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_af6a22a26901b935247847c8aec50b22 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_af6a22a26901b935247847c8aec50b22 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_af6a22a26901b935247847c8aec50b22))
  :named refinement_kinding_Tm_refine_af6a22a26901b935247847c8aec50b22))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(30,32-30,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b0da9631d68d0c14bcd2b23c747e4caa @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b0da9631d68d0c14bcd2b23c747e4caa @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b0da9631d68d0c14bcd2b23c747e4caa))
  :named refinement_kinding_Tm_refine_b0da9631d68d0c14bcd2b23c747e4caa))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(32,28-32,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b307cb6c61c347a04b3f6a6705bcf010 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b307cb6c61c347a04b3f6a6705bcf010 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b307cb6c61c347a04b3f6a6705bcf010))
  :named refinement_kinding_Tm_refine_b307cb6c61c347a04b3f6a6705bcf010))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,27-87,28); use=FStar.UInt64.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
  :named refinement_kinding_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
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
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(29,32-29,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f8b109cf0bbd087eb4f8cc452f586057 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f8b109cf0bbd087eb4f8cc452f586057 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f8b109cf0bbd087eb4f8cc452f586057))
  :named refinement_kinding_Tm_refine_f8b109cf0bbd087eb4f8cc452f586057))
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.BoundedIntegers.Mkbounded_int
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13)
      (Pulse.Lib.BoundedIntegers.bounded_int @x14))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Lib.BoundedIntegers.Mkbounded_int
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Lib.BoundedIntegers.Mkbounded_int
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (Pulse.Lib.BoundedIntegers.Mkbounded_int
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (Pulse.Lib.BoundedIntegers.Mkbounded_int
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (Pulse.Lib.BoundedIntegers.Mkbounded_int
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (Pulse.Lib.BoundedIntegers.Mkbounded_int
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (Pulse.Lib.BoundedIntegers.Mkbounded_int
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (Pulse.Lib.BoundedIntegers.Mkbounded_int
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x10
        (Pulse.Lib.BoundedIntegers.Mkbounded_int
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x11
        (Pulse.Lib.BoundedIntegers.Mkbounded_int
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x12
        (Pulse.Lib.BoundedIntegers.Mkbounded_int
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x13
        (Pulse.Lib.BoundedIntegers.Mkbounded_int
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.BoundedIntegers.Mkbounded_int
        @x1
        @x2
        @x3
        @x4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13)
       (Pulse.Lib.BoundedIntegers.bounded_int @x14)))
    :qid subterm_ordering_Pulse.Lib.BoundedIntegers.Mkbounded_int))
  :named subterm_ordering_Pulse.Lib.BoundedIntegers.Mkbounded_int))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.id; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(130,4-130,6); use=FStar.Pervasives.fsti(130,4-130,6)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Pervasives.fsti(130,4-130,6); use=FStar.Pervasives.fsti(130,4-130,6)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Pervasives.id@tok @u0) @x1) @x2)
       (FStar.Pervasives.id @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.id@tok @u0) @x1) @x2))
      :pattern ((FStar.Pervasives.id @u0 @x1 @x2))
      :qid token_correspondence_FStar.Pervasives.id.1))
    :pattern ((FStar.Pervasives.id@tok @u0))
    :qid token_correspondence_FStar.Pervasives.id))
  :named token_correspondence_FStar.Pervasives.id))
; Name-token correspondence
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,4-57,13); use=FStar.UInt64.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (= (ApplyTT FStar.UInt64.uint_to_t@tok @x0) (FStar.UInt64.uint_to_t @x0))
    :pattern ((ApplyTT FStar.UInt64.uint_to_t@tok @x0))
    :qid token_correspondence_FStar.UInt64.uint_to_t))
  :named token_correspondence_FStar.UInt64.uint_to_t))
; Typing correspondence of token to term
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasType @x1 Prims.nat) (HasType (Prims.pow2.fuel_instrumented @u0 @x1) Prims.pos))
    :pattern ((Prims.pow2.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Prims.pow2.fuel_instrumented))
  :named token_correspondence_Prims.pow2.fuel_instrumented))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(27,4-27,5); use=Pulse.Lib.BoundedIntegers.fst(27,4-27,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x0) @x1)
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v @x0 @x1))
    :pattern
     ((ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x0) @x1))
    :qid token_correspondence_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v))
  :named token_correspondence_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v))
; name-token correspondence
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,17); use=Pulse.Lib.BoundedIntegers.fst(25,6-25,17)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Pulse.Lib.BoundedIntegers.bounded_int@tok @x0)
     (Pulse.Lib.BoundedIntegers.bounded_int @x0))
    :pattern ((ApplyTT Pulse.Lib.BoundedIntegers.bounded_int@tok @x0))
    :pattern ((Pulse.Lib.BoundedIntegers.bounded_int @x0))
    :qid token_correspondence_Pulse.Lib.BoundedIntegers.bounded_int@tok))
  :named token_correspondence_Pulse.Lib.BoundedIntegers.bounded_int@tok))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,6-32,8); use=Pulse.Lib.BoundedIntegers.fst(32,6-32,8)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok @x0)
     (Pulse.Lib.BoundedIntegers.op_Less_Equals @x0))
    :pattern ((ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok @x0))
    :qid token_correspondence_Pulse.Lib.BoundedIntegers.op_Less_Equals))
  :named token_correspondence_Pulse.Lib.BoundedIntegers.op_Less_Equals))
; tot_fun_Tm_abs_3ac41043f5916fda181399393c3d8ba1
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_3ac41043f5916fda181399393c3d8ba1)
   ;; def=Pulse.Lib.BoundedIntegers.fst(56,24-56,44); use=Pulse.Lib.BoundedIntegers.fst(56,24-56,44)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_3ac41043f5916fda181399393c3d8ba1 @x0))
     :pattern ((ApplyTT Tm_abs_3ac41043f5916fda181399393c3d8ba1 @x0))
     :qid tot_fun_Tm_abs_3ac41043f5916fda181399393c3d8ba1)))
  :named tot_fun_Tm_abs_3ac41043f5916fda181399393c3d8ba1))
; tot_fun_Tm_abs_8154ab71284c4a913019d0826babcbe6
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_8154ab71284c4a913019d0826babcbe6)
   ;; def=Pulse.Lib.BoundedIntegers.fst(51,24-51,48); use=Pulse.Lib.BoundedIntegers.fst(51,24-51,48)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_8154ab71284c4a913019d0826babcbe6 @x0))
     :pattern ((ApplyTT Tm_abs_8154ab71284c4a913019d0826babcbe6 @x0))
     :qid tot_fun_Tm_abs_8154ab71284c4a913019d0826babcbe6)))
  :named tot_fun_Tm_abs_8154ab71284c4a913019d0826babcbe6))
; tot_fun_Tm_abs_cb2beec7a4fef604eeb3399dd7af7404
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_cb2beec7a4fef604eeb3399dd7af7404)
   ;; def=Pulse.Lib.BoundedIntegers.fst(57,24-57,45); use=Pulse.Lib.BoundedIntegers.fst(57,24-57,45)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_cb2beec7a4fef604eeb3399dd7af7404 @x0))
     :pattern ((ApplyTT Tm_abs_cb2beec7a4fef604eeb3399dd7af7404 @x0))
     :qid tot_fun_Tm_abs_cb2beec7a4fef604eeb3399dd7af7404)))
  :named tot_fun_Tm_abs_cb2beec7a4fef604eeb3399dd7af7404))
; tot_fun_Tm_abs_d5877b1288b93e8d3523f2652f6bfc84
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_d5877b1288b93e8d3523f2652f6bfc84)
   ;; def=Pulse.Lib.BoundedIntegers.fst(50,24-50,45); use=Pulse.Lib.BoundedIntegers.fst(50,24-50,45)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_d5877b1288b93e8d3523f2652f6bfc84 @x0))
     :pattern ((ApplyTT Tm_abs_d5877b1288b93e8d3523f2652f6bfc84 @x0))
     :qid tot_fun_Tm_abs_d5877b1288b93e8d3523f2652f6bfc84)))
  :named tot_fun_Tm_abs_d5877b1288b93e8d3523f2652f6bfc84))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.id; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(130,4-130,6); use=FStar.Pervasives.fsti(130,4-130,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Pervasives.id @u0 @x1 @x2) @x1))
    :pattern ((FStar.Pervasives.id @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.id))
  :named typing_FStar.Pervasives.id))
; free var typing
;;; Fact-ids: Name FStar.UInt.fits; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(48,4-48,8); use=FStar.UInt.fsti(48,4-48,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.UInt.fits @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt.fits @x0 @x1))
    :qid typing_FStar.UInt.fits))
  :named typing_FStar.UInt.fits))
; free var typing
;;; Fact-ids: Name FStar.UInt.gt; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(167,4-167,6); use=FStar.UInt.fsti(167,4-167,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.gt @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.UInt.gt @x0 @x1 @x2))
    :qid typing_FStar.UInt.gt))
  :named typing_FStar.UInt.gt))
; free var typing
;;; Fact-ids: Name FStar.UInt.gte; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(168,4-168,7); use=FStar.UInt.fsti(168,4-168,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.gte @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.UInt.gte @x0 @x1 @x2))
    :qid typing_FStar.UInt.gte))
  :named typing_FStar.UInt.gte))
; free var typing
;;; Fact-ids: Name FStar.UInt.lt; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(169,4-169,6); use=FStar.UInt.fsti(169,4-169,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.lt @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.UInt.lt @x0 @x1 @x2))
    :qid typing_FStar.UInt.lt))
  :named typing_FStar.UInt.lt))
; free var typing
;;; Fact-ids: Name FStar.UInt.lte; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(170,4-170,7); use=FStar.UInt.fsti(170,4-170,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.lte @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.UInt.lte @x0 @x1 @x2))
    :qid typing_FStar.UInt.lte))
  :named typing_FStar.UInt.lte))
; free var typing
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,4-45,11); use=FStar.UInt.fsti(45,4-45,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.max_int @x0) Prims.int))
    :pattern ((FStar.UInt.max_int @x0))
    :qid typing_FStar.UInt.max_int))
  :named typing_FStar.UInt.max_int))
; free var typing
;;; Fact-ids: Name FStar.UInt.min_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(46,4-46,11); use=FStar.UInt.fsti(46,4-46,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.min_int @x0) Prims.int))
    :pattern ((FStar.UInt.min_int @x0))
    :qid typing_FStar.UInt.min_int))
  :named typing_FStar.UInt.min_int))
; free var typing
;;; Fact-ids: Name FStar.UInt.mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(161,4-161,7); use=FStar.UInt.fsti(161,4-161,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (HasType (FStar.UInt.mod @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.mod @x0 @x1 @x2))
    :qid typing_FStar.UInt.mod))
  :named typing_FStar.UInt.mod))
; free var typing
;;; Fact-ids: Name FStar.UInt.size; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(49,4-49,8); use=FStar.UInt.fsti(49,4-49,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.UInt.size @x0 @x1) Prims.prop))
    :pattern ((FStar.UInt.size @x0 @x1))
    :qid typing_FStar.UInt.size))
  :named typing_FStar.UInt.size))
; free var typing
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.uint_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid typing_FStar.UInt.uint_t))
  :named typing_FStar.UInt.uint_t))
; free var typing
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,4-87,7); use=FStar.UInt64.fsti(87,4-87,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt64.fsti(88,12-88,32)
      (Valid
       ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt64.fsti(88,12-88,32)
       (FStar.UInt.size (Prims.op_Addition (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) (BoxInt 64)))
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.add @x0 @x1) (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1)))
    :pattern ((FStar.UInt64.add @x0 @x1))
    :qid typing_FStar.UInt64.add))
  :named typing_FStar.UInt64.add))
; free var typing
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(167,4-167,7); use=FStar.UInt64.fsti(167,4-167,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 Tm_refine_94d25b6e0041d543efd58300424ecc37))
     (HasType (FStar.UInt64.div @x0 @x1) (Tm_refine_2905e4cd1a81244ae97dc5c62563e060 @x0 @x1)))
    :pattern ((FStar.UInt64.div @x0 @x1))
    :qid typing_FStar.UInt64.div))
  :named typing_FStar.UInt64.div))
; free var typing
;;; Fact-ids: Name FStar.UInt64.gt; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(240,4-240,6); use=FStar.UInt64.fsti(240,4-240,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.gt @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt64.gt @x0 @x1))
    :qid typing_FStar.UInt64.gt))
  :named typing_FStar.UInt64.gt))
; free var typing
;;; Fact-ids: Name FStar.UInt64.gte; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(243,4-243,7); use=FStar.UInt64.fsti(243,4-243,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.gte @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt64.gte @x0 @x1))
    :qid typing_FStar.UInt64.gte))
  :named typing_FStar.UInt64.gte))
; free var typing
;;; Fact-ids: Name FStar.UInt64.lt; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(246,4-246,6); use=FStar.UInt64.fsti(246,4-246,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.lt @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt64.lt @x0 @x1))
    :qid typing_FStar.UInt64.lt))
  :named typing_FStar.UInt64.lt))
; free var typing
;;; Fact-ids: Name FStar.UInt64.lte; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(249,4-249,7); use=FStar.UInt64.fsti(249,4-249,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.lte @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt64.lte @x0 @x1))
    :qid typing_FStar.UInt64.lte))
  :named typing_FStar.UInt64.lte))
; free var typing
;;; Fact-ids: Name FStar.UInt64.rem; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(176,4-176,7); use=FStar.UInt64.fsti(176,4-176,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 Tm_refine_94d25b6e0041d543efd58300424ecc37))
     (HasType (FStar.UInt64.rem @x0 @x1) (Tm_refine_06f2bf4950bb76094f7b7f43daea2409 @x0 @x1)))
    :pattern ((FStar.UInt64.rem @x0 @x1))
    :qid typing_FStar.UInt64.rem))
  :named typing_FStar.UInt64.rem))
; free var typing
;;; Fact-ids: Name FStar.UInt64.sub; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(115,4-115,7); use=FStar.UInt64.fsti(115,4-115,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt64.fsti(116,12-116,32); use=FStar.UInt64.fsti(116,12-116,32)
      (Valid
       ;; def=FStar.UInt64.fsti(116,12-116,32); use=FStar.UInt64.fsti(116,12-116,32)
       (FStar.UInt.size (Prims.op_Subtraction (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) (BoxInt 64)))
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.sub @x0 @x1) (Tm_refine_4db8ba22c4504a66577a2159dcc603cd @x0 @x1)))
    :pattern ((FStar.UInt64.sub @x0 @x1))
    :qid typing_FStar.UInt64.sub))
  :named typing_FStar.UInt64.sub))
; free var typing
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(47,8-47,9); use=FStar.UInt64.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt64.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt64.t @u0))
    :qid typing_FStar.UInt64.t))
  :named typing_FStar.UInt64.t))
; free var typing
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,4-57,13); use=FStar.UInt64.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
     (HasType (FStar.UInt64.uint_to_t @x0) (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0)))
    :pattern ((FStar.UInt64.uint_to_t @x0))
    :qid typing_FStar.UInt64.uint_to_t))
  :named typing_FStar.UInt64.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt64.v; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(51,4-51,5); use=FStar.UInt64.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt64.t Dummy_value))
     (HasType (FStar.UInt64.v @x0) (FStar.UInt.uint_t (BoxInt 64))))
    :pattern ((FStar.UInt64.v @x0))
    :qid typing_FStar.UInt64.v))
  :named typing_FStar.UInt64.v))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named typing_Prims.eqtype))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; free var typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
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
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
     (HasType (Prims.op_AmpAmp @x0 @x1) Prims.bool))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid typing_Prims.op_AmpAmp))
  :named typing_Prims.op_AmpAmp))
; free var typing
;;; Fact-ids: Name Prims.op_Division; Namespace Prims
(assert
 (! ;; def=Prims.fst(665,4-665,15); use=Prims.fst(665,4-665,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
     (HasType (Prims.op_Division @x0 @x1) Prims.int))
    :pattern ((Prims.op_Division @x0 @x1))
    :qid typing_Prims.op_Division))
  :named typing_Prims.op_Division))
; free var typing
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_GreaterThan @x0 @x1) Prims.bool))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid typing_Prims.op_GreaterThan))
  :named typing_Prims.op_GreaterThan))
; free var typing
;;; Fact-ids: Name Prims.op_GreaterThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(544,4-544,25); use=Prims.fst(544,4-544,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_GreaterThanOrEqual @x0 @x1) Prims.bool))
    :pattern ((Prims.op_GreaterThanOrEqual @x0 @x1))
    :qid typing_Prims.op_GreaterThanOrEqual))
  :named typing_Prims.op_GreaterThanOrEqual))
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
;;; Fact-ids: Name Prims.op_Modulus; Namespace Prims
(assert
 (! ;; def=Prims.fst(659,4-659,14); use=Prims.fst(659,4-659,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
     (HasType (Prims.op_Modulus @x0 @x1) Prims.int))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid typing_Prims.op_Modulus))
  :named typing_Prims.op_Modulus))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named typing_Prims.pos))
; free var typing
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (Prims.pow2 @x0) Prims.pos))
    :pattern ((Prims.pow2 @x0))
    :qid typing_Prims.pow2))
  :named typing_Prims.pow2))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,6-32,8); use=Pulse.Lib.BoundedIntegers.fst(32,6-32,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Pulse.Lib.BoundedIntegers.bounded_int @x0)))
     (HasType
      (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals @x0 @x1)
      (Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982 @x0 @x1)))
    :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals @x0 @x1))
    :qid typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals))
  :named typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(27,4-27,5); use=Pulse.Lib.BoundedIntegers.fst(27,4-27,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Pulse.Lib.BoundedIntegers.bounded_int @x0)))
     (HasType
      (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v @x0 @x1)
      (Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b @x0)))
    :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v @x0 @x1))
    :qid typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v))
  :named typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(46,9-46,24); use=Pulse.Lib.BoundedIntegers.fst(46,9-46,24)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (Pulse.Lib.BoundedIntegers.bounded_int_int @u0)
     (Pulse.Lib.BoundedIntegers.bounded_int Prims.int))
    :pattern ((Pulse.Lib.BoundedIntegers.bounded_int_int @u0))
    :qid typing_Pulse.Lib.BoundedIntegers.bounded_int_int))
  :named typing_Pulse.Lib.BoundedIntegers.bounded_int_int))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(22,4-22,10); use=Pulse.Lib.BoundedIntegers.fst(22,4-22,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_arrow_3a9c22ddc54716caa0276c05e792d97e)
     (HasType (Pulse.Lib.BoundedIntegers.fits_t @x0) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.BoundedIntegers.fits_t @x0))
    :qid typing_Pulse.Lib.BoundedIntegers.fits_t))
  :named typing_Pulse.Lib.BoundedIntegers.fits_t))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,6-32,8); use=Pulse.Lib.BoundedIntegers.fst(32,6-32,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.eqtype)
     (HasType
      (Pulse.Lib.BoundedIntegers.op_Less_Equals @x0)
      (Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb @x0)))
    :pattern ((Pulse.Lib.BoundedIntegers.op_Less_Equals @x0))
    :qid typing_Pulse.Lib.BoundedIntegers.op_Less_Equals))
  :named typing_Pulse.Lib.BoundedIntegers.op_Less_Equals))
; typing_Tm_abs_14d2b0d0c0696de9a0d700b4311e2a43
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_14d2b0d0c0696de9a0d700b4311e2a43 Tm_arrow_2c388bd9024dc5968f2ac2051d66cbf1)
  :named typing_Tm_abs_14d2b0d0c0696de9a0d700b4311e2a43))
; typing_Tm_abs_1c3d850187beb6f47c1eff641b705f9f
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_1c3d850187beb6f47c1eff641b705f9f Tm_arrow_eeff071be6ff47cb4eb178b42d7b6750)
  :named typing_Tm_abs_1c3d850187beb6f47c1eff641b705f9f))
; typing_Tm_abs_418a951de73adf75d5647448ca1e33ee
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_418a951de73adf75d5647448ca1e33ee Tm_arrow_af12f091eaaf81dbb449a28881c2ba47)
  :named typing_Tm_abs_418a951de73adf75d5647448ca1e33ee))
; typing_Tm_abs_5daa361d85b984667fcfe2934a74c971
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,0-42,1); use=Pulse.Lib.BoundedIntegers.fst(25,0-42,1)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_5daa361d85b984667fcfe2934a74c971 @x0)
     (Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb @x0))
    :pattern ((Tm_abs_5daa361d85b984667fcfe2934a74c971 @x0))
    :qid typing_Tm_abs_5daa361d85b984667fcfe2934a74c971))
  :named typing_Tm_abs_5daa361d85b984667fcfe2934a74c971))
; typing_Tm_abs_6e8f37545bcb7de59c31a09ae7dc7709
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_6e8f37545bcb7de59c31a09ae7dc7709 Tm_arrow_9c7bc8eabfde210a1ed7e3e28b25a4ce)
  :named typing_Tm_abs_6e8f37545bcb7de59c31a09ae7dc7709))
; typing_Tm_abs_e55f1efb8e787e6fd29c4794771ae0d5
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_e55f1efb8e787e6fd29c4794771ae0d5 Tm_arrow_3a9c22ddc54716caa0276c05e792d97e)
  :named typing_Tm_abs_e55f1efb8e787e6fd29c4794771ae0d5))
; typing_Tm_abs_f8b7175ad4f28c0bc3c11371abe1d18d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_f8b7175ad4f28c0bc3c11371abe1d18d Tm_arrow_35447810753695c4fe25c93af1251992)
  :named typing_Tm_abs_f8b7175ad4f28c0bc3c11371abe1d18d))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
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
(declare-fun label_19 () Bool)
(declare-fun label_18 () Bool)
(declare-fun label_17 () Bool)
(declare-fun label_16 () Bool)
(declare-fun label_15 () Bool)
(declare-fun label_14 () Bool)
(declare-fun label_13 () Bool)
(declare-fun label_12 () Bool)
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






(declare-fun Tm_refine_5abcf0dd65a2e9ef20e9f8233c4604ad (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_5abcf0dd65a2e9ef20e9f8233c4604ad @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5abcf0dd65a2e9ef20e9f8233c4604ad @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5abcf0dd65a2e9ef20e9f8233c4604ad))
  :named refinement_kinding_Tm_refine_5abcf0dd65a2e9ef20e9f8233c4604ad))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5abcf0dd65a2e9ef20e9f8233c4604ad @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=Pulse.Lib.BoundedIntegers.fst(29,80-29,96); use=Prims.fst(422,7-422,10)
      (= (FStar.UInt64.v @x1) (Prims.op_Addition (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5abcf0dd65a2e9ef20e9f8233c4604ad @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_5abcf0dd65a2e9ef20e9f8233c4604ad))
  :named refinement_interpretation_Tm_refine_5abcf0dd65a2e9ef20e9f8233c4604ad))
; haseq for Tm_refine_5abcf0dd65a2e9ef20e9f8233c4604ad
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5abcf0dd65a2e9ef20e9f8233c4604ad @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5abcf0dd65a2e9ef20e9f8233c4604ad @x0 @x1))))
    :qid haseqTm_refine_5abcf0dd65a2e9ef20e9f8233c4604ad))
  :named haseqTm_refine_5abcf0dd65a2e9ef20e9f8233c4604ad))


; x: UInt64.t -> y: UInt64.t -> Pure UInt64.t
(declare-fun Tm_arrow_6268b6a3ab5cbc31a0c62e14dac95633 () Term)
; kinding_Tm_arrow_6268b6a3ab5cbc31a0c62e14dac95633
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_6268b6a3ab5cbc31a0c62e14dac95633 (Tm_type U_zero))
  :named kinding_Tm_arrow_6268b6a3ab5cbc31a0c62e14dac95633))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_6268b6a3ab5cbc31a0c62e14dac95633)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_6268b6a3ab5cbc31a0c62e14dac95633))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_6268b6a3ab5cbc31a0c62e14dac95633))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_6268b6a3ab5cbc31a0c62e14dac95633))
; interpretation_Tm_arrow_6268b6a3ab5cbc31a0c62e14dac95633
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_6268b6a3ab5cbc31a0c62e14dac95633)
     (and
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(155,21-155,27); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (BoxInt 0))
            (Prims.op_Addition (FStar.UInt64.v @x1) (FStar.UInt64.v @x2))))
          ;; def=Pulse.Lib.BoundedIntegers.fst(155,31-155,54); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (Prims.op_Addition (FStar.UInt64.v @x1) (FStar.UInt64.v @x2)))
            (BoxInt 18446744073709551615)))
          (HasType @x1 (FStar.UInt64.t Dummy_value))
          (HasType @x2 (FStar.UInt64.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_5abcf0dd65a2e9ef20e9f8233c4604ad @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_6268b6a3ab5cbc31a0c62e14dac95633.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.UInt64.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_6268b6a3ab5cbc31a0c62e14dac95633.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_6268b6a3ab5cbc31a0c62e14dac95633))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_6268b6a3ab5cbc31a0c62e14dac95633))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_6268b6a3ab5cbc31a0c62e14dac95633))


(declare-fun Tm_refine_494c197445fc14ba90593aba9ee41695 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_494c197445fc14ba90593aba9ee41695 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_494c197445fc14ba90593aba9ee41695 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_494c197445fc14ba90593aba9ee41695))
  :named refinement_kinding_Tm_refine_494c197445fc14ba90593aba9ee41695))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_494c197445fc14ba90593aba9ee41695 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=Pulse.Lib.BoundedIntegers.fst(30,80-30,96); use=Prims.fst(422,7-422,10)
      (= (FStar.UInt64.v @x1) (Prims.op_Subtraction (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_494c197445fc14ba90593aba9ee41695 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_494c197445fc14ba90593aba9ee41695))
  :named refinement_interpretation_Tm_refine_494c197445fc14ba90593aba9ee41695))
; haseq for Tm_refine_494c197445fc14ba90593aba9ee41695
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_494c197445fc14ba90593aba9ee41695 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_494c197445fc14ba90593aba9ee41695 @x0 @x1))))
    :qid haseqTm_refine_494c197445fc14ba90593aba9ee41695))
  :named haseqTm_refine_494c197445fc14ba90593aba9ee41695))


; x: UInt64.t -> y: UInt64.t -> Pure UInt64.t
(declare-fun Tm_arrow_ed109a27a26827299536ab627a58c01a () Term)
; kinding_Tm_arrow_ed109a27a26827299536ab627a58c01a
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_ed109a27a26827299536ab627a58c01a (Tm_type U_zero))
  :named kinding_Tm_arrow_ed109a27a26827299536ab627a58c01a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_ed109a27a26827299536ab627a58c01a)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_ed109a27a26827299536ab627a58c01a))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_ed109a27a26827299536ab627a58c01a))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_ed109a27a26827299536ab627a58c01a))
; interpretation_Tm_arrow_ed109a27a26827299536ab627a58c01a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_ed109a27a26827299536ab627a58c01a)
     (and
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(155,21-155,27); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (BoxInt 0))
            (Prims.op_Subtraction (FStar.UInt64.v @x1) (FStar.UInt64.v @x2))))
          ;; def=Pulse.Lib.BoundedIntegers.fst(155,31-155,54); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (Prims.op_Subtraction (FStar.UInt64.v @x1) (FStar.UInt64.v @x2)))
            (BoxInt 18446744073709551615)))
          (HasType @x1 (FStar.UInt64.t Dummy_value))
          (HasType @x2 (FStar.UInt64.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_494c197445fc14ba90593aba9ee41695 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_ed109a27a26827299536ab627a58c01a.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.UInt64.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_ed109a27a26827299536ab627a58c01a.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_ed109a27a26827299536ab627a58c01a))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_ed109a27a26827299536ab627a58c01a))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_ed109a27a26827299536ab627a58c01a))
(declare-fun Tm_refine_0d44f95597fc6ce8f03594c4f76be322 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0d44f95597fc6ce8f03594c4f76be322 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0d44f95597fc6ce8f03594c4f76be322 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0d44f95597fc6ce8f03594c4f76be322))
  :named refinement_kinding_Tm_refine_0d44f95597fc6ce8f03594c4f76be322))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0d44f95597fc6ce8f03594c4f76be322 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Prims.fst(422,7-422,10)
      (= @x1 (Prims.op_LessThan (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0d44f95597fc6ce8f03594c4f76be322 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0d44f95597fc6ce8f03594c4f76be322))
  :named refinement_interpretation_Tm_refine_0d44f95597fc6ce8f03594c4f76be322))
; haseq for Tm_refine_0d44f95597fc6ce8f03594c4f76be322
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0d44f95597fc6ce8f03594c4f76be322 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0d44f95597fc6ce8f03594c4f76be322 @x0 @x1))))
    :qid haseqTm_refine_0d44f95597fc6ce8f03594c4f76be322))
  :named haseqTm_refine_0d44f95597fc6ce8f03594c4f76be322))
; x: UInt64.t -> y: UInt64.t -> b: bool{b = (UInt64.v x < UInt64.v y)}
(declare-fun Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3 () Term)
; kinding_Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3 (Tm_type U_zero))
  :named kinding_Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3))
; interpretation_Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3)
     (and
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (FStar.UInt64.t Dummy_value)) (HasType @x2 (FStar.UInt64.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_0d44f95597fc6ce8f03594c4f76be322 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.UInt64.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3))
(declare-fun Tm_refine_23b0da4834db6574add6ff4060a1c2ef (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_23b0da4834db6574add6ff4060a1c2ef @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_23b0da4834db6574add6ff4060a1c2ef @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_23b0da4834db6574add6ff4060a1c2ef))
  :named refinement_kinding_Tm_refine_23b0da4834db6574add6ff4060a1c2ef))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_23b0da4834db6574add6ff4060a1c2ef @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Prims.fst(422,7-422,10)
      (= @x1 (Prims.op_LessThanOrEqual (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_23b0da4834db6574add6ff4060a1c2ef @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_23b0da4834db6574add6ff4060a1c2ef))
  :named refinement_interpretation_Tm_refine_23b0da4834db6574add6ff4060a1c2ef))
; haseq for Tm_refine_23b0da4834db6574add6ff4060a1c2ef
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_23b0da4834db6574add6ff4060a1c2ef @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_23b0da4834db6574add6ff4060a1c2ef @x0 @x1))))
    :qid haseqTm_refine_23b0da4834db6574add6ff4060a1c2ef))
  :named haseqTm_refine_23b0da4834db6574add6ff4060a1c2ef))
; x: UInt64.t -> y: UInt64.t -> b: bool{b = (UInt64.v x <= UInt64.v y)}
(declare-fun Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5 () Term)
; kinding_Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5 (Tm_type U_zero))
  :named kinding_Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5))
; interpretation_Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5)
     (and
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (FStar.UInt64.t Dummy_value)) (HasType @x2 (FStar.UInt64.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_23b0da4834db6574add6ff4060a1c2ef @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.UInt64.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5))
(declare-fun Tm_refine_363f2e4014d255825f0fd4c0992e46ce (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_363f2e4014d255825f0fd4c0992e46ce @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_363f2e4014d255825f0fd4c0992e46ce @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_363f2e4014d255825f0fd4c0992e46ce))
  :named refinement_kinding_Tm_refine_363f2e4014d255825f0fd4c0992e46ce))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_363f2e4014d255825f0fd4c0992e46ce @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Prims.fst(422,7-422,10)
      (= @x1 (Prims.op_GreaterThan (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_363f2e4014d255825f0fd4c0992e46ce @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_363f2e4014d255825f0fd4c0992e46ce))
  :named refinement_interpretation_Tm_refine_363f2e4014d255825f0fd4c0992e46ce))
; haseq for Tm_refine_363f2e4014d255825f0fd4c0992e46ce
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_363f2e4014d255825f0fd4c0992e46ce @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_363f2e4014d255825f0fd4c0992e46ce @x0 @x1))))
    :qid haseqTm_refine_363f2e4014d255825f0fd4c0992e46ce))
  :named haseqTm_refine_363f2e4014d255825f0fd4c0992e46ce))
; x: UInt64.t -> y: UInt64.t -> b: bool{b = (UInt64.v x > UInt64.v y)}
(declare-fun Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc () Term)
; kinding_Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc (Tm_type U_zero))
  :named kinding_Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc))
; interpretation_Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc)
     (and
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (FStar.UInt64.t Dummy_value)) (HasType @x2 (FStar.UInt64.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_363f2e4014d255825f0fd4c0992e46ce @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.UInt64.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc))
(declare-fun Tm_refine_40a356aab87d824102f05d04ac80bff2 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_40a356aab87d824102f05d04ac80bff2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_40a356aab87d824102f05d04ac80bff2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_40a356aab87d824102f05d04ac80bff2))
  :named refinement_kinding_Tm_refine_40a356aab87d824102f05d04ac80bff2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_40a356aab87d824102f05d04ac80bff2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Prims.fst(422,7-422,10)
      (= @x1 (Prims.op_GreaterThanOrEqual (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_40a356aab87d824102f05d04ac80bff2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_40a356aab87d824102f05d04ac80bff2))
  :named refinement_interpretation_Tm_refine_40a356aab87d824102f05d04ac80bff2))
; haseq for Tm_refine_40a356aab87d824102f05d04ac80bff2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_40a356aab87d824102f05d04ac80bff2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_40a356aab87d824102f05d04ac80bff2 @x0 @x1))))
    :qid haseqTm_refine_40a356aab87d824102f05d04ac80bff2))
  :named haseqTm_refine_40a356aab87d824102f05d04ac80bff2))
; x: UInt64.t -> y: UInt64.t -> b: bool{b = (UInt64.v x >= UInt64.v y)}
(declare-fun Tm_arrow_fa9ed240ab55f00ef735039549e1fe84 () Term)
; kinding_Tm_arrow_fa9ed240ab55f00ef735039549e1fe84
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_fa9ed240ab55f00ef735039549e1fe84 (Tm_type U_zero))
  :named kinding_Tm_arrow_fa9ed240ab55f00ef735039549e1fe84))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_fa9ed240ab55f00ef735039549e1fe84)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_fa9ed240ab55f00ef735039549e1fe84))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_fa9ed240ab55f00ef735039549e1fe84))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_fa9ed240ab55f00ef735039549e1fe84))
; interpretation_Tm_arrow_fa9ed240ab55f00ef735039549e1fe84
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_fa9ed240ab55f00ef735039549e1fe84)
     (and
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (FStar.UInt64.t Dummy_value)) (HasType @x2 (FStar.UInt64.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_40a356aab87d824102f05d04ac80bff2 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_fa9ed240ab55f00ef735039549e1fe84.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.UInt64.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_fa9ed240ab55f00ef735039549e1fe84.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_fa9ed240ab55f00ef735039549e1fe84))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_fa9ed240ab55f00ef735039549e1fe84))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_fa9ed240ab55f00ef735039549e1fe84))


(declare-fun Tm_refine_23ab3cff6c04bd2aba62a95555c2e667 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_23ab3cff6c04bd2aba62a95555c2e667 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_23ab3cff6c04bd2aba62a95555c2e667 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_23ab3cff6c04bd2aba62a95555c2e667))
  :named refinement_kinding_Tm_refine_23ab3cff6c04bd2aba62a95555c2e667))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_23ab3cff6c04bd2aba62a95555c2e667 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=Pulse.Lib.BoundedIntegers.fst(35,114-35,130); use=Prims.fst(422,7-422,10)
      (= (FStar.UInt64.v @x1) (Prims.op_Modulus (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_23ab3cff6c04bd2aba62a95555c2e667 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_23ab3cff6c04bd2aba62a95555c2e667))
  :named refinement_interpretation_Tm_refine_23ab3cff6c04bd2aba62a95555c2e667))
; haseq for Tm_refine_23ab3cff6c04bd2aba62a95555c2e667
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_23ab3cff6c04bd2aba62a95555c2e667 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_23ab3cff6c04bd2aba62a95555c2e667 @x0 @x1))))
    :qid haseqTm_refine_23ab3cff6c04bd2aba62a95555c2e667))
  :named haseqTm_refine_23ab3cff6c04bd2aba62a95555c2e667))


; x: UInt64.t -> y: UInt64.t -> Pure UInt64.t
(declare-fun Tm_arrow_b31bd8c55ee03a464aa71bbe52a690e0 () Term)
; kinding_Tm_arrow_b31bd8c55ee03a464aa71bbe52a690e0
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_b31bd8c55ee03a464aa71bbe52a690e0 (Tm_type U_zero))
  :named kinding_Tm_arrow_b31bd8c55ee03a464aa71bbe52a690e0))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_b31bd8c55ee03a464aa71bbe52a690e0)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_b31bd8c55ee03a464aa71bbe52a690e0))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_b31bd8c55ee03a464aa71bbe52a690e0))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_b31bd8c55ee03a464aa71bbe52a690e0))
; interpretation_Tm_arrow_b31bd8c55ee03a464aa71bbe52a690e0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_b31bd8c55ee03a464aa71bbe52a690e0)
     (and
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(35,44-35,74); use=Prims.fst(422,7-422,10)
          (> (BoxInt_proj_0 (FStar.UInt64.v @x2)) (BoxInt_proj_0 (BoxInt 0)))
          ;; def=Pulse.Lib.BoundedIntegers.fst(155,21-155,27); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (BoxInt 0))
            (Prims.op_Modulus (FStar.UInt64.v @x1) (FStar.UInt64.v @x2))))
          ;; def=Pulse.Lib.BoundedIntegers.fst(155,31-155,54); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (Prims.op_Modulus (FStar.UInt64.v @x1) (FStar.UInt64.v @x2)))
            (BoxInt 18446744073709551615)))
          (HasType @x1 (FStar.UInt64.t Dummy_value))
          (HasType @x2 (FStar.UInt64.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_23ab3cff6c04bd2aba62a95555c2e667 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b31bd8c55ee03a464aa71bbe52a690e0.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.UInt64.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b31bd8c55ee03a464aa71bbe52a690e0.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_b31bd8c55ee03a464aa71bbe52a690e0))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b31bd8c55ee03a464aa71bbe52a690e0))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b31bd8c55ee03a464aa71bbe52a690e0))


(declare-fun Tm_refine_3229874be3acbffd4f216460cdfdc3e3 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_3229874be3acbffd4f216460cdfdc3e3 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3229874be3acbffd4f216460cdfdc3e3 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3229874be3acbffd4f216460cdfdc3e3))
  :named refinement_kinding_Tm_refine_3229874be3acbffd4f216460cdfdc3e3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3229874be3acbffd4f216460cdfdc3e3 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=Pulse.Lib.BoundedIntegers.fst(36,92-36,108); use=Prims.fst(422,7-422,10)
      (= (FStar.UInt64.v @x1) (Prims.op_Division (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3229874be3acbffd4f216460cdfdc3e3 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_3229874be3acbffd4f216460cdfdc3e3))
  :named refinement_interpretation_Tm_refine_3229874be3acbffd4f216460cdfdc3e3))
; haseq for Tm_refine_3229874be3acbffd4f216460cdfdc3e3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3229874be3acbffd4f216460cdfdc3e3 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3229874be3acbffd4f216460cdfdc3e3 @x0 @x1))))
    :qid haseqTm_refine_3229874be3acbffd4f216460cdfdc3e3))
  :named haseqTm_refine_3229874be3acbffd4f216460cdfdc3e3))


; x: UInt64.t -> y: UInt64.t -> Pure UInt64.t
(declare-fun Tm_arrow_b950854d2093c0254cc80c091f866c8a () Term)
; kinding_Tm_arrow_b950854d2093c0254cc80c091f866c8a
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_b950854d2093c0254cc80c091f866c8a (Tm_type U_zero))
  :named kinding_Tm_arrow_b950854d2093c0254cc80c091f866c8a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_b950854d2093c0254cc80c091f866c8a)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_b950854d2093c0254cc80c091f866c8a))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_b950854d2093c0254cc80c091f866c8a))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_b950854d2093c0254cc80c091f866c8a))
; interpretation_Tm_arrow_b950854d2093c0254cc80c091f866c8a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_b950854d2093c0254cc80c091f866c8a)
     (and
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(36,44-36,52); use=Prims.fst(422,7-422,10)
          (not (= (FStar.UInt64.v @x2) (BoxInt 0)))
          ;; def=Pulse.Lib.BoundedIntegers.fst(155,21-155,27); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (BoxInt 0))
            (Prims.op_Division (FStar.UInt64.v @x1) (FStar.UInt64.v @x2))))
          ;; def=Pulse.Lib.BoundedIntegers.fst(155,31-155,54); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (Prims.op_Division (FStar.UInt64.v @x1) (FStar.UInt64.v @x2)))
            (BoxInt 18446744073709551615)))
          (HasType @x1 (FStar.UInt64.t Dummy_value))
          (HasType @x2 (FStar.UInt64.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_3229874be3acbffd4f216460cdfdc3e3 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b950854d2093c0254cc80c091f866c8a.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.UInt64.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b950854d2093c0254cc80c091f866c8a.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_b950854d2093c0254cc80c091f866c8a))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b950854d2093c0254cc80c091f866c8a))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b950854d2093c0254cc80c091f866c8a))


(declare-fun Tm_abs_cb7e8ac0aa64eba4d98894817d0df921 () Term)
; tot_fun_Tm_abs_cb7e8ac0aa64eba4d98894817d0df921
;;; Fact-ids: 
(assert
 (! (and
   (IsTotFun Tm_abs_cb7e8ac0aa64eba4d98894817d0df921)
   ;; def=Pulse.Lib.BoundedIntegers.fst(165,37-165,46); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_cb7e8ac0aa64eba4d98894817d0df921 @x0))
     :pattern ((ApplyTT Tm_abs_cb7e8ac0aa64eba4d98894817d0df921 @x0))
     :qid tot_fun_Tm_abs_cb7e8ac0aa64eba4d98894817d0df921)))
  :named tot_fun_Tm_abs_cb7e8ac0aa64eba4d98894817d0df921))
; interpretation_Tm_abs_cb7e8ac0aa64eba4d98894817d0df921
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(165,37-165,46); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_cb7e8ac0aa64eba4d98894817d0df921 @x0) @x1)
     (FStar.UInt64.div @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_cb7e8ac0aa64eba4d98894817d0df921 @x0) @x1))
    :qid interpretation_Tm_abs_cb7e8ac0aa64eba4d98894817d0df921))
  :named interpretation_Tm_abs_cb7e8ac0aa64eba4d98894817d0df921))
(declare-fun Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c () Term)
; tot_fun_Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c
;;; Fact-ids: 
(assert
 (! (and
   (IsTotFun Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c)
   ;; def=Pulse.Lib.BoundedIntegers.fst(164,37-164,43); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c @x0))
     :pattern ((ApplyTT Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c @x0))
     :qid tot_fun_Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c)))
  :named tot_fun_Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c))
; interpretation_Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(164,37-164,43); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c @x0) @x1)
     (FStar.UInt64.rem @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c @x0) @x1))
    :qid interpretation_Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c))
  :named interpretation_Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c))


(declare-fun Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf () Term)
; typing_Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf Tm_arrow_fa9ed240ab55f00ef735039549e1fe84)
  :named typing_Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf))
; interpretation_Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(163,38-163,45); use=Pulse.Lib.BoundedIntegers.fst(163,38-163,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf @x0) @x1)
     (FStar.UInt64.gte @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf @x0) @x1))
    :qid interpretation_Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf))
  :named interpretation_Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf))


(declare-fun Tm_abs_4aa91020ce72bd570acb31346313c6c0 () Term)
; typing_Tm_abs_4aa91020ce72bd570acb31346313c6c0
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_4aa91020ce72bd570acb31346313c6c0 Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc)
  :named typing_Tm_abs_4aa91020ce72bd570acb31346313c6c0))
; interpretation_Tm_abs_4aa91020ce72bd570acb31346313c6c0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(162,37-162,43); use=Pulse.Lib.BoundedIntegers.fst(162,37-162,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_4aa91020ce72bd570acb31346313c6c0 @x0) @x1)
     (FStar.UInt64.gt @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_4aa91020ce72bd570acb31346313c6c0 @x0) @x1))
    :qid interpretation_Tm_abs_4aa91020ce72bd570acb31346313c6c0))
  :named interpretation_Tm_abs_4aa91020ce72bd570acb31346313c6c0))


(declare-fun Tm_abs_44b16d4735e6200d1cf27b608e00997a () Term)
; typing_Tm_abs_44b16d4735e6200d1cf27b608e00997a
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_44b16d4735e6200d1cf27b608e00997a Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5)
  :named typing_Tm_abs_44b16d4735e6200d1cf27b608e00997a))
; interpretation_Tm_abs_44b16d4735e6200d1cf27b608e00997a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(161,38-161,45); use=Pulse.Lib.BoundedIntegers.fst(161,38-161,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_44b16d4735e6200d1cf27b608e00997a @x0) @x1)
     (FStar.UInt64.lte @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_44b16d4735e6200d1cf27b608e00997a @x0) @x1))
    :qid interpretation_Tm_abs_44b16d4735e6200d1cf27b608e00997a))
  :named interpretation_Tm_abs_44b16d4735e6200d1cf27b608e00997a))


(declare-fun Tm_abs_843839a7d86259598a366244963893fe () Term)
; typing_Tm_abs_843839a7d86259598a366244963893fe
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_843839a7d86259598a366244963893fe Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3)
  :named typing_Tm_abs_843839a7d86259598a366244963893fe))
; interpretation_Tm_abs_843839a7d86259598a366244963893fe
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(160,37-160,43); use=Pulse.Lib.BoundedIntegers.fst(160,37-160,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_843839a7d86259598a366244963893fe @x0) @x1)
     (FStar.UInt64.lt @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_843839a7d86259598a366244963893fe @x0) @x1))
    :qid interpretation_Tm_abs_843839a7d86259598a366244963893fe))
  :named interpretation_Tm_abs_843839a7d86259598a366244963893fe))
(declare-fun Tm_abs_255c03b7587cb24df910ae5057ac3633 () Term)
; tot_fun_Tm_abs_255c03b7587cb24df910ae5057ac3633
;;; Fact-ids: 
(assert
 (! (and
   (IsTotFun Tm_abs_255c03b7587cb24df910ae5057ac3633)
   ;; def=Pulse.Lib.BoundedIntegers.fst(159,24-159,44); use=Pulse.Lib.BoundedIntegers.fst(159,24-159,44)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_255c03b7587cb24df910ae5057ac3633 @x0))
     :pattern ((ApplyTT Tm_abs_255c03b7587cb24df910ae5057ac3633 @x0))
     :qid tot_fun_Tm_abs_255c03b7587cb24df910ae5057ac3633)))
  :named tot_fun_Tm_abs_255c03b7587cb24df910ae5057ac3633))
; interpretation_Tm_abs_255c03b7587cb24df910ae5057ac3633
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(159,24-159,44); use=Pulse.Lib.BoundedIntegers.fst(159,24-159,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_255c03b7587cb24df910ae5057ac3633 @x0) @x1)
     (FStar.UInt64.sub @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_255c03b7587cb24df910ae5057ac3633 @x0) @x1))
    :qid interpretation_Tm_abs_255c03b7587cb24df910ae5057ac3633))
  :named interpretation_Tm_abs_255c03b7587cb24df910ae5057ac3633))
(declare-fun Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6 () Term)
; tot_fun_Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6
;;; Fact-ids: 
(assert
 (! (and
   (IsTotFun Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6)
   ;; def=Pulse.Lib.BoundedIntegers.fst(158,24-158,44); use=Pulse.Lib.BoundedIntegers.fst(158,24-158,44)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6 @x0))
     :pattern ((ApplyTT Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6 @x0))
     :qid tot_fun_Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6)))
  :named tot_fun_Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6))
; interpretation_Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(158,24-158,44); use=Pulse.Lib.BoundedIntegers.fst(158,24-158,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6 @x0) @x1)
     (FStar.UInt64.add @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6 @x0) @x1))
    :qid interpretation_Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6))
  :named interpretation_Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.UInt64.uint_to_t@tok))
  :named @kick_partial_app_8487c70b0f994b3dc05119e1f546aef6))
; Encoding query formula : (forall (x: Prims.int). 0 <= x /\ x <= 0xffffffffffffffff ==> FStar.UInt.size x 64) /\
; (forall (any_result: (x: FStar.UInt.uint_t 64 -> Prims.Pure FStar.UInt64.t)).
;     FStar.UInt64.uint_to_t == any_result ==>
;     (forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;         (* - Could not prove post-condition *)
;         forall (p: Prims.pure_post FStar.UInt64.t).
;           0 <= FStar.UInt64.v x + FStar.UInt64.v y /\
;           FStar.UInt64.v x + FStar.UInt64.v y <= 0xffffffffffffffff /\
;           (forall (pure_result: FStar.UInt64.t).
;               FStar.UInt64.v pure_result == FStar.UInt64.v x + FStar.UInt64.v y ==> p pure_result) ==>
;           FStar.UInt.size (FStar.UInt64.v x + FStar.UInt64.v y) 64 /\
;           (forall (pure_result: FStar.UInt64.t).
;               FStar.UInt64.v x + FStar.UInt64.v y = FStar.UInt64.v pure_result ==>
;               pure_result == FStar.UInt64.add x y ==>
;               (forall (return_val: FStar.UInt64.t). return_val == pure_result ==> p return_val))) /\
;     (forall (any_result: (x: FStar.UInt64.t -> y: FStar.UInt64.t -> Prims.Pure FStar.UInt64.t)).
;         (fun x y -> FStar.UInt64.add x y) == any_result ==>
;         (forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;             (* - Could not prove post-condition *)
;             forall (p: Prims.pure_post FStar.UInt64.t).
;               0 <= FStar.UInt64.v x - FStar.UInt64.v y /\
;               FStar.UInt64.v x - FStar.UInt64.v y <= 0xffffffffffffffff /\
;               (forall (pure_result: FStar.UInt64.t).
;                   FStar.UInt64.v pure_result == FStar.UInt64.v x - FStar.UInt64.v y ==>
;                   p pure_result) ==>
;               FStar.UInt.size (FStar.UInt64.v x - FStar.UInt64.v y) 64 /\
;               (forall (pure_result: FStar.UInt64.t).
;                   FStar.UInt64.v x - FStar.UInt64.v y = FStar.UInt64.v pure_result ==>
;                   pure_result == FStar.UInt64.sub x y ==>
;                   (forall (return_val: FStar.UInt64.t). return_val == pure_result ==> p return_val))
;         ) /\
;         (forall (any_result: (x: FStar.UInt64.t -> y: FStar.UInt64.t -> Prims.Pure FStar.UInt64.t)).
;             (fun x y -> FStar.UInt64.sub x y) == any_result ==>
;             (forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;                 (* - Could not prove post-condition *)
;                 FStar.UInt64.lt x y = (FStar.UInt64.v x < FStar.UInt64.v y)) /\
;             (forall (any_result:
;                 (x: FStar.UInt64.t -> y: FStar.UInt64.t
;                     -> b: Prims.bool{b = (FStar.UInt64.v x < FStar.UInt64.v y)})).
;                 (fun x y -> FStar.UInt64.lt x y) == any_result ==>
;                 (forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;                     (* - Could not prove post-condition *)
;                     FStar.UInt64.lte x y = (FStar.UInt64.v x <= FStar.UInt64.v y)) /\
;                 (forall (any_result:
;                     (x: FStar.UInt64.t -> y: FStar.UInt64.t
;                         -> b: Prims.bool{b = (FStar.UInt64.v x <= FStar.UInt64.v y)})).
;                     (fun x y -> FStar.UInt64.lte x y) == any_result ==>
;                     (forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;                         (* - Could not prove post-condition *)
;                         FStar.UInt64.gt x y = (FStar.UInt64.v x > FStar.UInt64.v y)) /\
;                     (forall (any_result:
;                         (x: FStar.UInt64.t -> y: FStar.UInt64.t
;                             -> b: Prims.bool{b = (FStar.UInt64.v x > FStar.UInt64.v y)})).
;                         (fun x y -> FStar.UInt64.gt x y) == any_result ==>
;                         (forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;                             (* - Could not prove post-condition *)
;                             FStar.UInt64.gte x y = (FStar.UInt64.v x >= FStar.UInt64.v y)) /\
;                         (forall (any_result:
;                             (x: FStar.UInt64.t -> y: FStar.UInt64.t
;                                 -> b: Prims.bool{b = (FStar.UInt64.v x >= FStar.UInt64.v y)})).
;                             (fun x y -> FStar.UInt64.gte x y) == any_result ==>
;                             (forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;                                 (* - Could not prove post-condition *)
;                                 forall (p: Prims.pure_post FStar.UInt64.t).
;                                   FStar.UInt64.v y > 0 /\
;                                   (0 <= FStar.UInt64.v x % FStar.UInt64.v y) /\
;                                   (FStar.UInt64.v x % FStar.UInt64.v y <= 0xffffffffffffffff) /\
;                                   (forall (pure_result: FStar.UInt64.t).
;                                       FStar.UInt64.v pure_result ==
;                                       FStar.UInt64.v x % FStar.UInt64.v y ==>
;                                       p pure_result) ==>
;                                   FStar.UInt64.v y <> 0 /\
;                                   (forall (any_result: FStar.UInt64.t).
;                                       y == any_result ==>
;                                       (forall (pure_result: FStar.UInt64.t).
;                                           FStar.UInt.mod (FStar.UInt64.v x) (FStar.UInt64.v y) =
;                                           FStar.UInt64.v pure_result ==>
;                                           pure_result == FStar.UInt64.rem x y ==>
;                                           (forall (return_val: FStar.UInt64.t).
;                                               return_val == pure_result ==> p return_val)))) /\
;                             (forall (any_result:
;                                 (x: FStar.UInt64.t -> y: FStar.UInt64.t -> Prims.Pure FStar.UInt64.t
;                                 )).
;                                 (fun x y -> FStar.UInt64.rem x y) == any_result ==>
;                                 (forall (x: FStar.UInt64.t) (y: FStar.UInt64.t).
;                                     (* - Could not prove post-condition *)
;                                     forall (p: Prims.pure_post FStar.UInt64.t).
;                                       FStar.UInt64.v y <> 0 /\
;                                       (0 <= FStar.UInt64.v x / FStar.UInt64.v y) /\
;                                       (FStar.UInt64.v x / FStar.UInt64.v y <= 0xffffffffffffffff) /\
;                                       (forall (pure_result: FStar.UInt64.t).
;                                           FStar.UInt64.v pure_result ==
;                                           FStar.UInt64.v x / FStar.UInt64.v y ==>
;                                           p pure_result) ==>
;                                       FStar.UInt64.v y <> 0 /\
;                                       (forall (any_result: FStar.UInt64.t).
;                                           y == any_result ==>
;                                           (forall (pure_result: FStar.UInt64.t).
;                                               FStar.UInt64.v x / FStar.UInt64.v y =
;                                               FStar.UInt64.v pure_result ==>
;                                               pure_result == FStar.UInt64.div x y ==>
;                                               (forall (return_val: FStar.UInt64.t).
;                                                   return_val == pure_result ==> p return_val)))) /\
;                                 (forall (any_result:
;                                     (x: FStar.UInt64.t -> y: FStar.UInt64.t
;                                         -> Prims.Pure FStar.UInt64.t)).
;                                     (fun x y -> FStar.UInt64.div x y) == any_result ==>
;                                     (forall (x: FStar.UInt64.t). {:pattern FStar.UInt64.v x}
;                                         0 <= FStar.UInt64.v x /\
;                                         FStar.UInt64.v x <= 0xffffffffffffffff))))))))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bounded_int_u64’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
   (and
    ;; def=Pulse.Lib.BoundedIntegers.fst(157,8-157,30); use=Pulse.Lib.BoundedIntegers.fst(157,8-157,30)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.int)
        ;; def=Pulse.Lib.BoundedIntegers.fst(155,21-155,27); use=Pulse.Lib.BoundedIntegers.fst(157,8-157,30)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
            (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
           (BoxInt 0))
          @x0))
        ;; def=Pulse.Lib.BoundedIntegers.fst(155,31-155,54); use=Pulse.Lib.BoundedIntegers.fst(157,8-157,30)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
            (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
           @x0)
          (BoxInt 18446744073709551615))))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.BoundedIntegers.fst(157,8-157,30)
       (or
        label_1
        ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.BoundedIntegers.fst(157,8-157,30)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=Pulse.Lib.BoundedIntegers.fst(157,8-157,30)
         (FStar.UInt.size @x0 (BoxInt 64)))))
      :qid @query))
    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Tm_arrow_0a7b550d26d1f7783c7c5e1990842388)
        ;; def=Pulse.Lib.BoundedIntegers.fst(28,4-157,30); use=Pulse.Lib.BoundedIntegers.fst(28,4-157,30)
        (= FStar.UInt64.uint_to_t@tok @x0))
       ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
       (and
        (forall ((@x1 Term) (@x2 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.UInt64.t Dummy_value))
            (HasType @x2 (FStar.UInt64.t Dummy_value)))
           ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 (Prims.pure_post U_zero (FStar.UInt64.t Dummy_value)))
               ;; def=Pulse.Lib.BoundedIntegers.fst(155,21-155,27); use=Pulse.Lib.BoundedIntegers.fst(158,24-158,44)
               (BoxBool_proj_0
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
                   (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                  (BoxInt 0))
                 (Prims.op_Addition (FStar.UInt64.v @x1) (FStar.UInt64.v @x2))))
               ;; def=Pulse.Lib.BoundedIntegers.fst(155,31-155,54); use=Pulse.Lib.BoundedIntegers.fst(158,24-158,44)
               (BoxBool_proj_0
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
                   (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                  (Prims.op_Addition (FStar.UInt64.v @x1) (FStar.UInt64.v @x2)))
                 (BoxInt 18446744073709551615)))
               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(158,24-158,44)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (or label_2 (HasType @x4 (FStar.UInt64.t Dummy_value)))
                   ;; def=Pulse.Lib.BoundedIntegers.fst(29,80-29,96); use=Pulse.Lib.BoundedIntegers.fst(158,24-158,44)
                   (or
                    label_3
                    ;; def=Pulse.Lib.BoundedIntegers.fst(29,80-29,96); use=Pulse.Lib.BoundedIntegers.fst(158,24-158,44)
                    (=
                     (FStar.UInt64.v @x4)
                     (Prims.op_Addition (FStar.UInt64.v @x1) (FStar.UInt64.v @x2)))))
                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(158,24-158,44)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(158,24-158,44)
                   (ApplyTT @x3 @x4)))
                 :pattern
                  (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(158,24-158,44)
                   (Valid
                    ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(158,24-158,44)
                    (ApplyTT @x3 @x4)))
                 :qid @query.4)))
              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.BoundedIntegers.fst(158,24-158,44)
              (and
               ;; def=FStar.UInt64.fsti(88,12-88,32); use=Pulse.Lib.BoundedIntegers.fst(158,37-158,40)
               (or
                label_4
                ;; def=FStar.UInt64.fsti(88,12-88,32); use=Pulse.Lib.BoundedIntegers.fst(158,37-158,40)
                (Valid
                 ;; def=FStar.UInt64.fsti(88,12-88,32); use=Pulse.Lib.BoundedIntegers.fst(158,37-158,40)
                 (FStar.UInt.size
                  (Prims.op_Addition (FStar.UInt64.v @x1) (FStar.UInt64.v @x2))
                  (BoxInt 64))))
               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(158,24-158,44)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 (FStar.UInt64.t Dummy_value))
                   ;; def=FStar.UInt64.fsti(89,21-89,36); use=Pulse.Lib.BoundedIntegers.fst(158,37-158,40)
                   (=
                    (Prims.op_Addition (FStar.UInt64.v @x1) (FStar.UInt64.v @x2))
                    (FStar.UInt64.v @x4))
                   ;; def=Pulse.Lib.BoundedIntegers.fst(158,24-158,44); use=Pulse.Lib.BoundedIntegers.fst(158,24-158,44)
                   (= @x4 (FStar.UInt64.add @x1 @x2)))
                  ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 (FStar.UInt64.t Dummy_value))
                      ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                      (= @x5 @x4))
                     ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                     (Valid
                      ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                      (ApplyTT @x3 @x5)))
                    :qid @query.6)))
                 :qid @query.5))))
             :qid @query.3)))
          :qid @query.2))
        ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 Tm_arrow_6268b6a3ab5cbc31a0c62e14dac95633)
            ;; def=Pulse.Lib.BoundedIntegers.fst(29,6-158,44); use=Pulse.Lib.BoundedIntegers.fst(29,6-158,44)
            (= Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6 @x1))
           ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
           (and
            (forall ((@x2 Term) (@x3 Term))
             (! (implies
               (and
                (HasType @x2 (FStar.UInt64.t Dummy_value))
                (HasType @x3 (FStar.UInt64.t Dummy_value)))
               ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 (Prims.pure_post U_zero (FStar.UInt64.t Dummy_value)))
                   ;; def=Pulse.Lib.BoundedIntegers.fst(155,21-155,27); use=Pulse.Lib.BoundedIntegers.fst(159,24-159,44)
                   (BoxBool_proj_0
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
                       (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                      (BoxInt 0))
                     (Prims.op_Subtraction (FStar.UInt64.v @x2) (FStar.UInt64.v @x3))))
                   ;; def=Pulse.Lib.BoundedIntegers.fst(155,31-155,54); use=Pulse.Lib.BoundedIntegers.fst(159,24-159,44)
                   (BoxBool_proj_0
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
                       (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                      (Prims.op_Subtraction (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)))
                     (BoxInt 18446744073709551615)))
                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(159,24-159,44)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (or label_5 (HasType @x5 (FStar.UInt64.t Dummy_value)))
                       ;; def=Pulse.Lib.BoundedIntegers.fst(30,80-30,96); use=Pulse.Lib.BoundedIntegers.fst(159,24-159,44)
                       (or
                        label_6
                        ;; def=Pulse.Lib.BoundedIntegers.fst(30,80-30,96); use=Pulse.Lib.BoundedIntegers.fst(159,24-159,44)
                        (=
                         (FStar.UInt64.v @x5)
                         (Prims.op_Subtraction (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)))))
                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(159,24-159,44)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(159,24-159,44)
                       (ApplyTT @x4 @x5)))
                     :pattern
                      (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(159,24-159,44)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(159,24-159,44)
                        (ApplyTT @x4 @x5)))
                     :qid @query.10)))
                  ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.BoundedIntegers.fst(159,24-159,44)
                  (and
                   ;; def=FStar.UInt64.fsti(116,12-116,32); use=Pulse.Lib.BoundedIntegers.fst(159,37-159,40)
                   (or
                    label_7
                    ;; def=FStar.UInt64.fsti(116,12-116,32); use=Pulse.Lib.BoundedIntegers.fst(159,37-159,40)
                    (Valid
                     ;; def=FStar.UInt64.fsti(116,12-116,32); use=Pulse.Lib.BoundedIntegers.fst(159,37-159,40)
                     (FStar.UInt.size
                      (Prims.op_Subtraction (FStar.UInt64.v @x2) (FStar.UInt64.v @x3))
                      (BoxInt 64))))
                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(159,24-159,44)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 (FStar.UInt64.t Dummy_value))
                       ;; def=FStar.UInt64.fsti(117,21-117,36); use=Pulse.Lib.BoundedIntegers.fst(159,37-159,40)
                       (=
                        (Prims.op_Subtraction (FStar.UInt64.v @x2) (FStar.UInt64.v @x3))
                        (FStar.UInt64.v @x5))
                       ;; def=Pulse.Lib.BoundedIntegers.fst(159,24-159,44); use=Pulse.Lib.BoundedIntegers.fst(159,24-159,44)
                       (= @x5 (FStar.UInt64.sub @x2 @x3)))
                      ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                      (forall ((@x6 Term))
                       (! (implies
                         (and
                          (HasType @x6 (FStar.UInt64.t Dummy_value))
                          ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                          (= @x6 @x5))
                         ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                         (Valid
                          ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                          (ApplyTT @x4 @x6)))
                        :qid @query.12)))
                     :qid @query.11))))
                 :qid @query.9)))
              :qid @query.8))
            ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Tm_arrow_ed109a27a26827299536ab627a58c01a)
                ;; def=Pulse.Lib.BoundedIntegers.fst(30,6-159,44); use=Pulse.Lib.BoundedIntegers.fst(30,6-159,44)
                (= Tm_abs_255c03b7587cb24df910ae5057ac3633 @x2))
               ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
               (and
                (forall ((@x3 Term) (@x4 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.UInt64.t Dummy_value))
                    (HasType @x4 (FStar.UInt64.t Dummy_value)))
                   ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Pulse.Lib.BoundedIntegers.fst(160,37-160,43)
                   (or
                    label_8
                    ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Pulse.Lib.BoundedIntegers.fst(160,37-160,43)
                    (=
                     (FStar.UInt64.lt @x3 @x4)
                     (Prims.op_LessThan (FStar.UInt64.v @x3) (FStar.UInt64.v @x4)))))
                  :qid @query.14))
                ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3)
                    ;; def=Pulse.Lib.BoundedIntegers.fst(31,6-160,43); use=Pulse.Lib.BoundedIntegers.fst(31,6-160,43)
                    (= Tm_abs_843839a7d86259598a366244963893fe @x3))
                   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                   (and
                    (forall ((@x4 Term) (@x5 Term))
                     (! (implies
                       (and
                        (HasType @x4 (FStar.UInt64.t Dummy_value))
                        (HasType @x5 (FStar.UInt64.t Dummy_value)))
                       ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Pulse.Lib.BoundedIntegers.fst(161,38-161,45)
                       (or
                        label_9
                        ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Pulse.Lib.BoundedIntegers.fst(161,38-161,45)
                        (=
                         (FStar.UInt64.lte @x4 @x5)
                         (Prims.op_LessThanOrEqual (FStar.UInt64.v @x4) (FStar.UInt64.v @x5)))))
                      :qid @query.16))
                    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5)
                        ;; def=Pulse.Lib.BoundedIntegers.fst(32,6-161,45); use=Pulse.Lib.BoundedIntegers.fst(32,6-161,45)
                        (= Tm_abs_44b16d4735e6200d1cf27b608e00997a @x4))
                       ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                       (and
                        (forall ((@x5 Term) (@x6 Term))
                         (! (implies
                           (and
                            (HasType @x5 (FStar.UInt64.t Dummy_value))
                            (HasType @x6 (FStar.UInt64.t Dummy_value)))
                           ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Pulse.Lib.BoundedIntegers.fst(162,37-162,43)
                           (or
                            label_10
                            ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Pulse.Lib.BoundedIntegers.fst(162,37-162,43)
                            (=
                             (FStar.UInt64.gt @x5 @x6)
                             (Prims.op_GreaterThan (FStar.UInt64.v @x5) (FStar.UInt64.v @x6)))))
                          :qid @query.18))
                        ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc)
                            ;; def=Pulse.Lib.BoundedIntegers.fst(33,7-162,43); use=Pulse.Lib.BoundedIntegers.fst(33,7-162,43)
                            (= Tm_abs_4aa91020ce72bd570acb31346313c6c0 @x5))
                           ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                           (and
                            (forall ((@x6 Term) (@x7 Term))
                             (! (implies
                               (and
                                (HasType @x6 (FStar.UInt64.t Dummy_value))
                                (HasType @x7 (FStar.UInt64.t Dummy_value)))
                               ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Pulse.Lib.BoundedIntegers.fst(163,38-163,45)
                               (or
                                label_11
                                ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Pulse.Lib.BoundedIntegers.fst(163,38-163,45)
                                (=
                                 (FStar.UInt64.gte @x6 @x7)
                                 (Prims.op_GreaterThanOrEqual
                                  (FStar.UInt64.v @x6)
                                  (FStar.UInt64.v @x7)))))
                              :qid @query.20))
                            ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                            (forall ((@x6 Term))
                             (! (implies
                               (and
                                (HasType @x6 Tm_arrow_fa9ed240ab55f00ef735039549e1fe84)
                                ;; def=Pulse.Lib.BoundedIntegers.fst(34,7-163,45); use=Pulse.Lib.BoundedIntegers.fst(34,7-163,45)
                                (= Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf @x6))
                               ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                               (and
                                (forall ((@x7 Term) (@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType @x7 (FStar.UInt64.t Dummy_value))
                                    (HasType @x8 (FStar.UInt64.t Dummy_value)))
                                   ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                                   (forall ((@x9 Term))
                                    (! (implies
                                      (and
                                       (HasType
                                        @x9
                                        (Prims.pure_post U_zero (FStar.UInt64.t Dummy_value)))
                                       ;; def=Pulse.Lib.BoundedIntegers.fst(35,44-35,74); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
                                       (>
                                        (BoxInt_proj_0 (FStar.UInt64.v @x8))
                                        (BoxInt_proj_0 (BoxInt 0)))
                                       ;; def=Pulse.Lib.BoundedIntegers.fst(155,21-155,27); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
                                       (BoxBool_proj_0
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            Pulse.Lib.BoundedIntegers.op_Less_Equals@tok
                                            Prims.int)
                                           (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                                          (BoxInt 0))
                                         (Prims.op_Modulus (FStar.UInt64.v @x7) (FStar.UInt64.v @x8))))
                                       ;; def=Pulse.Lib.BoundedIntegers.fst(155,31-155,54); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
                                       (BoxBool_proj_0
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            Pulse.Lib.BoundedIntegers.op_Less_Equals@tok
                                            Prims.int)
                                           (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                                          (Prims.op_Modulus
                                           (FStar.UInt64.v @x7)
                                           (FStar.UInt64.v @x8)))
                                         (BoxInt 18446744073709551615)))
                                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (or label_12 (HasType @x10 (FStar.UInt64.t Dummy_value)))
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(35,114-35,130); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
                                           (or
                                            label_13
                                            ;; def=Pulse.Lib.BoundedIntegers.fst(35,114-35,130); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
                                            (=
                                             (FStar.UInt64.v @x10)
                                             (Prims.op_Modulus
                                              (FStar.UInt64.v @x7)
                                              (FStar.UInt64.v @x8)))))
                                          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
                                          (Valid
                                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
                                           (ApplyTT @x9 @x10)))
                                         :pattern
                                          (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
                                           (Valid
                                            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
                                            (ApplyTT @x9 @x10)))
                                         :qid @query.24)))
                                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
                                      (and
                                       ;; def=FStar.UInt64.fsti(176,19-176,27); use=Pulse.Lib.BoundedIntegers.fst(164,42-164,43)
                                       (or
                                        label_14
                                        ;; def=FStar.UInt64.fsti(176,19-176,27); use=Pulse.Lib.BoundedIntegers.fst(164,42-164,43)
                                        (not (= (FStar.UInt64.v @x8) (BoxInt 0))))
                                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (HasType @x10 (FStar.UInt64.t Dummy_value))
                                           ;; def=FStar.UInt64.fsti(176,15-176,16); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
                                           (= @x8 @x10))
                                          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(164,39-164,41)
                                          (forall ((@x11 Term))
                                           (! (implies
                                             (and
                                              (HasType @x11 (FStar.UInt64.t Dummy_value))
                                              ;; def=FStar.UInt64.fsti(178,21-178,53); use=Pulse.Lib.BoundedIntegers.fst(164,39-164,41)
                                              (=
                                               (FStar.UInt.mod
                                                (BoxInt 64)
                                                (FStar.UInt64.v @x7)
                                                (FStar.UInt64.v @x8))
                                               (FStar.UInt64.v @x11))
                                              ;; def=Pulse.Lib.BoundedIntegers.fst(164,37-164,43); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
                                              (= @x11 (FStar.UInt64.rem @x7 @x8)))
                                             ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                             (forall ((@x12 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x12 (FStar.UInt64.t Dummy_value))
                                                 ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                                 (= @x12 @x11))
                                                ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                (Valid
                                                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                 (ApplyTT @x9 @x12)))
                                               :qid @query.27)))
                                            :qid @query.26)))
                                         :qid @query.25))))
                                     :qid @query.23)))
                                  :qid @query.22))
                                ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                (forall ((@x7 Term))
                                 (! (implies
                                   (and
                                    (HasType @x7 Tm_arrow_b31bd8c55ee03a464aa71bbe52a690e0)
                                    ;; def=Pulse.Lib.BoundedIntegers.fst(35,6-164,43); use=Pulse.Lib.BoundedIntegers.fst(35,6-164,43)
                                    (= Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c @x7))
                                   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                                   (and
                                    (forall ((@x8 Term) (@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType @x8 (FStar.UInt64.t Dummy_value))
                                        (HasType @x9 (FStar.UInt64.t Dummy_value)))
                                       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x10
                                            (Prims.pure_post U_zero (FStar.UInt64.t Dummy_value)))
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(36,44-36,52); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
                                           (not (= (FStar.UInt64.v @x9) (BoxInt 0)))
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(155,21-155,27); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
                                           (BoxBool_proj_0
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                Pulse.Lib.BoundedIntegers.op_Less_Equals@tok
                                                Prims.int)
                                               (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                Dummy_value))
                                              (BoxInt 0))
                                             (Prims.op_Division
                                              (FStar.UInt64.v @x8)
                                              (FStar.UInt64.v @x9))))
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(155,31-155,54); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
                                           (BoxBool_proj_0
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                Pulse.Lib.BoundedIntegers.op_Less_Equals@tok
                                                Prims.int)
                                               (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                Dummy_value))
                                              (Prims.op_Division
                                               (FStar.UInt64.v @x8)
                                               (FStar.UInt64.v @x9)))
                                             (BoxInt 18446744073709551615)))
                                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
                                           (forall ((@x11 Term))
                                            (! (implies
                                              (and
                                               (or
                                                label_15
                                                (HasType @x11 (FStar.UInt64.t Dummy_value)))
                                               ;; def=Pulse.Lib.BoundedIntegers.fst(36,92-36,108); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
                                               (or
                                                label_16
                                                ;; def=Pulse.Lib.BoundedIntegers.fst(36,92-36,108); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
                                                (=
                                                 (FStar.UInt64.v @x11)
                                                 (Prims.op_Division
                                                  (FStar.UInt64.v @x8)
                                                  (FStar.UInt64.v @x9)))))
                                              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
                                              (Valid
                                               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
                                               (ApplyTT @x10 @x11)))
                                             :pattern
                                              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
                                               (Valid
                                                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
                                                (ApplyTT @x10 @x11)))
                                             :qid @query.31)))
                                          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
                                          (and
                                           ;; def=FStar.UInt64.fsti(167,19-167,27); use=Pulse.Lib.BoundedIntegers.fst(165,45-165,46)
                                           (or
                                            label_17
                                            ;; def=FStar.UInt64.fsti(167,19-167,27); use=Pulse.Lib.BoundedIntegers.fst(165,45-165,46)
                                            (not (= (FStar.UInt64.v @x9) (BoxInt 0))))
                                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
                                           (forall ((@x11 Term))
                                            (! (implies
                                              (and
                                               (HasType @x11 (FStar.UInt64.t Dummy_value))
                                               ;; def=FStar.UInt64.fsti(167,15-167,16); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
                                               (= @x9 @x11))
                                              ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(165,40-165,43)
                                              (forall ((@x12 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x12 (FStar.UInt64.t Dummy_value))
                                                  ;; def=FStar.UInt64.fsti(169,21-169,36); use=Pulse.Lib.BoundedIntegers.fst(165,40-165,43)
                                                  (=
                                                   (Prims.op_Division
                                                    (FStar.UInt64.v @x8)
                                                    (FStar.UInt64.v @x9))
                                                   (FStar.UInt64.v @x12))
                                                  ;; def=Pulse.Lib.BoundedIntegers.fst(165,37-165,46); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
                                                  (= @x12 (FStar.UInt64.div @x8 @x9)))
                                                 ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                                 (forall ((@x13 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x13 (FStar.UInt64.t Dummy_value))
                                                     ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                                     (= @x13 @x12))
                                                    ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                    (Valid
                                                     ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                     (ApplyTT @x10 @x13)))
                                                   :qid @query.34)))
                                                :qid @query.33)))
                                             :qid @query.32))))
                                         :qid @query.30)))
                                      :qid @query.29))
                                    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                    (forall ((@x8 Term))
                                     (! (implies
                                       (and
                                        (HasType @x8 Tm_arrow_b950854d2093c0254cc80c091f866c8a)
                                        ;; def=Pulse.Lib.BoundedIntegers.fst(36,6-165,46); use=Pulse.Lib.BoundedIntegers.fst(36,6-165,46)
                                        (= Tm_abs_cb7e8ac0aa64eba4d98894817d0df921 @x8))
                                       ;; def=Pulse.Lib.BoundedIntegers.fst(38,23-40,5); use=Pulse.Lib.BoundedIntegers.fst(166,17-166,19)
                                       (forall ((@x9 Term))
                                        (! (implies
                                          (HasType @x9 (FStar.UInt64.t Dummy_value))
                                          ;; def=Pulse.Lib.BoundedIntegers.fst(155,21-155,54); use=Pulse.Lib.BoundedIntegers.fst(166,17-166,19)
                                          (and
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(155,21-155,27); use=Pulse.Lib.BoundedIntegers.fst(166,17-166,19)
                                           (or
                                            label_18
                                            ;; def=Pulse.Lib.BoundedIntegers.fst(155,21-155,27); use=Pulse.Lib.BoundedIntegers.fst(166,17-166,19)
                                            (BoxBool_proj_0
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 Pulse.Lib.BoundedIntegers.op_Less_Equals@tok
                                                 Prims.int)
                                                (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                 Dummy_value))
                                               (BoxInt 0))
                                              (FStar.UInt64.v @x9))))
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(155,31-155,54); use=Pulse.Lib.BoundedIntegers.fst(166,17-166,19)
                                           (or
                                            label_19
                                            ;; def=Pulse.Lib.BoundedIntegers.fst(155,31-155,54); use=Pulse.Lib.BoundedIntegers.fst(166,17-166,19)
                                            (BoxBool_proj_0
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 Pulse.Lib.BoundedIntegers.op_Less_Equals@tok
                                                 Prims.int)
                                                (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                 Dummy_value))
                                               (FStar.UInt64.v @x9))
                                              (BoxInt 18446744073709551615))))))
                                         :pattern ((FStar.UInt64.v @x9))
                                         :qid @query.36)))
                                      :qid @query.35))))
                                  :qid @query.28))))
                              :qid @query.21))))
                          :qid @query.19))))
                      :qid @query.17))))
                  :qid @query.15))))
              :qid @query.13))))
          :qid @query.7))))
      :qid @query.1))))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_19")
(echo "label_18")
(echo "label_17")
(echo "label_16")
(echo "label_15")
(echo "label_14")
(echo "label_13")
(echo "label_12")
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

; QUERY ID: (Pulse.Lib.BoundedIntegers.bounded_int_u64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits (Term Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok () Term)
(declare-fun
 Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals
 (Term Term)
 Term)
(declare-fun Pulse.Lib.BoundedIntegers.bounded_int_u64 (Dummy_sort) Term)
(declare-fun Pulse.Lib.BoundedIntegers.fits (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.fits@tok () Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Greater_Equals (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok () Term)
(declare-fun Pulse.Lib.BoundedIntegers.v (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.v@tok () Term)
(declare-fun Tm_abs_255c03b7587cb24df910ae5057ac3633 () Term)
(declare-fun Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c () Term)
(declare-fun Tm_abs_44b16d4735e6200d1cf27b608e00997a () Term)
(declare-fun Tm_abs_4aa91020ce72bd570acb31346313c6c0 () Term)
(declare-fun Tm_abs_51e2db6b7e137f88896d6321b9c301bf (Term) Term)
(declare-fun Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf () Term)
(declare-fun Tm_abs_843839a7d86259598a366244963893fe () Term)
(declare-fun Tm_abs_8c23190ba9f2e322babc848d32f6266a (Term) Term)
(declare-fun Tm_abs_b264ffbb62cdda235d25000972d6bc9e () Term)
(declare-fun Tm_abs_c84976b002170d25830a69b1d97ef42f (Term) Term)
(declare-fun Tm_abs_cb7e8ac0aa64eba4d98894817d0df921 () Term)
(declare-fun Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6 () Term)
(declare-fun Tm_abs_f2a65e8cf9ecc4d3f5f3a04d83153a4b () Term)
; projectee: bounded_int t -> _: int -> prop
(declare-fun Tm_arrow_13d5227236c978c32b10db3c97e976eb () Term)
; x: UInt64.t -> y: UInt64.t -> b: bool{b = (UInt64.v x <= UInt64.v y)}
(declare-fun Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5 () Term)
; {| projectee: bounded_int t |} -> _: int -> prop
(declare-fun Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d (Term) Term)
; x: UInt64.t -> y: UInt64.t -> b: bool{b = (UInt64.v x > UInt64.v y)}
(declare-fun Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc () Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> b: bool{b = (projectee.v x >= projectee.v y)}
(declare-fun Tm_arrow_7826e4205937504c893799102dc1262c () Term)
; y: t -> b: bool{b = (projectee.v x >= projectee.v y)}
(declare-fun Tm_arrow_7b6c9722d5a467ba8544f9ad151fa3d4 (Term Term Term) Term)
; x: t -> y: t -> b: bool{b = (projectee.v x >= projectee.v y)}
(declare-fun Tm_arrow_81ccf9cff57b7c23a702de2779e9bb81 (Term Term) Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> b: bool{b = (projectee.v x >= projectee.v y)}
(declare-fun Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23 (Term) Term)
; {| projectee: bounded_int t |} -> _: int -> prop
(declare-fun Tm_arrow_bbc4b32bb5c411897890944c4decf274 () Term)
; x: t -> y: t -> b: bool{b = (projectee.v x >= projectee.v y)}
(declare-fun Tm_arrow_c67941173985d61b03eb5833815c72d0 (Term Term) Term)
; x: UInt64.t -> y: UInt64.t -> b: bool{b = (UInt64.v x < UInt64.v y)}
(declare-fun Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3 () Term)
; {| projectee: bounded_int t |} -> _: t -> Prims.GTot int
(declare-fun Tm_arrow_da6e98a846ee606cb40a989a6e52c23d () Term)
; {| projectee: bounded_int t |} -> _: t -> Prims.GTot int
(declare-fun Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75 (Term) Term)
; x: UInt64.t -> y: UInt64.t -> b: bool{b = (UInt64.v x >= UInt64.v y)}
(declare-fun Tm_arrow_fa9ed240ab55f00ef735039549e1fe84 () Term)
; x: UInt64.t -> Prims.GTot int
(declare-fun Tm_ghost_arrow_907a75c0b80b0310256a775327765977 () Term)
(declare-fun Tm_refine_0d44f95597fc6ce8f03594c4f76be322 (Term Term) Term)
(declare-fun Tm_refine_23b0da4834db6574add6ff4060a1c2ef (Term Term) Term)
(declare-fun Tm_refine_363f2e4014d255825f0fd4c0992e46ce (Term Term) Term)
(declare-fun Tm_refine_40a356aab87d824102f05d04ac80bff2 (Term Term) Term)
(declare-fun Tm_refine_e6732b16454005b0e0a7beb2c775731f (Term Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_unsigned; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_unsigned; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.fits@tok))
  :named @kick_partial_app_21dd43d54ca9cc56b7459e6cf4d77924))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (Valid
   (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok))
  :named @kick_partial_app_759d0e7a682ab69fa01790963bb0cc4c))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.UInt64.uint_to_t@tok))
  :named @kick_partial_app_8487c70b0f994b3dc05119e1f546aef6))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_unsigned; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_unsigned; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.v@tok))
  :named @kick_partial_app_b36df96a395fcaf6a3b940703fdc8c64))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_unsigned; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_unsigned; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok))
  :named @kick_partial_app_ff527e293ee25aade4c037b0d6e947a9))
; interpretation_Tm_arrow_13d5227236c978c32b10db3c97e976eb
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-26,21); use=Pulse.Lib.BoundedIntegers.fst(25,6-26,21)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_13d5227236c978c32b10db3c97e976eb)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-26,21); use=Pulse.Lib.BoundedIntegers.fst(25,6-26,21)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 (Pulse.Lib.BoundedIntegers.bounded_int @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Tm_arrow_3a9c22ddc54716caa0276c05e792d97e))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_13d5227236c978c32b10db3c97e976eb.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-26,21); use=Pulse.Lib.BoundedIntegers.fst(25,6-26,21)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_13d5227236c978c32b10db3c97e976eb.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_13d5227236c978c32b10db3c97e976eb))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_13d5227236c978c32b10db3c97e976eb))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_13d5227236c978c32b10db3c97e976eb))
; interpretation_Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5)
     (and
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (FStar.UInt64.t Dummy_value)) (HasType @x2 (FStar.UInt64.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_23b0da4834db6574add6ff4060a1c2ef @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.UInt64.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5))
; interpretation_Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-26,21); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d @x1))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-26,21); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Pulse.Lib.BoundedIntegers.bounded_int @x1))
         (HasType (ApplyTT @x0 @x2) Tm_arrow_3a9c22ddc54716caa0276c05e792d97e))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d @x1)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d))
; interpretation_Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc)
     (and
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (FStar.UInt64.t Dummy_value)) (HasType @x2 (FStar.UInt64.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_363f2e4014d255825f0fd4c0992e46ce @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.UInt64.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc))
; interpretation_Tm_arrow_7826e4205937504c893799102dc1262c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,8)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_7826e4205937504c893799102dc1262c)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,8)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_7826e4205937504c893799102dc1262c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_7826e4205937504c893799102dc1262c))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_7826e4205937504c893799102dc1262c))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_7826e4205937504c893799102dc1262c))
; interpretation_Tm_arrow_7b6c9722d5a467ba8544f9ad151fa3d4
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7b6c9722d5a467ba8544f9ad151fa3d4 @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,8)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_e6732b16454005b0e0a7beb2c775731f @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_7b6c9722d5a467ba8544f9ad151fa3d4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7b6c9722d5a467ba8544f9ad151fa3d4 @x1 @x2 @x3)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_7b6c9722d5a467ba8544f9ad151fa3d4))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_7b6c9722d5a467ba8544f9ad151fa3d4))
; interpretation_Tm_arrow_81ccf9cff57b7c23a702de2779e9bb81
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_81ccf9cff57b7c23a702de2779e9bb81 @x1 @x2))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,54)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (Tm_refine_e6732b16454005b0e0a7beb2c775731f @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_81ccf9cff57b7c23a702de2779e9bb81.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,54)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_81ccf9cff57b7c23a702de2779e9bb81.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_81ccf9cff57b7c23a702de2779e9bb81 @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_81ccf9cff57b7c23a702de2779e9bb81))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_81ccf9cff57b7c23a702de2779e9bb81))
; interpretation_Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23 @x1))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,8)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Pulse.Lib.BoundedIntegers.bounded_int @x1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_c67941173985d61b03eb5833815c72d0 @x1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23 @x1)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23))
; interpretation_Tm_arrow_bbc4b32bb5c411897890944c4decf274
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-26,21); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_bbc4b32bb5c411897890944c4decf274)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-26,21); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_bbc4b32bb5c411897890944c4decf274.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_bbc4b32bb5c411897890944c4decf274))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_bbc4b32bb5c411897890944c4decf274))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_bbc4b32bb5c411897890944c4decf274))
; interpretation_Tm_arrow_c67941173985d61b03eb5833815c72d0
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c67941173985d61b03eb5833815c72d0 @x1 @x2))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,8)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_7b6c9722d5a467ba8544f9ad151fa3d4 @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_c67941173985d61b03eb5833815c72d0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c67941173985d61b03eb5833815c72d0 @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_c67941173985d61b03eb5833815c72d0))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_c67941173985d61b03eb5833815c72d0))
; interpretation_Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3)
     (and
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (FStar.UInt64.t Dummy_value)) (HasType @x2 (FStar.UInt64.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_0d44f95597fc6ce8f03594c4f76be322 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.UInt64.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3))
; interpretation_Tm_arrow_da6e98a846ee606cb40a989a6e52c23d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-27,21); use=Pulse.Lib.BoundedIntegers.fst(25,19-27,5)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_da6e98a846ee606cb40a989a6e52c23d)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-27,21); use=Pulse.Lib.BoundedIntegers.fst(25,19-27,5)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_da6e98a846ee606cb40a989a6e52c23d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_da6e98a846ee606cb40a989a6e52c23d))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_da6e98a846ee606cb40a989a6e52c23d))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_da6e98a846ee606cb40a989a6e52c23d))
; interpretation_Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-27,21); use=Pulse.Lib.BoundedIntegers.fst(25,19-27,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75 @x1))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-27,21); use=Pulse.Lib.BoundedIntegers.fst(25,19-27,5)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Pulse.Lib.BoundedIntegers.bounded_int @x1))
         (HasType (ApplyTT @x0 @x2) (Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75 @x1)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75))
; interpretation_Tm_arrow_fa9ed240ab55f00ef735039549e1fe84
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_fa9ed240ab55f00ef735039549e1fe84)
     (and
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (FStar.UInt64.t Dummy_value)) (HasType @x2 (FStar.UInt64.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_40a356aab87d824102f05d04ac80bff2 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_fa9ed240ab55f00ef735039549e1fe84.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt64.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.UInt64.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_fa9ed240ab55f00ef735039549e1fe84.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_fa9ed240ab55f00ef735039549e1fe84))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_fa9ed240ab55f00ef735039549e1fe84))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_fa9ed240ab55f00ef735039549e1fe84))
; interpretation_Tm_ghost_arrow_907a75c0b80b0310256a775327765977
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=FStar.UInt64.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_ghost_arrow_907a75c0b80b0310256a775327765977)
     ;; def=FStar.UInt64.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
     (forall ((@x1 Term))
      (! (implies (HasType @x1 (FStar.UInt64.t Dummy_value)) (HasType (ApplyTT @x0 @x1) Prims.int))
       :pattern ((ApplyTT @x0 @x1))
       :qid
        Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_907a75c0b80b0310256a775327765977.1)))
    :pattern ((HasTypeZ @x0 Tm_ghost_arrow_907a75c0b80b0310256a775327765977))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_907a75c0b80b0310256a775327765977))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_907a75c0b80b0310256a775327765977))
; Equation for Pulse.Lib.BoundedIntegers.bounded_int_u64
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(154,9-154,24); use=Pulse.Lib.BoundedIntegers.fst(154,9-154,24)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.BoundedIntegers.fst(154,9-154,24); use=Pulse.Lib.BoundedIntegers.fst(154,9-154,24)
     (Pulse.Lib.BoundedIntegers.bounded_int_u64 @u0)
     (Pulse.Lib.BoundedIntegers.Mkbounded_int
      (FStar.UInt64.t Dummy_value)
      Tm_abs_f2a65e8cf9ecc4d3f5f3a04d83153a4b
      Tm_abs_b264ffbb62cdda235d25000972d6bc9e
      FStar.UInt64.uint_to_t@tok
      Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6
      Tm_abs_255c03b7587cb24df910ae5057ac3633
      Tm_abs_843839a7d86259598a366244963893fe
      Tm_abs_44b16d4735e6200d1cf27b608e00997a
      Tm_abs_4aa91020ce72bd570acb31346313c6c0
      Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf
      Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c
      Tm_abs_cb7e8ac0aa64eba4d98894817d0df921
      Tm_unit))
    :pattern
     (;; def=Pulse.Lib.BoundedIntegers.fst(154,9-154,24); use=Pulse.Lib.BoundedIntegers.fst(154,9-154,24)
      (Pulse.Lib.BoundedIntegers.bounded_int_u64 @u0))
    :qid equation_Pulse.Lib.BoundedIntegers.bounded_int_u64))
  :named equation_Pulse.Lib.BoundedIntegers.bounded_int_u64))
; Equation for Pulse.Lib.BoundedIntegers.fits
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(26,4-26,8); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.BoundedIntegers.fits @x0) (Tm_abs_8c23190ba9f2e322babc848d32f6266a @x0))
    :pattern ((Pulse.Lib.BoundedIntegers.fits @x0))
    :qid equation_Pulse.Lib.BoundedIntegers.fits))
  :named equation_Pulse.Lib.BoundedIntegers.fits))
; Equation for Pulse.Lib.BoundedIntegers.op_Greater_Equals
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,7-34,8); use=Pulse.Lib.BoundedIntegers.fst(34,7-34,8)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.op_Greater_Equals @x0)
     (Tm_abs_51e2db6b7e137f88896d6321b9c301bf @x0))
    :pattern ((Pulse.Lib.BoundedIntegers.op_Greater_Equals @x0))
    :qid equation_Pulse.Lib.BoundedIntegers.op_Greater_Equals))
  :named equation_Pulse.Lib.BoundedIntegers.op_Greater_Equals))
; Equation for Pulse.Lib.BoundedIntegers.v
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(27,4-27,5); use=Pulse.Lib.BoundedIntegers.fst(27,4-27,5)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.BoundedIntegers.v @x0) (Tm_abs_c84976b002170d25830a69b1d97ef42f @x0))
    :pattern ((Pulse.Lib.BoundedIntegers.v @x0))
    :qid equation_Pulse.Lib.BoundedIntegers.v))
  :named equation_Pulse.Lib.BoundedIntegers.v))
; function token typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(26,4-26,8); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok
       Tm_arrow_13d5227236c978c32b10db3c97e976eb))
     ;; def=Pulse.Lib.BoundedIntegers.fst(26,4-26,8); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok @x1) @x2)
        (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits @x1 @x2))
       :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits @x1 @x2))
       :qid function_token_typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok))
    :qid function_token_typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits))
  :named function_token_typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits))
; function token typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(26,4-26,8); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType Pulse.Lib.BoundedIntegers.fits@tok Tm_arrow_bbc4b32bb5c411897890944c4decf274))
     ;; def=Pulse.Lib.BoundedIntegers.fst(26,4-26,8); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
     (forall ((@x1 Term))
      (! (= (ApplyTT Pulse.Lib.BoundedIntegers.fits@tok @x1) (Pulse.Lib.BoundedIntegers.fits @x1))
       :pattern ((Pulse.Lib.BoundedIntegers.fits @x1))
       :qid function_token_typing_Pulse.Lib.BoundedIntegers.fits.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.BoundedIntegers.fits@tok))
    :qid function_token_typing_Pulse.Lib.BoundedIntegers.fits))
  :named function_token_typing_Pulse.Lib.BoundedIntegers.fits))
; function token typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,7-34,8); use=Pulse.Lib.BoundedIntegers.fst(34,7-34,8)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok
       Tm_arrow_7826e4205937504c893799102dc1262c))
     ;; def=Pulse.Lib.BoundedIntegers.fst(34,7-34,8); use=Pulse.Lib.BoundedIntegers.fst(34,7-34,8)
     (forall ((@x1 Term))
      (! (=
        (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok @x1)
        (Pulse.Lib.BoundedIntegers.op_Greater_Equals @x1))
       :pattern ((Pulse.Lib.BoundedIntegers.op_Greater_Equals @x1))
       :qid function_token_typing_Pulse.Lib.BoundedIntegers.op_Greater_Equals.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok))
    :qid function_token_typing_Pulse.Lib.BoundedIntegers.op_Greater_Equals))
  :named function_token_typing_Pulse.Lib.BoundedIntegers.op_Greater_Equals))
; function token typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(27,4-27,5); use=Pulse.Lib.BoundedIntegers.fst(27,4-27,5)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType Pulse.Lib.BoundedIntegers.v@tok Tm_arrow_da6e98a846ee606cb40a989a6e52c23d))
     ;; def=Pulse.Lib.BoundedIntegers.fst(27,4-27,5); use=Pulse.Lib.BoundedIntegers.fst(27,4-27,5)
     (forall ((@x1 Term))
      (! (= (ApplyTT Pulse.Lib.BoundedIntegers.v@tok @x1) (Pulse.Lib.BoundedIntegers.v @x1))
       :pattern ((Pulse.Lib.BoundedIntegers.v @x1))
       :qid function_token_typing_Pulse.Lib.BoundedIntegers.v.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.BoundedIntegers.v@tok))
    :qid function_token_typing_Pulse.Lib.BoundedIntegers.v))
  :named function_token_typing_Pulse.Lib.BoundedIntegers.v))
; haseq for Tm_refine_0d44f95597fc6ce8f03594c4f76be322
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0d44f95597fc6ce8f03594c4f76be322 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0d44f95597fc6ce8f03594c4f76be322 @x0 @x1))))
    :qid haseqTm_refine_0d44f95597fc6ce8f03594c4f76be322))
  :named haseqTm_refine_0d44f95597fc6ce8f03594c4f76be322))
; haseq for Tm_refine_23b0da4834db6574add6ff4060a1c2ef
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_23b0da4834db6574add6ff4060a1c2ef @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_23b0da4834db6574add6ff4060a1c2ef @x0 @x1))))
    :qid haseqTm_refine_23b0da4834db6574add6ff4060a1c2ef))
  :named haseqTm_refine_23b0da4834db6574add6ff4060a1c2ef))
; haseq for Tm_refine_363f2e4014d255825f0fd4c0992e46ce
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_363f2e4014d255825f0fd4c0992e46ce @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_363f2e4014d255825f0fd4c0992e46ce @x0 @x1))))
    :qid haseqTm_refine_363f2e4014d255825f0fd4c0992e46ce))
  :named haseqTm_refine_363f2e4014d255825f0fd4c0992e46ce))
; haseq for Tm_refine_40a356aab87d824102f05d04ac80bff2
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_40a356aab87d824102f05d04ac80bff2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_40a356aab87d824102f05d04ac80bff2 @x0 @x1))))
    :qid haseqTm_refine_40a356aab87d824102f05d04ac80bff2))
  :named haseqTm_refine_40a356aab87d824102f05d04ac80bff2))
; haseq for Tm_refine_e6732b16454005b0e0a7beb2c775731f
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(34,28-34,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e6732b16454005b0e0a7beb2c775731f @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e6732b16454005b0e0a7beb2c775731f @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e6732b16454005b0e0a7beb2c775731f))
  :named haseqTm_refine_e6732b16454005b0e0a7beb2c775731f))
; interpretation_Tm_abs_255c03b7587cb24df910ae5057ac3633
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(159,24-159,44); use=Pulse.Lib.BoundedIntegers.fst(159,24-159,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_255c03b7587cb24df910ae5057ac3633 @x0) @x1)
     (FStar.UInt64.sub @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_255c03b7587cb24df910ae5057ac3633 @x0) @x1))
    :qid interpretation_Tm_abs_255c03b7587cb24df910ae5057ac3633))
  :named interpretation_Tm_abs_255c03b7587cb24df910ae5057ac3633))
; interpretation_Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(164,37-164,43); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c @x0) @x1)
     (FStar.UInt64.rem @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c @x0) @x1))
    :qid interpretation_Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c))
  :named interpretation_Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c))
; interpretation_Tm_abs_44b16d4735e6200d1cf27b608e00997a
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(161,38-161,45); use=Pulse.Lib.BoundedIntegers.fst(161,38-161,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_44b16d4735e6200d1cf27b608e00997a @x0) @x1)
     (FStar.UInt64.lte @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_44b16d4735e6200d1cf27b608e00997a @x0) @x1))
    :qid interpretation_Tm_abs_44b16d4735e6200d1cf27b608e00997a))
  :named interpretation_Tm_abs_44b16d4735e6200d1cf27b608e00997a))
; interpretation_Tm_abs_4aa91020ce72bd570acb31346313c6c0
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(162,37-162,43); use=Pulse.Lib.BoundedIntegers.fst(162,37-162,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_4aa91020ce72bd570acb31346313c6c0 @x0) @x1)
     (FStar.UInt64.gt @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_4aa91020ce72bd570acb31346313c6c0 @x0) @x1))
    :qid interpretation_Tm_abs_4aa91020ce72bd570acb31346313c6c0))
  :named interpretation_Tm_abs_4aa91020ce72bd570acb31346313c6c0))
; interpretation_Tm_abs_51e2db6b7e137f88896d6321b9c301bf
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,0-42,1); use=Pulse.Lib.BoundedIntegers.fst(25,0-42,1)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_51e2db6b7e137f88896d6321b9c301bf @x1) @x0)
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals @x1 @x0))
    :pattern ((ApplyTT (Tm_abs_51e2db6b7e137f88896d6321b9c301bf @x1) @x0))
    :qid interpretation_Tm_abs_51e2db6b7e137f88896d6321b9c301bf))
  :named interpretation_Tm_abs_51e2db6b7e137f88896d6321b9c301bf))
; interpretation_Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(163,38-163,45); use=Pulse.Lib.BoundedIntegers.fst(163,38-163,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf @x0) @x1)
     (FStar.UInt64.gte @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf @x0) @x1))
    :qid interpretation_Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf))
  :named interpretation_Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf))
; interpretation_Tm_abs_843839a7d86259598a366244963893fe
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(160,37-160,43); use=Pulse.Lib.BoundedIntegers.fst(160,37-160,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_843839a7d86259598a366244963893fe @x0) @x1)
     (FStar.UInt64.lt @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_843839a7d86259598a366244963893fe @x0) @x1))
    :qid interpretation_Tm_abs_843839a7d86259598a366244963893fe))
  :named interpretation_Tm_abs_843839a7d86259598a366244963893fe))
; interpretation_Tm_abs_8c23190ba9f2e322babc848d32f6266a
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,0-42,1); use=Pulse.Lib.BoundedIntegers.fst(25,0-42,1)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_8c23190ba9f2e322babc848d32f6266a @x1) @x0)
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits @x1 @x0))
    :pattern ((ApplyTT (Tm_abs_8c23190ba9f2e322babc848d32f6266a @x1) @x0))
    :qid interpretation_Tm_abs_8c23190ba9f2e322babc848d32f6266a))
  :named interpretation_Tm_abs_8c23190ba9f2e322babc848d32f6266a))
; interpretation_Tm_abs_b264ffbb62cdda235d25000972d6bc9e
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(156,18-156,34); use=Pulse.Lib.BoundedIntegers.fst(156,18-156,34)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_b264ffbb62cdda235d25000972d6bc9e @x0) (FStar.UInt64.v @x0))
    :pattern ((ApplyTT Tm_abs_b264ffbb62cdda235d25000972d6bc9e @x0))
    :qid interpretation_Tm_abs_b264ffbb62cdda235d25000972d6bc9e))
  :named interpretation_Tm_abs_b264ffbb62cdda235d25000972d6bc9e))
; interpretation_Tm_abs_c84976b002170d25830a69b1d97ef42f
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,0-42,1); use=Pulse.Lib.BoundedIntegers.fst(25,0-42,1)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_c84976b002170d25830a69b1d97ef42f @x1) @x0)
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v @x1 @x0))
    :pattern ((ApplyTT (Tm_abs_c84976b002170d25830a69b1d97ef42f @x1) @x0))
    :qid interpretation_Tm_abs_c84976b002170d25830a69b1d97ef42f))
  :named interpretation_Tm_abs_c84976b002170d25830a69b1d97ef42f))
; interpretation_Tm_abs_cb7e8ac0aa64eba4d98894817d0df921
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(165,37-165,46); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_cb7e8ac0aa64eba4d98894817d0df921 @x0) @x1)
     (FStar.UInt64.div @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_cb7e8ac0aa64eba4d98894817d0df921 @x0) @x1))
    :qid interpretation_Tm_abs_cb7e8ac0aa64eba4d98894817d0df921))
  :named interpretation_Tm_abs_cb7e8ac0aa64eba4d98894817d0df921))
; interpretation_Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(158,24-158,44); use=Pulse.Lib.BoundedIntegers.fst(158,24-158,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6 @x0) @x1)
     (FStar.UInt64.add @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6 @x0) @x1))
    :qid interpretation_Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6))
  :named interpretation_Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6))
; interpretation_Tm_abs_f2a65e8cf9ecc4d3f5f3a04d83153a4b
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(155,21-155,54); use=Pulse.Lib.BoundedIntegers.fst(155,21-155,54)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_f2a65e8cf9ecc4d3f5f3a04d83153a4b @x0)
     (Prims.l_and
      (Prims.b2t
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
          (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
         (BoxInt 0))
        @x0))
      (Prims.b2t
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
          (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
         @x0)
        (BoxInt 18446744073709551615)))))
    :pattern ((ApplyTT Tm_abs_f2a65e8cf9ecc4d3f5f3a04d83153a4b @x0))
    :qid interpretation_Tm_abs_f2a65e8cf9ecc4d3f5f3a04d83153a4b))
  :named interpretation_Tm_abs_f2a65e8cf9ecc4d3f5f3a04d83153a4b))
; kinding_Tm_arrow_13d5227236c978c32b10db3c97e976eb
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_13d5227236c978c32b10db3c97e976eb (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_13d5227236c978c32b10db3c97e976eb))
; kinding_Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5 (Tm_type U_zero))
  :named kinding_Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5))
; kinding_Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-26,21); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d))
  :named kinding_Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d))
; kinding_Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc (Tm_type U_zero))
  :named kinding_Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc))
; kinding_Tm_arrow_7826e4205937504c893799102dc1262c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_7826e4205937504c893799102dc1262c (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_7826e4205937504c893799102dc1262c))
; kinding_Tm_arrow_7b6c9722d5a467ba8544f9ad151fa3d4
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_7b6c9722d5a467ba8544f9ad151fa3d4 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_7b6c9722d5a467ba8544f9ad151fa3d4 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_7b6c9722d5a467ba8544f9ad151fa3d4))
  :named kinding_Tm_arrow_7b6c9722d5a467ba8544f9ad151fa3d4))
; kinding_Tm_arrow_81ccf9cff57b7c23a702de2779e9bb81
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_81ccf9cff57b7c23a702de2779e9bb81 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_81ccf9cff57b7c23a702de2779e9bb81 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_81ccf9cff57b7c23a702de2779e9bb81))
  :named kinding_Tm_arrow_81ccf9cff57b7c23a702de2779e9bb81))
; kinding_Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,8)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23))
  :named kinding_Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23))
; kinding_Tm_arrow_bbc4b32bb5c411897890944c4decf274
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_bbc4b32bb5c411897890944c4decf274 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_bbc4b32bb5c411897890944c4decf274))
; kinding_Tm_arrow_c67941173985d61b03eb5833815c72d0
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_c67941173985d61b03eb5833815c72d0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c67941173985d61b03eb5833815c72d0 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c67941173985d61b03eb5833815c72d0))
  :named kinding_Tm_arrow_c67941173985d61b03eb5833815c72d0))
; kinding_Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3 (Tm_type U_zero))
  :named kinding_Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3))
; kinding_Tm_arrow_da6e98a846ee606cb40a989a6e52c23d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_da6e98a846ee606cb40a989a6e52c23d (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_da6e98a846ee606cb40a989a6e52c23d))
; kinding_Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-27,21); use=Pulse.Lib.BoundedIntegers.fst(25,19-27,5)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75))
  :named kinding_Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75))
; kinding_Tm_arrow_fa9ed240ab55f00ef735039549e1fe84
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_fa9ed240ab55f00ef735039549e1fe84 (Tm_type U_zero))
  :named kinding_Tm_arrow_fa9ed240ab55f00ef735039549e1fe84))
; kinding_Tm_ghost_arrow_907a75c0b80b0310256a775327765977
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_ghost_arrow_907a75c0b80b0310256a775327765977 (Tm_type U_zero))
  :named kinding_Tm_ghost_arrow_907a75c0b80b0310256a775327765977))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(26,4-26,8); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits @x0 @x1)
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@fits @x1))
    :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits @x0 @x1))
    :qid proj_equation_Pulse.Lib.BoundedIntegers.Mkbounded_int_@fits))
  :named proj_equation_Pulse.Lib.BoundedIntegers.Mkbounded_int_@fits))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,7-34,8); use=Pulse.Lib.BoundedIntegers.fst(34,7-34,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals @x0 @x1)
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Greater_Equals @x1))
    :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals @x0 @x1))
    :qid proj_equation_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Greater_Equals))
  :named proj_equation_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Greater_Equals))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0d44f95597fc6ce8f03594c4f76be322 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
      (= @x1 (Prims.op_LessThan (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0d44f95597fc6ce8f03594c4f76be322 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0d44f95597fc6ce8f03594c4f76be322))
  :named refinement_interpretation_Tm_refine_0d44f95597fc6ce8f03594c4f76be322))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_23b0da4834db6574add6ff4060a1c2ef @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
      (= @x1 (Prims.op_LessThanOrEqual (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_23b0da4834db6574add6ff4060a1c2ef @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_23b0da4834db6574add6ff4060a1c2ef))
  :named refinement_interpretation_Tm_refine_23b0da4834db6574add6ff4060a1c2ef))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_363f2e4014d255825f0fd4c0992e46ce @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
      (= @x1 (Prims.op_GreaterThan (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_363f2e4014d255825f0fd4c0992e46ce @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_363f2e4014d255825f0fd4c0992e46ce))
  :named refinement_interpretation_Tm_refine_363f2e4014d255825f0fd4c0992e46ce))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_40a356aab87d824102f05d04ac80bff2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
      (= @x1 (Prims.op_GreaterThanOrEqual (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_40a356aab87d824102f05d04ac80bff2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_40a356aab87d824102f05d04ac80bff2))
  :named refinement_interpretation_Tm_refine_40a356aab87d824102f05d04ac80bff2))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(34,28-34,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e6732b16454005b0e0a7beb2c775731f @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Pulse.Lib.BoundedIntegers.fst(34,37-34,53)
      (=
       @x1
       (Prims.op_GreaterThanOrEqual
        (ApplyTT
         (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x2) @x3)
         @x4)
        (ApplyTT
         (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x2) @x3)
         @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e6732b16454005b0e0a7beb2c775731f @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e6732b16454005b0e0a7beb2c775731f))
  :named refinement_interpretation_Tm_refine_e6732b16454005b0e0a7beb2c775731f))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0d44f95597fc6ce8f03594c4f76be322 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0d44f95597fc6ce8f03594c4f76be322 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0d44f95597fc6ce8f03594c4f76be322))
  :named refinement_kinding_Tm_refine_0d44f95597fc6ce8f03594c4f76be322))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_23b0da4834db6574add6ff4060a1c2ef @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_23b0da4834db6574add6ff4060a1c2ef @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_23b0da4834db6574add6ff4060a1c2ef))
  :named refinement_kinding_Tm_refine_23b0da4834db6574add6ff4060a1c2ef))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_363f2e4014d255825f0fd4c0992e46ce @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_363f2e4014d255825f0fd4c0992e46ce @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_363f2e4014d255825f0fd4c0992e46ce))
  :named refinement_kinding_Tm_refine_363f2e4014d255825f0fd4c0992e46ce))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(155,4-166,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_40a356aab87d824102f05d04ac80bff2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_40a356aab87d824102f05d04ac80bff2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_40a356aab87d824102f05d04ac80bff2))
  :named refinement_kinding_Tm_refine_40a356aab87d824102f05d04ac80bff2))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(34,28-34,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e6732b16454005b0e0a7beb2c775731f @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e6732b16454005b0e0a7beb2c775731f @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e6732b16454005b0e0a7beb2c775731f))
  :named refinement_kinding_Tm_refine_e6732b16454005b0e0a7beb2c775731f))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(26,4-26,8); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok @x0) @x1)
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits @x0 @x1))
    :pattern
     ((ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok @x0) @x1))
    :qid token_correspondence_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits))
  :named token_correspondence_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(26,4-26,8); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.BoundedIntegers.fits@tok @x0) (Pulse.Lib.BoundedIntegers.fits @x0))
    :pattern ((ApplyTT Pulse.Lib.BoundedIntegers.fits@tok @x0))
    :qid token_correspondence_Pulse.Lib.BoundedIntegers.fits))
  :named token_correspondence_Pulse.Lib.BoundedIntegers.fits))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,7-34,8); use=Pulse.Lib.BoundedIntegers.fst(34,7-34,8)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok @x0)
     (Pulse.Lib.BoundedIntegers.op_Greater_Equals @x0))
    :pattern ((ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok @x0))
    :qid token_correspondence_Pulse.Lib.BoundedIntegers.op_Greater_Equals))
  :named token_correspondence_Pulse.Lib.BoundedIntegers.op_Greater_Equals))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(27,4-27,5); use=Pulse.Lib.BoundedIntegers.fst(27,4-27,5)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.BoundedIntegers.v@tok @x0) (Pulse.Lib.BoundedIntegers.v @x0))
    :pattern ((ApplyTT Pulse.Lib.BoundedIntegers.v@tok @x0))
    :qid token_correspondence_Pulse.Lib.BoundedIntegers.v))
  :named token_correspondence_Pulse.Lib.BoundedIntegers.v))
; tot_fun_Tm_abs_255c03b7587cb24df910ae5057ac3633
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_255c03b7587cb24df910ae5057ac3633)
   ;; def=Pulse.Lib.BoundedIntegers.fst(159,24-159,44); use=Pulse.Lib.BoundedIntegers.fst(159,24-159,44)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_255c03b7587cb24df910ae5057ac3633 @x0))
     :pattern ((ApplyTT Tm_abs_255c03b7587cb24df910ae5057ac3633 @x0))
     :qid tot_fun_Tm_abs_255c03b7587cb24df910ae5057ac3633)))
  :named tot_fun_Tm_abs_255c03b7587cb24df910ae5057ac3633))
; tot_fun_Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c)
   ;; def=Pulse.Lib.BoundedIntegers.fst(164,37-164,43); use=Pulse.Lib.BoundedIntegers.fst(164,37-164,43)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c @x0))
     :pattern ((ApplyTT Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c @x0))
     :qid tot_fun_Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c)))
  :named tot_fun_Tm_abs_326ca1c240b952c0e935a4acf0dd4e3c))
; tot_fun_Tm_abs_cb7e8ac0aa64eba4d98894817d0df921
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_cb7e8ac0aa64eba4d98894817d0df921)
   ;; def=Pulse.Lib.BoundedIntegers.fst(165,37-165,46); use=Pulse.Lib.BoundedIntegers.fst(165,37-165,46)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_cb7e8ac0aa64eba4d98894817d0df921 @x0))
     :pattern ((ApplyTT Tm_abs_cb7e8ac0aa64eba4d98894817d0df921 @x0))
     :qid tot_fun_Tm_abs_cb7e8ac0aa64eba4d98894817d0df921)))
  :named tot_fun_Tm_abs_cb7e8ac0aa64eba4d98894817d0df921))
; tot_fun_Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6)
   ;; def=Pulse.Lib.BoundedIntegers.fst(158,24-158,44); use=Pulse.Lib.BoundedIntegers.fst(158,24-158,44)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6 @x0))
     :pattern ((ApplyTT Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6 @x0))
     :qid tot_fun_Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6)))
  :named tot_fun_Tm_abs_ce0ee0237f85cfbcc7bf931e4507ffb6))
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
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(26,4-26,8); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Pulse.Lib.BoundedIntegers.bounded_int @x0)))
     (HasType
      (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits @x0 @x1)
      Tm_arrow_3a9c22ddc54716caa0276c05e792d97e))
    :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits @x0 @x1))
    :qid typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits))
  :named typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,7-34,8); use=Pulse.Lib.BoundedIntegers.fst(34,7-34,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Pulse.Lib.BoundedIntegers.bounded_int @x0)))
     (HasType
      (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals @x0 @x1)
      (Tm_arrow_81ccf9cff57b7c23a702de2779e9bb81 @x0 @x1)))
    :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals @x0 @x1))
    :qid typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals))
  :named typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(154,9-154,24); use=Pulse.Lib.BoundedIntegers.fst(154,9-154,24)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (Pulse.Lib.BoundedIntegers.bounded_int_u64 @u0)
     (Pulse.Lib.BoundedIntegers.bounded_int (FStar.UInt64.t Dummy_value)))
    :pattern ((Pulse.Lib.BoundedIntegers.bounded_int_u64 @u0))
    :qid typing_Pulse.Lib.BoundedIntegers.bounded_int_u64))
  :named typing_Pulse.Lib.BoundedIntegers.bounded_int_u64))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(26,4-26,8); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.eqtype)
     (HasType (Pulse.Lib.BoundedIntegers.fits @x0) (Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d @x0)))
    :pattern ((Pulse.Lib.BoundedIntegers.fits @x0))
    :qid typing_Pulse.Lib.BoundedIntegers.fits))
  :named typing_Pulse.Lib.BoundedIntegers.fits))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,7-34,8); use=Pulse.Lib.BoundedIntegers.fst(34,7-34,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.eqtype)
     (HasType
      (Pulse.Lib.BoundedIntegers.op_Greater_Equals @x0)
      (Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23 @x0)))
    :pattern ((Pulse.Lib.BoundedIntegers.op_Greater_Equals @x0))
    :qid typing_Pulse.Lib.BoundedIntegers.op_Greater_Equals))
  :named typing_Pulse.Lib.BoundedIntegers.op_Greater_Equals))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(27,4-27,5); use=Pulse.Lib.BoundedIntegers.fst(27,4-27,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.eqtype)
     (HasType (Pulse.Lib.BoundedIntegers.v @x0) (Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75 @x0)))
    :pattern ((Pulse.Lib.BoundedIntegers.v @x0))
    :qid typing_Pulse.Lib.BoundedIntegers.v))
  :named typing_Pulse.Lib.BoundedIntegers.v))
; typing_Tm_abs_44b16d4735e6200d1cf27b608e00997a
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_44b16d4735e6200d1cf27b608e00997a Tm_arrow_2fdc2137400852f93fcdb769b77f9ee5)
  :named typing_Tm_abs_44b16d4735e6200d1cf27b608e00997a))
; typing_Tm_abs_4aa91020ce72bd570acb31346313c6c0
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_4aa91020ce72bd570acb31346313c6c0 Tm_arrow_68eefc62b5bdc09e827fe7e0afdc6bcc)
  :named typing_Tm_abs_4aa91020ce72bd570acb31346313c6c0))
; typing_Tm_abs_51e2db6b7e137f88896d6321b9c301bf
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,0-42,1); use=Pulse.Lib.BoundedIntegers.fst(25,0-42,1)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_51e2db6b7e137f88896d6321b9c301bf @x0)
     (Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23 @x0))
    :pattern ((Tm_abs_51e2db6b7e137f88896d6321b9c301bf @x0))
    :qid typing_Tm_abs_51e2db6b7e137f88896d6321b9c301bf))
  :named typing_Tm_abs_51e2db6b7e137f88896d6321b9c301bf))
; typing_Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf Tm_arrow_fa9ed240ab55f00ef735039549e1fe84)
  :named typing_Tm_abs_626e3b92b74592fc009d6ae3f3e20cdf))
; typing_Tm_abs_843839a7d86259598a366244963893fe
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_843839a7d86259598a366244963893fe Tm_arrow_cdf1b89be74402224e2ce9aab4ffb1b3)
  :named typing_Tm_abs_843839a7d86259598a366244963893fe))
; typing_Tm_abs_8c23190ba9f2e322babc848d32f6266a
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,0-42,1); use=Pulse.Lib.BoundedIntegers.fst(25,0-42,1)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_8c23190ba9f2e322babc848d32f6266a @x0)
     (Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d @x0))
    :pattern ((Tm_abs_8c23190ba9f2e322babc848d32f6266a @x0))
    :qid typing_Tm_abs_8c23190ba9f2e322babc848d32f6266a))
  :named typing_Tm_abs_8c23190ba9f2e322babc848d32f6266a))
; typing_Tm_abs_b264ffbb62cdda235d25000972d6bc9e
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_b264ffbb62cdda235d25000972d6bc9e Tm_ghost_arrow_907a75c0b80b0310256a775327765977)
  :named typing_Tm_abs_b264ffbb62cdda235d25000972d6bc9e))
; typing_Tm_abs_c84976b002170d25830a69b1d97ef42f
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,0-42,1); use=Pulse.Lib.BoundedIntegers.fst(25,0-42,1)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_c84976b002170d25830a69b1d97ef42f @x0)
     (Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75 @x0))
    :pattern ((Tm_abs_c84976b002170d25830a69b1d97ef42f @x0))
    :qid typing_Tm_abs_c84976b002170d25830a69b1d97ef42f))
  :named typing_Tm_abs_c84976b002170d25830a69b1d97ef42f))
; typing_Tm_abs_f2a65e8cf9ecc4d3f5f3a04d83153a4b
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u64; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_f2a65e8cf9ecc4d3f5f3a04d83153a4b Tm_arrow_3a9c22ddc54716caa0276c05e792d97e)
  :named typing_Tm_abs_f2a65e8cf9ecc4d3f5f3a04d83153a4b))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)








; Encoding query formula : (forall (x: FStar.UInt64.t).
;     Pulse.Lib.BoundedIntegers.v x >= 0 /\
;     Pulse.Lib.BoundedIntegers.v x <=
;     Pulse.Lib.BoundedIntegers.v (0xffffffffffffffffuL <: FStar.UInt64.t)) /\
; (forall (x: Prims.nat).
;     x <= Pulse.Lib.BoundedIntegers.v (0xffffffffffffffffuL <: FStar.UInt64.t) ==>
;     Pulse.Lib.BoundedIntegers.fits x)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bounded_unsigned_u64’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Pulse.Lib.BoundedIntegers.fst(70,21-73,3); use=Pulse.Lib.BoundedIntegers.fst(174,15-174,17)
   (and
    ;; def=Pulse.Lib.BoundedIntegers.fst(71,4-71,73); use=Pulse.Lib.BoundedIntegers.fst(174,15-174,17)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 (FStar.UInt64.t Dummy_value))
       ;; def=Pulse.Lib.BoundedIntegers.fst(71,19-71,72); use=Pulse.Lib.BoundedIntegers.fst(174,15-174,17)
       (and
        ;; def=Pulse.Lib.BoundedIntegers.fst(71,19-71,27); use=Pulse.Lib.BoundedIntegers.fst(174,15-174,17)
        (or
         label_1
         ;; def=Pulse.Lib.BoundedIntegers.fst(71,19-71,27); use=Pulse.Lib.BoundedIntegers.fst(174,15-174,17)
         (BoxBool_proj_0
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
             (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.v@tok (FStar.UInt64.t Dummy_value))
              (Pulse.Lib.BoundedIntegers.bounded_int_u64 Dummy_value))
             @x0))
           (BoxInt 0))))
        ;; def=Pulse.Lib.BoundedIntegers.fst(71,53-71,71); use=Pulse.Lib.BoundedIntegers.fst(174,15-174,17)
        (or
         label_2
         ;; def=Pulse.Lib.BoundedIntegers.fst(71,53-71,71); use=Pulse.Lib.BoundedIntegers.fst(174,15-174,17)
         (BoxBool_proj_0
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
             (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.v@tok (FStar.UInt64.t Dummy_value))
              (Pulse.Lib.BoundedIntegers.bounded_int_u64 Dummy_value))
             @x0))
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.Lib.BoundedIntegers.v@tok (FStar.UInt64.t Dummy_value))
             (Pulse.Lib.BoundedIntegers.bounded_int_u64 Dummy_value))
            (FStar.UInt64.uint_to_t (BoxInt 18446744073709551615))))))))
      :qid @query))
    ;; def=Pulse.Lib.BoundedIntegers.fst(72,4-72,52); use=Pulse.Lib.BoundedIntegers.fst(174,15-174,17)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.nat)
        ;; def=Pulse.Lib.BoundedIntegers.fst(72,21-72,37); use=Pulse.Lib.BoundedIntegers.fst(174,15-174,17)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
            (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
           @x0)
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.Lib.BoundedIntegers.v@tok (FStar.UInt64.t Dummy_value))
            (Pulse.Lib.BoundedIntegers.bounded_int_u64 Dummy_value))
           (FStar.UInt64.uint_to_t (BoxInt 18446744073709551615))))))
       ;; def=Pulse.Lib.BoundedIntegers.fst(72,42-72,51); use=Pulse.Lib.BoundedIntegers.fst(174,15-174,17)
       (or
        label_3
        ;; def=Pulse.Lib.BoundedIntegers.fst(72,42-72,51); use=Pulse.Lib.BoundedIntegers.fst(174,15-174,17)
        (Valid
         ;; def=Pulse.Lib.BoundedIntegers.fst(72,42-72,51); use=Pulse.Lib.BoundedIntegers.fst(174,15-174,17)
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.Lib.BoundedIntegers.fits@tok (FStar.UInt64.t Dummy_value))
           (Pulse.Lib.BoundedIntegers.bounded_int_u64 Dummy_value))
          @x0))))
      :qid @query.1))))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.BoundedIntegers.bounded_unsigned_u64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt32.add (Term Term) Term)
(declare-fun FStar.UInt32.div (Term Term) Term)
(declare-fun FStar.UInt32.gt (Term Term) Term)
(declare-fun FStar.UInt32.gte (Term Term) Term)
(declare-fun FStar.UInt32.lt (Term Term) Term)
(declare-fun FStar.UInt32.lte (Term Term) Term)
(declare-fun FStar.UInt32.rem (Term Term) Term)
(declare-fun FStar.UInt32.sub (Term Term) Term)
(declare-fun FStar.UInt32.t (Dummy_sort) Term)
(declare-fun FStar.UInt32.uint_to_t (Term) Term)
(declare-fun FStar.UInt32.uint_to_t@tok () Term)
(declare-fun FStar.UInt32.v (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less (Term Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus (Term Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.bounded_int_u32 (Dummy_sort) Term)
(declare-fun Pulse.Lib.BoundedIntegers.ok (Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Less (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Less@tok () Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Plus (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Plus@tok () Term)
(declare-fun Tm_abs_18fb7ca5feda527746052adcf35f4c83 () Term)
(declare-fun Tm_abs_1c7dd7ff1cd5bfcd98bb39f7b99a094e (Term) Term)
(declare-fun Tm_abs_21dc0ff3e1f2b842fd5e44a0b0989cce () Term)
(declare-fun Tm_abs_2aecfa5f30bde31a1c2257bff1e58e7b () Term)
(declare-fun Tm_abs_4fb2551b2b90b37473485403c65b515b () Term)
(declare-fun Tm_abs_5cc87307b197f7e721a12f5164164fea () Term)
(declare-fun Tm_abs_640ea0d2a5785c2bf69170bf394ad9c4 () Term)
(declare-fun Tm_abs_6fb9339249bc93d04cc2b2d2f6d946ce () Term)
(declare-fun Tm_abs_757eafe9aa6a11d2e0328324af9b4e1d () Term)
(declare-fun Tm_abs_769403ada3dfd67c4aa2a4406ca5ba07 (Term) Term)
(declare-fun Tm_abs_be325ca82c39d2e41881281c1e1eafc5 () Term)
(declare-fun Tm_abs_d42937132b33980d22e6ed22825e138d () Term)
; x: t -> y: t -> Pure t
(declare-fun Tm_arrow_093de7c293ee5a05570180ca7a7a6f80 (Term Term) Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> Pure t
(declare-fun Tm_arrow_0be56538dc85bb93851f4f57fa5c172d (Term) Term)
; y: t -> b: bool{b = (projectee.v x < projectee.v y)}
(declare-fun Tm_arrow_1630ce7c82c7e964616be7791c7347f0 (Term Term Term) Term)
; x: t -> y: t -> b: bool{b = (projectee.v x < projectee.v y)}
(declare-fun Tm_arrow_272cf3458a2ecaea7b8637d2039de954 (Term Term) Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> Pure t
(declare-fun Tm_arrow_34fd7178302fb6100f4f714e78168087 () Term)
; x: UInt32.t -> y: UInt32.t -> b: bool{b = (UInt32.v x >= UInt32.v y)}
(declare-fun Tm_arrow_389c8ece049d4bb71454bfddd2433135 () Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> b: bool{b = (projectee.v x < projectee.v y)}
(declare-fun Tm_arrow_38c54e6d1829eebcff3dfa878a4a2533 () Term)
; x: FStar.UInt.uint_t 32 -> Prims.Pure t
(declare-fun Tm_arrow_3d414099f2a2b7ef3e11b1fc75a28674 () Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> b: bool{b = (projectee.v x < projectee.v y)}
(declare-fun Tm_arrow_3e10e4ddef9971d2aa4251c487982982 (Term) Term)
; y: t -> Pure t
(declare-fun Tm_arrow_3fb3dfb0cae0f131b8aadb329c3f169e (Term Term Term) Term)
; _: int -> _: int -> int
(declare-fun Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 () Term)
; x: t -> y: t -> b: bool{b = (projectee.v x < projectee.v y)}
(declare-fun Tm_arrow_875308b5e332f4386a9c40d647298f62 (Term Term) Term)
; x: t -> y: t -> Pure t
(declare-fun Tm_arrow_b3a76383b0923df3d1609f5126a717ee (Term Term) Term)
; x: UInt32.t -> y: UInt32.t -> b: bool{b = (UInt32.v x < UInt32.v y)}
(declare-fun Tm_arrow_c8dfe6e8a32ac81b0fba0339610aaa9c () Term)
; x: UInt32.t -> y: UInt32.t -> b: bool{b = (UInt32.v x <= UInt32.v y)}
(declare-fun Tm_arrow_d68379b063bbed7a67ae25dc6b892929 () Term)
; x: UInt32.t -> y: UInt32.t -> b: bool{b = (UInt32.v x > UInt32.v y)}
(declare-fun Tm_arrow_dd6395bd5ebbe4daa4c5ce294d1416d3 () Term)
; x: UInt32.t -> Prims.GTot int
(declare-fun Tm_ghost_arrow_755c79c2bc580d8b4fb5156ea583813e () Term)
(declare-fun Tm_refine_0941c9ff95557f2d53bc8f8179ab793e () Term)
(declare-fun Tm_refine_0ea1fba779ad5718e28476faeef94d56 (Term) Term)
(declare-fun Tm_refine_19ac6a052799e5086e9c3eb3a21d54a5 (Term Term) Term)
(declare-fun Tm_refine_2693e470a9e23616ff1c5a0477e10d53 (Term Term Term Term) Term)
(declare-fun Tm_refine_28e5d77c35246ad212e6fb92f41e7e86 (Term Term) Term)
(declare-fun Tm_refine_59a74c6141c6f79a74cdb20fd03ba8ef (Term Term) Term)
(declare-fun Tm_refine_5dfd9970765c73a63d7d40e8c4db182d (Term Term) Term)
(declare-fun Tm_refine_709aff84c75b0fff77dcbf3b529649dd (Term Term) Term)
(declare-fun Tm_refine_74d1ae07763cf2ce5f26906c9df0d2cc (Term Term) Term)
(declare-fun Tm_refine_7a16d75db7a0d6a0342f83cfb654e34e (Term Term) Term)
(declare-fun Tm_refine_aa4b3d268075d84252df525db1f85524 (Term Term) Term)
(declare-fun Tm_refine_f86bdd4d456110fdcf6781fb51c8fc5c (Term Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.UInt32.uint_to_t@tok))
  :named @kick_partial_app_2e59d1382981ceb34fb76eaf9c6cce21))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.safe_add; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.op_Plus@tok))
  :named @kick_partial_app_7f52d16b156e1099f0ddad379927cded))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.op_Less@tok))
  :named @kick_partial_app_c0d101d9becf3a852a419ea2b84ace5d))
; interpretation_Tm_arrow_3d414099f2a2b7ef3e11b1fc75a28674
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,17-57,35); use=FStar.UInt32.fsti(57,17-57,35)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_3d414099f2a2b7ef3e11b1fc75a28674)
     (and
      ;; def=FStar.UInt32.fsti(57,17-57,35); use=FStar.UInt32.fsti(57,17-57,35)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.UInt.uint_t (BoxInt 32)))
         (HasType (ApplyTT @x0 @x1) (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.UInt32_interpretation_Tm_arrow_3d414099f2a2b7ef3e11b1fc75a28674.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_3d414099f2a2b7ef3e11b1fc75a28674))
    :qid FStar.UInt32_interpretation_Tm_arrow_3d414099f2a2b7ef3e11b1fc75a28674))
  :named FStar.UInt32_interpretation_Tm_arrow_3d414099f2a2b7ef3e11b1fc75a28674))
; interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623)
     (and
      ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.int))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623.1))
      (IsTotFun @x0)
      ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
    :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
  :named Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
; interpretation_Tm_arrow_093de7c293ee5a05570180ca7a7a6f80
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_093de7c293ee5a05570180ca7a7a6f80 @x1 @x2))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(29,44-29,60)
          (Valid
           ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(29,44-29,60)
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok @x1)
             @x2)
            (Prims.op_Addition
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x1)
               @x2)
              @x3)
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x1)
               @x2)
              @x4))))
          (HasType @x3 @x1)
          (HasType @x4 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (Tm_refine_2693e470a9e23616ff1c5a0477e10d53 @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_093de7c293ee5a05570180ca7a7a6f80.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_093de7c293ee5a05570180ca7a7a6f80.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_093de7c293ee5a05570180ca7a7a6f80 @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_093de7c293ee5a05570180ca7a7a6f80))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_093de7c293ee5a05570180ca7a7a6f80))
; interpretation_Tm_arrow_0be56538dc85bb93851f4f57fa5c172d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-29,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0be56538dc85bb93851f4f57fa5c172d @x1))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-29,7)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Pulse.Lib.BoundedIntegers.bounded_int @x1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_b3a76383b0923df3d1609f5126a717ee @x1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_0be56538dc85bb93851f4f57fa5c172d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0be56538dc85bb93851f4f57fa5c172d @x1)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_0be56538dc85bb93851f4f57fa5c172d))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_0be56538dc85bb93851f4f57fa5c172d))
; interpretation_Tm_arrow_1630ce7c82c7e964616be7791c7347f0
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1630ce7c82c7e964616be7791c7347f0 @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,7)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_f86bdd4d456110fdcf6781fb51c8fc5c @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_1630ce7c82c7e964616be7791c7347f0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1630ce7c82c7e964616be7791c7347f0 @x1 @x2 @x3)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_1630ce7c82c7e964616be7791c7347f0))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_1630ce7c82c7e964616be7791c7347f0))
; interpretation_Tm_arrow_272cf3458a2ecaea7b8637d2039de954
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_272cf3458a2ecaea7b8637d2039de954 @x1 @x2))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,52)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (Tm_refine_f86bdd4d456110fdcf6781fb51c8fc5c @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_272cf3458a2ecaea7b8637d2039de954.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,52)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_272cf3458a2ecaea7b8637d2039de954.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_272cf3458a2ecaea7b8637d2039de954 @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_272cf3458a2ecaea7b8637d2039de954))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_272cf3458a2ecaea7b8637d2039de954))
; interpretation_Tm_arrow_34fd7178302fb6100f4f714e78168087
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,27); use=Pulse.Lib.BoundedIntegers.fst(25,19-29,7)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_34fd7178302fb6100f4f714e78168087)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,27); use=Pulse.Lib.BoundedIntegers.fst(25,19-29,7)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_0be56538dc85bb93851f4f57fa5c172d @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_34fd7178302fb6100f4f714e78168087.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_34fd7178302fb6100f4f714e78168087))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_34fd7178302fb6100f4f714e78168087))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_34fd7178302fb6100f4f714e78168087))
; interpretation_Tm_arrow_389c8ece049d4bb71454bfddd2433135
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=FStar.UInt32.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_389c8ece049d4bb71454bfddd2433135)
     (and
      ;; def=FStar.UInt32.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (FStar.UInt32.t Dummy_value)) (HasType @x2 (FStar.UInt32.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_59a74c6141c6f79a74cdb20fd03ba8ef @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_389c8ece049d4bb71454bfddd2433135.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt32.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.UInt32.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_389c8ece049d4bb71454bfddd2433135.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_389c8ece049d4bb71454bfddd2433135))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_389c8ece049d4bb71454bfddd2433135))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_389c8ece049d4bb71454bfddd2433135))
; interpretation_Tm_arrow_38c54e6d1829eebcff3dfa878a4a2533
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,7)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_38c54e6d1829eebcff3dfa878a4a2533)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,7)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_3e10e4ddef9971d2aa4251c487982982 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_38c54e6d1829eebcff3dfa878a4a2533.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_38c54e6d1829eebcff3dfa878a4a2533))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_38c54e6d1829eebcff3dfa878a4a2533))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_38c54e6d1829eebcff3dfa878a4a2533))
; interpretation_Tm_arrow_3e10e4ddef9971d2aa4251c487982982
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3e10e4ddef9971d2aa4251c487982982 @x1))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,7)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Pulse.Lib.BoundedIntegers.bounded_int @x1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_875308b5e332f4386a9c40d647298f62 @x1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_3e10e4ddef9971d2aa4251c487982982.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3e10e4ddef9971d2aa4251c487982982 @x1)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_3e10e4ddef9971d2aa4251c487982982))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_3e10e4ddef9971d2aa4251c487982982))
; interpretation_Tm_arrow_3fb3dfb0cae0f131b8aadb329c3f169e
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3fb3dfb0cae0f131b8aadb329c3f169e @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
      (forall ((@x4 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(29,6-29,7)
          (Valid
           ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(29,6-29,7)
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok @x1)
             @x2)
            (Prims.op_Addition
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x1)
               @x2)
              @x3)
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x1)
               @x2)
              @x4))))
          (HasType @x4 @x1))
         (HasType (ApplyTT @x0 @x4) (Tm_refine_2693e470a9e23616ff1c5a0477e10d53 @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_3fb3dfb0cae0f131b8aadb329c3f169e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3fb3dfb0cae0f131b8aadb329c3f169e @x1 @x2 @x3)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_3fb3dfb0cae0f131b8aadb329c3f169e))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_3fb3dfb0cae0f131b8aadb329c3f169e))
; interpretation_Tm_arrow_875308b5e332f4386a9c40d647298f62
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_875308b5e332f4386a9c40d647298f62 @x1 @x2))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,7)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_1630ce7c82c7e964616be7791c7347f0 @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_875308b5e332f4386a9c40d647298f62.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_875308b5e332f4386a9c40d647298f62 @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_875308b5e332f4386a9c40d647298f62))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_875308b5e332f4386a9c40d647298f62))
; interpretation_Tm_arrow_b3a76383b0923df3d1609f5126a717ee
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b3a76383b0923df3d1609f5126a717ee @x1 @x2))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_3fb3dfb0cae0f131b8aadb329c3f169e @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b3a76383b0923df3d1609f5126a717ee.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b3a76383b0923df3d1609f5126a717ee @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b3a76383b0923df3d1609f5126a717ee))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b3a76383b0923df3d1609f5126a717ee))
; interpretation_Tm_arrow_c8dfe6e8a32ac81b0fba0339610aaa9c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=FStar.UInt32.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_c8dfe6e8a32ac81b0fba0339610aaa9c)
     (and
      ;; def=FStar.UInt32.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (FStar.UInt32.t Dummy_value)) (HasType @x2 (FStar.UInt32.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_5dfd9970765c73a63d7d40e8c4db182d @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_c8dfe6e8a32ac81b0fba0339610aaa9c.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt32.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.UInt32.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_c8dfe6e8a32ac81b0fba0339610aaa9c.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_c8dfe6e8a32ac81b0fba0339610aaa9c))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_c8dfe6e8a32ac81b0fba0339610aaa9c))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_c8dfe6e8a32ac81b0fba0339610aaa9c))
; interpretation_Tm_arrow_d68379b063bbed7a67ae25dc6b892929
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=FStar.UInt32.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_d68379b063bbed7a67ae25dc6b892929)
     (and
      ;; def=FStar.UInt32.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (FStar.UInt32.t Dummy_value)) (HasType @x2 (FStar.UInt32.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_7a16d75db7a0d6a0342f83cfb654e34e @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_d68379b063bbed7a67ae25dc6b892929.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt32.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.UInt32.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_d68379b063bbed7a67ae25dc6b892929.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_d68379b063bbed7a67ae25dc6b892929))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_d68379b063bbed7a67ae25dc6b892929))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_d68379b063bbed7a67ae25dc6b892929))
; interpretation_Tm_arrow_dd6395bd5ebbe4daa4c5ce294d1416d3
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=FStar.UInt32.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_dd6395bd5ebbe4daa4c5ce294d1416d3)
     (and
      ;; def=FStar.UInt32.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (FStar.UInt32.t Dummy_value)) (HasType @x2 (FStar.UInt32.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_28e5d77c35246ad212e6fb92f41e7e86 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_dd6395bd5ebbe4daa4c5ce294d1416d3.1))
      (IsTotFun @x0)
      ;; def=FStar.UInt32.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.UInt32.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_dd6395bd5ebbe4daa4c5ce294d1416d3.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_dd6395bd5ebbe4daa4c5ce294d1416d3))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_dd6395bd5ebbe4daa4c5ce294d1416d3))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_dd6395bd5ebbe4daa4c5ce294d1416d3))
; interpretation_Tm_ghost_arrow_755c79c2bc580d8b4fb5156ea583813e
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=FStar.UInt32.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_ghost_arrow_755c79c2bc580d8b4fb5156ea583813e)
     ;; def=FStar.UInt32.fsti(51,9-51,10); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
     (forall ((@x1 Term))
      (! (implies (HasType @x1 (FStar.UInt32.t Dummy_value)) (HasType (ApplyTT @x0 @x1) Prims.int))
       :pattern ((ApplyTT @x0 @x1))
       :qid
        Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_755c79c2bc580d8b4fb5156ea583813e.1)))
    :pattern ((HasTypeZ @x0 Tm_ghost_arrow_755c79c2bc580d8b4fb5156ea583813e))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_755c79c2bc580d8b4fb5156ea583813e))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_755c79c2bc580d8b4fb5156ea583813e))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt32.t @u0)))
    :pattern ((FStar.UInt32.t @u0))
    :qid constructor_distinct_FStar.UInt32.t))
  :named constructor_distinct_FStar.UInt32.t))
; Equation for FStar.UInt32.gt
;;; Fact-ids: Name FStar.UInt32.gt; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(240,4-240,6); use=FStar.UInt32.fsti(240,4-240,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt32.gt @x0 @x1)
     (FStar.UInt.gt (BoxInt 32) (FStar.UInt32.v @x0) (FStar.UInt32.v @x1)))
    :pattern ((FStar.UInt32.gt @x0 @x1))
    :qid equation_FStar.UInt32.gt))
  :named equation_FStar.UInt32.gt))
; Equation for FStar.UInt32.gte
;;; Fact-ids: Name FStar.UInt32.gte; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(243,4-243,7); use=FStar.UInt32.fsti(243,4-243,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt32.gte @x0 @x1)
     (FStar.UInt.gte (BoxInt 32) (FStar.UInt32.v @x0) (FStar.UInt32.v @x1)))
    :pattern ((FStar.UInt32.gte @x0 @x1))
    :qid equation_FStar.UInt32.gte))
  :named equation_FStar.UInt32.gte))
; Equation for FStar.UInt32.lt
;;; Fact-ids: Name FStar.UInt32.lt; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(246,4-246,6); use=FStar.UInt32.fsti(246,4-246,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt32.lt @x0 @x1)
     (FStar.UInt.lt (BoxInt 32) (FStar.UInt32.v @x0) (FStar.UInt32.v @x1)))
    :pattern ((FStar.UInt32.lt @x0 @x1))
    :qid equation_FStar.UInt32.lt))
  :named equation_FStar.UInt32.lt))
; Equation for FStar.UInt32.lte
;;; Fact-ids: Name FStar.UInt32.lte; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(249,4-249,7); use=FStar.UInt32.fsti(249,4-249,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt32.lte @x0 @x1)
     (FStar.UInt.lte (BoxInt 32) (FStar.UInt32.v @x0) (FStar.UInt32.v @x1)))
    :pattern ((FStar.UInt32.lte @x0 @x1))
    :qid equation_FStar.UInt32.lte))
  :named equation_FStar.UInt32.lte))
; Equation for Pulse.Lib.BoundedIntegers.bounded_int_u32
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(130,9-130,24); use=Pulse.Lib.BoundedIntegers.fst(130,9-130,24)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.BoundedIntegers.fst(130,9-130,24); use=Pulse.Lib.BoundedIntegers.fst(130,9-130,24)
     (Pulse.Lib.BoundedIntegers.bounded_int_u32 @u0)
     (Pulse.Lib.BoundedIntegers.Mkbounded_int
      (FStar.UInt32.t Dummy_value)
      Tm_abs_2aecfa5f30bde31a1c2257bff1e58e7b
      Tm_abs_640ea0d2a5785c2bf69170bf394ad9c4
      FStar.UInt32.uint_to_t@tok
      Tm_abs_5cc87307b197f7e721a12f5164164fea
      Tm_abs_18fb7ca5feda527746052adcf35f4c83
      Tm_abs_6fb9339249bc93d04cc2b2d2f6d946ce
      Tm_abs_21dc0ff3e1f2b842fd5e44a0b0989cce
      Tm_abs_4fb2551b2b90b37473485403c65b515b
      Tm_abs_be325ca82c39d2e41881281c1e1eafc5
      Tm_abs_d42937132b33980d22e6ed22825e138d
      Tm_abs_757eafe9aa6a11d2e0328324af9b4e1d
      Tm_unit))
    :pattern
     (;; def=Pulse.Lib.BoundedIntegers.fst(130,9-130,24); use=Pulse.Lib.BoundedIntegers.fst(130,9-130,24)
      (Pulse.Lib.BoundedIntegers.bounded_int_u32 @u0))
    :qid equation_Pulse.Lib.BoundedIntegers.bounded_int_u32))
  :named equation_Pulse.Lib.BoundedIntegers.bounded_int_u32))
; Equation for Pulse.Lib.BoundedIntegers.ok
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.ok; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(115,4-115,6); use=Pulse.Lib.BoundedIntegers.fst(115,4-115,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.ok @x0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok @x0) @x1)
      (ApplyTT
       (ApplyTT @x2 (ApplyTT (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.v@tok @x0) @x1) @x3))
       (ApplyTT (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.v@tok @x0) @x1) @x4))))
    :pattern ((Pulse.Lib.BoundedIntegers.ok @x0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.BoundedIntegers.ok))
  :named equation_Pulse.Lib.BoundedIntegers.ok))
; Equation for Pulse.Lib.BoundedIntegers.op_Less
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,6-31,7); use=Pulse.Lib.BoundedIntegers.fst(31,6-31,7)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.BoundedIntegers.op_Less @x0) (Tm_abs_769403ada3dfd67c4aa2a4406ca5ba07 @x0))
    :pattern ((Pulse.Lib.BoundedIntegers.op_Less @x0))
    :qid equation_Pulse.Lib.BoundedIntegers.op_Less))
  :named equation_Pulse.Lib.BoundedIntegers.op_Less))
; Equation for Pulse.Lib.BoundedIntegers.op_Plus
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(29,6-29,7); use=Pulse.Lib.BoundedIntegers.fst(29,6-29,7)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.BoundedIntegers.op_Plus @x0) (Tm_abs_1c7dd7ff1cd5bfcd98bb39f7b99a094e @x0))
    :pattern ((Pulse.Lib.BoundedIntegers.op_Plus @x0))
    :qid equation_Pulse.Lib.BoundedIntegers.op_Plus))
  :named equation_Pulse.Lib.BoundedIntegers.op_Plus))
; function token typing
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,4-57,13); use=FStar.UInt32.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.UInt32.uint_to_t@tok Tm_arrow_3d414099f2a2b7ef3e11b1fc75a28674))
     ;; def=FStar.UInt32.fsti(57,4-57,13); use=FStar.UInt32.fsti(57,4-57,13)
     (forall ((@x1 Term))
      (! (= (ApplyTT FStar.UInt32.uint_to_t@tok @x1) (FStar.UInt32.uint_to_t @x1))
       :pattern ((FStar.UInt32.uint_to_t @x1))
       :qid function_token_typing_FStar.UInt32.uint_to_t.1)))
    :pattern ((ApplyTT @x0 FStar.UInt32.uint_to_t@tok))
    :qid function_token_typing_FStar.UInt32.uint_to_t))
  :named function_token_typing_FStar.UInt32.uint_to_t))
; function token typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,6-31,7); use=Pulse.Lib.BoundedIntegers.fst(31,6-31,7)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType Pulse.Lib.BoundedIntegers.op_Less@tok Tm_arrow_38c54e6d1829eebcff3dfa878a4a2533))
     ;; def=Pulse.Lib.BoundedIntegers.fst(31,6-31,7); use=Pulse.Lib.BoundedIntegers.fst(31,6-31,7)
     (forall ((@x1 Term))
      (! (=
        (ApplyTT Pulse.Lib.BoundedIntegers.op_Less@tok @x1)
        (Pulse.Lib.BoundedIntegers.op_Less @x1))
       :pattern ((Pulse.Lib.BoundedIntegers.op_Less @x1))
       :qid function_token_typing_Pulse.Lib.BoundedIntegers.op_Less.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.BoundedIntegers.op_Less@tok))
    :qid function_token_typing_Pulse.Lib.BoundedIntegers.op_Less))
  :named function_token_typing_Pulse.Lib.BoundedIntegers.op_Less))
; function token typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(29,6-29,7); use=Pulse.Lib.BoundedIntegers.fst(29,6-29,7)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType Pulse.Lib.BoundedIntegers.op_Plus@tok Tm_arrow_34fd7178302fb6100f4f714e78168087))
     ;; def=Pulse.Lib.BoundedIntegers.fst(29,6-29,7); use=Pulse.Lib.BoundedIntegers.fst(29,6-29,7)
     (forall ((@x1 Term))
      (! (=
        (ApplyTT Pulse.Lib.BoundedIntegers.op_Plus@tok @x1)
        (Pulse.Lib.BoundedIntegers.op_Plus @x1))
       :pattern ((Pulse.Lib.BoundedIntegers.op_Plus @x1))
       :qid function_token_typing_Pulse.Lib.BoundedIntegers.op_Plus.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.BoundedIntegers.op_Plus@tok))
    :qid function_token_typing_Pulse.Lib.BoundedIntegers.op_Plus))
  :named function_token_typing_Pulse.Lib.BoundedIntegers.op_Plus))
; haseq for Tm_refine_0941c9ff95557f2d53bc8f8179ab793e
;;; Fact-ids: Name FStar.UInt32.div; Namespace FStar.UInt32
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0941c9ff95557f2d53bc8f8179ab793e))
   (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
  :named haseqTm_refine_0941c9ff95557f2d53bc8f8179ab793e))
; haseq for Tm_refine_0ea1fba779ad5718e28476faeef94d56
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0))))
    :qid haseqTm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named haseqTm_refine_0ea1fba779ad5718e28476faeef94d56))
; haseq for Tm_refine_19ac6a052799e5086e9c3eb3a21d54a5
;;; Fact-ids: Name FStar.UInt32.rem; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(176,37-176,38); use=FStar.UInt32.fsti(176,37-176,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_19ac6a052799e5086e9c3eb3a21d54a5 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_19ac6a052799e5086e9c3eb3a21d54a5 @x0 @x1))))
    :qid haseqTm_refine_19ac6a052799e5086e9c3eb3a21d54a5))
  :named haseqTm_refine_19ac6a052799e5086e9c3eb3a21d54a5))
; haseq for Tm_refine_2693e470a9e23616ff1c5a0477e10d53
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2693e470a9e23616ff1c5a0477e10d53 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero @x0)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_2693e470a9e23616ff1c5a0477e10d53 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2693e470a9e23616ff1c5a0477e10d53))
  :named haseqTm_refine_2693e470a9e23616ff1c5a0477e10d53))
; haseq for Tm_refine_28e5d77c35246ad212e6fb92f41e7e86
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_28e5d77c35246ad212e6fb92f41e7e86 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_28e5d77c35246ad212e6fb92f41e7e86 @x0 @x1))))
    :qid haseqTm_refine_28e5d77c35246ad212e6fb92f41e7e86))
  :named haseqTm_refine_28e5d77c35246ad212e6fb92f41e7e86))
; haseq for Tm_refine_59a74c6141c6f79a74cdb20fd03ba8ef
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_59a74c6141c6f79a74cdb20fd03ba8ef @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_59a74c6141c6f79a74cdb20fd03ba8ef @x0 @x1))))
    :qid haseqTm_refine_59a74c6141c6f79a74cdb20fd03ba8ef))
  :named haseqTm_refine_59a74c6141c6f79a74cdb20fd03ba8ef))
; haseq for Tm_refine_5dfd9970765c73a63d7d40e8c4db182d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5dfd9970765c73a63d7d40e8c4db182d @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5dfd9970765c73a63d7d40e8c4db182d @x0 @x1))))
    :qid haseqTm_refine_5dfd9970765c73a63d7d40e8c4db182d))
  :named haseqTm_refine_5dfd9970765c73a63d7d40e8c4db182d))
; haseq for Tm_refine_709aff84c75b0fff77dcbf3b529649dd
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,27-87,28); use=FStar.UInt32.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1))))
    :qid haseqTm_refine_709aff84c75b0fff77dcbf3b529649dd))
  :named haseqTm_refine_709aff84c75b0fff77dcbf3b529649dd))
; haseq for Tm_refine_74d1ae07763cf2ce5f26906c9df0d2cc
;;; Fact-ids: Name FStar.UInt32.div; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(167,37-167,38); use=FStar.UInt32.fsti(167,37-167,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_74d1ae07763cf2ce5f26906c9df0d2cc @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_74d1ae07763cf2ce5f26906c9df0d2cc @x0 @x1))))
    :qid haseqTm_refine_74d1ae07763cf2ce5f26906c9df0d2cc))
  :named haseqTm_refine_74d1ae07763cf2ce5f26906c9df0d2cc))
; haseq for Tm_refine_7a16d75db7a0d6a0342f83cfb654e34e
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7a16d75db7a0d6a0342f83cfb654e34e @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7a16d75db7a0d6a0342f83cfb654e34e @x0 @x1))))
    :qid haseqTm_refine_7a16d75db7a0d6a0342f83cfb654e34e))
  :named haseqTm_refine_7a16d75db7a0d6a0342f83cfb654e34e))
; haseq for Tm_refine_aa4b3d268075d84252df525db1f85524
;;; Fact-ids: Name FStar.UInt32.sub; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(115,27-115,28); use=FStar.UInt32.fsti(115,27-115,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1))))
    :qid haseqTm_refine_aa4b3d268075d84252df525db1f85524))
  :named haseqTm_refine_aa4b3d268075d84252df525db1f85524))
; haseq for Tm_refine_f86bdd4d456110fdcf6781fb51c8fc5c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(31,27-31,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f86bdd4d456110fdcf6781fb51c8fc5c @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f86bdd4d456110fdcf6781fb51c8fc5c @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f86bdd4d456110fdcf6781fb51c8fc5c))
  :named haseqTm_refine_f86bdd4d456110fdcf6781fb51c8fc5c))
; interpretation_Tm_abs_18fb7ca5feda527746052adcf35f4c83
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(135,24-135,44); use=Pulse.Lib.BoundedIntegers.fst(135,24-135,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_18fb7ca5feda527746052adcf35f4c83 @x0) @x1)
     (FStar.UInt32.sub @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_18fb7ca5feda527746052adcf35f4c83 @x0) @x1))
    :qid interpretation_Tm_abs_18fb7ca5feda527746052adcf35f4c83))
  :named interpretation_Tm_abs_18fb7ca5feda527746052adcf35f4c83))
; interpretation_Tm_abs_1c7dd7ff1cd5bfcd98bb39f7b99a094e
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,0-42,1); use=Pulse.Lib.BoundedIntegers.fst(25,0-42,1)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_1c7dd7ff1cd5bfcd98bb39f7b99a094e @x1) @x0)
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus @x1 @x0))
    :pattern ((ApplyTT (Tm_abs_1c7dd7ff1cd5bfcd98bb39f7b99a094e @x1) @x0))
    :qid interpretation_Tm_abs_1c7dd7ff1cd5bfcd98bb39f7b99a094e))
  :named interpretation_Tm_abs_1c7dd7ff1cd5bfcd98bb39f7b99a094e))
; interpretation_Tm_abs_21dc0ff3e1f2b842fd5e44a0b0989cce
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(137,38-137,45); use=Pulse.Lib.BoundedIntegers.fst(137,38-137,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_21dc0ff3e1f2b842fd5e44a0b0989cce @x0) @x1)
     (FStar.UInt32.lte @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_21dc0ff3e1f2b842fd5e44a0b0989cce @x0) @x1))
    :qid interpretation_Tm_abs_21dc0ff3e1f2b842fd5e44a0b0989cce))
  :named interpretation_Tm_abs_21dc0ff3e1f2b842fd5e44a0b0989cce))
; interpretation_Tm_abs_2aecfa5f30bde31a1c2257bff1e58e7b
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(131,21-131,45); use=Pulse.Lib.BoundedIntegers.fst(131,21-131,45)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_2aecfa5f30bde31a1c2257bff1e58e7b @x0)
     (Prims.l_and
      (Prims.b2t
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
          (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
         (BoxInt 0))
        @x0))
      (Prims.b2t
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.Lib.BoundedIntegers.op_Less@tok Prims.int)
          (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
         @x0)
        (BoxInt 4294967296)))))
    :pattern ((ApplyTT Tm_abs_2aecfa5f30bde31a1c2257bff1e58e7b @x0))
    :qid interpretation_Tm_abs_2aecfa5f30bde31a1c2257bff1e58e7b))
  :named interpretation_Tm_abs_2aecfa5f30bde31a1c2257bff1e58e7b))
; interpretation_Tm_abs_4fb2551b2b90b37473485403c65b515b
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(138,37-138,43); use=Pulse.Lib.BoundedIntegers.fst(138,37-138,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_4fb2551b2b90b37473485403c65b515b @x0) @x1)
     (FStar.UInt32.gt @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_4fb2551b2b90b37473485403c65b515b @x0) @x1))
    :qid interpretation_Tm_abs_4fb2551b2b90b37473485403c65b515b))
  :named interpretation_Tm_abs_4fb2551b2b90b37473485403c65b515b))
; interpretation_Tm_abs_5cc87307b197f7e721a12f5164164fea
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(134,24-134,44); use=Pulse.Lib.BoundedIntegers.fst(134,24-134,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_5cc87307b197f7e721a12f5164164fea @x0) @x1)
     (FStar.UInt32.add @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_5cc87307b197f7e721a12f5164164fea @x0) @x1))
    :qid interpretation_Tm_abs_5cc87307b197f7e721a12f5164164fea))
  :named interpretation_Tm_abs_5cc87307b197f7e721a12f5164164fea))
; interpretation_Tm_abs_640ea0d2a5785c2bf69170bf394ad9c4
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(132,18-132,34); use=Pulse.Lib.BoundedIntegers.fst(132,18-132,34)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_640ea0d2a5785c2bf69170bf394ad9c4 @x0) (FStar.UInt32.v @x0))
    :pattern ((ApplyTT Tm_abs_640ea0d2a5785c2bf69170bf394ad9c4 @x0))
    :qid interpretation_Tm_abs_640ea0d2a5785c2bf69170bf394ad9c4))
  :named interpretation_Tm_abs_640ea0d2a5785c2bf69170bf394ad9c4))
; interpretation_Tm_abs_6fb9339249bc93d04cc2b2d2f6d946ce
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(136,37-136,43); use=Pulse.Lib.BoundedIntegers.fst(136,37-136,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_6fb9339249bc93d04cc2b2d2f6d946ce @x0) @x1)
     (FStar.UInt32.lt @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_6fb9339249bc93d04cc2b2d2f6d946ce @x0) @x1))
    :qid interpretation_Tm_abs_6fb9339249bc93d04cc2b2d2f6d946ce))
  :named interpretation_Tm_abs_6fb9339249bc93d04cc2b2d2f6d946ce))
; interpretation_Tm_abs_757eafe9aa6a11d2e0328324af9b4e1d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(141,37-141,46); use=Pulse.Lib.BoundedIntegers.fst(141,37-141,46)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_757eafe9aa6a11d2e0328324af9b4e1d @x0) @x1)
     (FStar.UInt32.div @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_757eafe9aa6a11d2e0328324af9b4e1d @x0) @x1))
    :qid interpretation_Tm_abs_757eafe9aa6a11d2e0328324af9b4e1d))
  :named interpretation_Tm_abs_757eafe9aa6a11d2e0328324af9b4e1d))
; interpretation_Tm_abs_769403ada3dfd67c4aa2a4406ca5ba07
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,0-42,1); use=Pulse.Lib.BoundedIntegers.fst(25,0-42,1)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_769403ada3dfd67c4aa2a4406ca5ba07 @x1) @x0)
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less @x1 @x0))
    :pattern ((ApplyTT (Tm_abs_769403ada3dfd67c4aa2a4406ca5ba07 @x1) @x0))
    :qid interpretation_Tm_abs_769403ada3dfd67c4aa2a4406ca5ba07))
  :named interpretation_Tm_abs_769403ada3dfd67c4aa2a4406ca5ba07))
; interpretation_Tm_abs_be325ca82c39d2e41881281c1e1eafc5
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(139,38-139,45); use=Pulse.Lib.BoundedIntegers.fst(139,38-139,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_be325ca82c39d2e41881281c1e1eafc5 @x0) @x1)
     (FStar.UInt32.gte @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_be325ca82c39d2e41881281c1e1eafc5 @x0) @x1))
    :qid interpretation_Tm_abs_be325ca82c39d2e41881281c1e1eafc5))
  :named interpretation_Tm_abs_be325ca82c39d2e41881281c1e1eafc5))
; interpretation_Tm_abs_d42937132b33980d22e6ed22825e138d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(140,37-140,43); use=Pulse.Lib.BoundedIntegers.fst(140,37-140,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_d42937132b33980d22e6ed22825e138d @x0) @x1)
     (FStar.UInt32.rem @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_d42937132b33980d22e6ed22825e138d @x0) @x1))
    :qid interpretation_Tm_abs_d42937132b33980d22e6ed22825e138d))
  :named interpretation_Tm_abs_d42937132b33980d22e6ed22825e138d))
; kinding_Tm_arrow_093de7c293ee5a05570180ca7a7a6f80
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_093de7c293ee5a05570180ca7a7a6f80 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_093de7c293ee5a05570180ca7a7a6f80 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_093de7c293ee5a05570180ca7a7a6f80))
  :named kinding_Tm_arrow_093de7c293ee5a05570180ca7a7a6f80))
; kinding_Tm_arrow_0be56538dc85bb93851f4f57fa5c172d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-29,7)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_0be56538dc85bb93851f4f57fa5c172d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_0be56538dc85bb93851f4f57fa5c172d @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_0be56538dc85bb93851f4f57fa5c172d))
  :named kinding_Tm_arrow_0be56538dc85bb93851f4f57fa5c172d))
; kinding_Tm_arrow_1630ce7c82c7e964616be7791c7347f0
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_1630ce7c82c7e964616be7791c7347f0 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_1630ce7c82c7e964616be7791c7347f0 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_1630ce7c82c7e964616be7791c7347f0))
  :named kinding_Tm_arrow_1630ce7c82c7e964616be7791c7347f0))
; kinding_Tm_arrow_272cf3458a2ecaea7b8637d2039de954
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_272cf3458a2ecaea7b8637d2039de954 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_272cf3458a2ecaea7b8637d2039de954 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_272cf3458a2ecaea7b8637d2039de954))
  :named kinding_Tm_arrow_272cf3458a2ecaea7b8637d2039de954))
; kinding_Tm_arrow_34fd7178302fb6100f4f714e78168087
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_34fd7178302fb6100f4f714e78168087 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_34fd7178302fb6100f4f714e78168087))
; kinding_Tm_arrow_389c8ece049d4bb71454bfddd2433135
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_389c8ece049d4bb71454bfddd2433135 (Tm_type U_zero))
  :named kinding_Tm_arrow_389c8ece049d4bb71454bfddd2433135))
; kinding_Tm_arrow_38c54e6d1829eebcff3dfa878a4a2533
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_38c54e6d1829eebcff3dfa878a4a2533 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_38c54e6d1829eebcff3dfa878a4a2533))
; kinding_Tm_arrow_3d414099f2a2b7ef3e11b1fc75a28674
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! (HasType Tm_arrow_3d414099f2a2b7ef3e11b1fc75a28674 (Tm_type U_zero))
  :named kinding_Tm_arrow_3d414099f2a2b7ef3e11b1fc75a28674))
; kinding_Tm_arrow_3e10e4ddef9971d2aa4251c487982982
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,7)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_3e10e4ddef9971d2aa4251c487982982 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_3e10e4ddef9971d2aa4251c487982982 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_3e10e4ddef9971d2aa4251c487982982))
  :named kinding_Tm_arrow_3e10e4ddef9971d2aa4251c487982982))
; kinding_Tm_arrow_3fb3dfb0cae0f131b8aadb329c3f169e
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_3fb3dfb0cae0f131b8aadb329c3f169e @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_3fb3dfb0cae0f131b8aadb329c3f169e @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_3fb3dfb0cae0f131b8aadb329c3f169e))
  :named kinding_Tm_arrow_3fb3dfb0cae0f131b8aadb329c3f169e))
; kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! (HasType Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 (Tm_type U_zero))
  :named kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
; kinding_Tm_arrow_875308b5e332f4386a9c40d647298f62
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_875308b5e332f4386a9c40d647298f62 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_875308b5e332f4386a9c40d647298f62 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_875308b5e332f4386a9c40d647298f62))
  :named kinding_Tm_arrow_875308b5e332f4386a9c40d647298f62))
; kinding_Tm_arrow_b3a76383b0923df3d1609f5126a717ee
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_b3a76383b0923df3d1609f5126a717ee @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_b3a76383b0923df3d1609f5126a717ee @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_b3a76383b0923df3d1609f5126a717ee))
  :named kinding_Tm_arrow_b3a76383b0923df3d1609f5126a717ee))
; kinding_Tm_arrow_c8dfe6e8a32ac81b0fba0339610aaa9c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_c8dfe6e8a32ac81b0fba0339610aaa9c (Tm_type U_zero))
  :named kinding_Tm_arrow_c8dfe6e8a32ac81b0fba0339610aaa9c))
; kinding_Tm_arrow_d68379b063bbed7a67ae25dc6b892929
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_d68379b063bbed7a67ae25dc6b892929 (Tm_type U_zero))
  :named kinding_Tm_arrow_d68379b063bbed7a67ae25dc6b892929))
; kinding_Tm_arrow_dd6395bd5ebbe4daa4c5ce294d1416d3
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_dd6395bd5ebbe4daa4c5ce294d1416d3 (Tm_type U_zero))
  :named kinding_Tm_arrow_dd6395bd5ebbe4daa4c5ce294d1416d3))
; kinding_Tm_ghost_arrow_755c79c2bc580d8b4fb5156ea583813e
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_ghost_arrow_755c79c2bc580d8b4fb5156ea583813e (Tm_type U_zero))
  :named kinding_Tm_ghost_arrow_755c79c2bc580d8b4fb5156ea583813e))
; Lemma: FStar.UInt32.uv_inv
;;; Fact-ids: Name FStar.UInt32.uv_inv; Namespace FStar.UInt32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt32.t Dummy_value))
     ;; def=FStar.UInt32.fsti(63,11-63,33); use=FStar.UInt32.fsti(63,11-63,33)
     (= (FStar.UInt32.uint_to_t (FStar.UInt32.v @x0)) @x0))
    :pattern ((FStar.UInt32.v @x0))
    :qid lemma_FStar.UInt32.uv_inv))
  :named lemma_FStar.UInt32.uv_inv))
; Lemma: FStar.UInt32.vu_inv
;;; Fact-ids: Name FStar.UInt32.vu_inv; Namespace FStar.UInt32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 32)))
     ;; def=FStar.UInt32.fsti(68,11-68,33); use=FStar.UInt32.fsti(68,11-68,33)
     (= (FStar.UInt32.v (FStar.UInt32.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt32.uint_to_t @x0))
    :qid lemma_FStar.UInt32.vu_inv))
  :named lemma_FStar.UInt32.vu_inv))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,6-31,7); use=Pulse.Lib.BoundedIntegers.fst(31,6-31,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less @x0 @x1)
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Less @x1))
    :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less @x0 @x1))
    :qid proj_equation_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Less))
  :named proj_equation_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Less))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(29,6-29,7); use=Pulse.Lib.BoundedIntegers.fst(29,6-29,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus @x0 @x1)
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Plus @x1))
    :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus @x0 @x1))
    :qid proj_equation_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Plus))
  :named proj_equation_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Plus))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt32.div; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(167,14-167,29); use=FStar.UInt32.fsti(167,14-167,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0941c9ff95557f2d53bc8f8179ab793e)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(167,19-167,27); use=FStar.UInt32.fsti(167,19-167,27)
      (not (= (FStar.UInt32.v @x1) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0941c9ff95557f2d53bc8f8179ab793e))
    :qid refinement_interpretation_Tm_refine_0941c9ff95557f2d53bc8f8179ab793e))
  :named refinement_interpretation_Tm_refine_0941c9ff95557f2d53bc8f8179ab793e))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.UInt32.fsti(59,21-59,28)
      (= (FStar.UInt32.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x2)))
    :qid refinement_interpretation_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_interpretation_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt32.rem; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(176,37-176,38); use=FStar.UInt32.fsti(176,37-176,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_19ac6a052799e5086e9c3eb3a21d54a5 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(178,21-178,53); use=FStar.UInt32.fsti(178,21-178,53)
      (= (FStar.UInt.mod (BoxInt 32) (FStar.UInt32.v @x2) (FStar.UInt32.v @x3)) (FStar.UInt32.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_19ac6a052799e5086e9c3eb3a21d54a5 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_19ac6a052799e5086e9c3eb3a21d54a5))
  :named refinement_interpretation_Tm_refine_19ac6a052799e5086e9c3eb3a21d54a5))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2693e470a9e23616ff1c5a0477e10d53 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=Pulse.Lib.BoundedIntegers.fst(29,80-29,96); use=Pulse.Lib.BoundedIntegers.fst(29,80-29,96)
      (=
       (ApplyTT
        (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x2) @x3)
        @x1)
       (Prims.op_Addition
        (ApplyTT
         (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x2) @x3)
         @x4)
        (ApplyTT
         (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x2) @x3)
         @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2693e470a9e23616ff1c5a0477e10d53 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2693e470a9e23616ff1c5a0477e10d53))
  :named refinement_interpretation_Tm_refine_2693e470a9e23616ff1c5a0477e10d53))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_28e5d77c35246ad212e6fb92f41e7e86 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
      (= @x1 (Prims.op_GreaterThan (FStar.UInt32.v @x2) (FStar.UInt32.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_28e5d77c35246ad212e6fb92f41e7e86 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_28e5d77c35246ad212e6fb92f41e7e86))
  :named refinement_interpretation_Tm_refine_28e5d77c35246ad212e6fb92f41e7e86))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_59a74c6141c6f79a74cdb20fd03ba8ef @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
      (= @x1 (Prims.op_GreaterThanOrEqual (FStar.UInt32.v @x2) (FStar.UInt32.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_59a74c6141c6f79a74cdb20fd03ba8ef @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_59a74c6141c6f79a74cdb20fd03ba8ef))
  :named refinement_interpretation_Tm_refine_59a74c6141c6f79a74cdb20fd03ba8ef))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5dfd9970765c73a63d7d40e8c4db182d @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
      (= @x1 (Prims.op_LessThan (FStar.UInt32.v @x2) (FStar.UInt32.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5dfd9970765c73a63d7d40e8c4db182d @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_5dfd9970765c73a63d7d40e8c4db182d))
  :named refinement_interpretation_Tm_refine_5dfd9970765c73a63d7d40e8c4db182d))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,27-87,28); use=FStar.UInt32.fsti(87,27-87,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.UInt32.fsti(89,21-89,36)
      (= (Prims.op_Addition (FStar.UInt32.v @x2) (FStar.UInt32.v @x3)) (FStar.UInt32.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
  :named refinement_interpretation_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt32.div; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(167,37-167,38); use=FStar.UInt32.fsti(167,37-167,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_74d1ae07763cf2ce5f26906c9df0d2cc @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(169,21-169,36); use=FStar.UInt32.fsti(169,21-169,36)
      (= (Prims.op_Division (FStar.UInt32.v @x2) (FStar.UInt32.v @x3)) (FStar.UInt32.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_74d1ae07763cf2ce5f26906c9df0d2cc @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_74d1ae07763cf2ce5f26906c9df0d2cc))
  :named refinement_interpretation_Tm_refine_74d1ae07763cf2ce5f26906c9df0d2cc))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7a16d75db7a0d6a0342f83cfb654e34e @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
      (= @x1 (Prims.op_LessThanOrEqual (FStar.UInt32.v @x2) (FStar.UInt32.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7a16d75db7a0d6a0342f83cfb654e34e @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_7a16d75db7a0d6a0342f83cfb654e34e))
  :named refinement_interpretation_Tm_refine_7a16d75db7a0d6a0342f83cfb654e34e))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt32.sub; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(115,27-115,28); use=FStar.UInt32.fsti(115,27-115,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_aa4b3d268075d84252df525db1f85524 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(117,21-117,36); use=FStar.UInt32.fsti(117,21-117,36)
      (= (Prims.op_Subtraction (FStar.UInt32.v @x2) (FStar.UInt32.v @x3)) (FStar.UInt32.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_aa4b3d268075d84252df525db1f85524 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_aa4b3d268075d84252df525db1f85524))
  :named refinement_interpretation_Tm_refine_aa4b3d268075d84252df525db1f85524))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(31,27-31,52)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f86bdd4d456110fdcf6781fb51c8fc5c @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Pulse.Lib.BoundedIntegers.fst(31,36-31,51)
      (=
       @x1
       (Prims.op_LessThan
        (ApplyTT
         (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x2) @x3)
         @x4)
        (ApplyTT
         (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x2) @x3)
         @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f86bdd4d456110fdcf6781fb51c8fc5c @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f86bdd4d456110fdcf6781fb51c8fc5c))
  :named refinement_interpretation_Tm_refine_f86bdd4d456110fdcf6781fb51c8fc5c))
; refinement kinding
;;; Fact-ids: Name FStar.UInt32.div; Namespace FStar.UInt32
(assert
 (! (HasType Tm_refine_0941c9ff95557f2d53bc8f8179ab793e (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0941c9ff95557f2d53bc8f8179ab793e))
; refinement kinding
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
; refinement kinding
;;; Fact-ids: Name FStar.UInt32.rem; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(176,37-176,38); use=FStar.UInt32.fsti(176,37-176,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_19ac6a052799e5086e9c3eb3a21d54a5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_19ac6a052799e5086e9c3eb3a21d54a5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_19ac6a052799e5086e9c3eb3a21d54a5))
  :named refinement_kinding_Tm_refine_19ac6a052799e5086e9c3eb3a21d54a5))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_2693e470a9e23616ff1c5a0477e10d53 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2693e470a9e23616ff1c5a0477e10d53 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2693e470a9e23616ff1c5a0477e10d53))
  :named refinement_kinding_Tm_refine_2693e470a9e23616ff1c5a0477e10d53))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_28e5d77c35246ad212e6fb92f41e7e86 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_28e5d77c35246ad212e6fb92f41e7e86 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_28e5d77c35246ad212e6fb92f41e7e86))
  :named refinement_kinding_Tm_refine_28e5d77c35246ad212e6fb92f41e7e86))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_59a74c6141c6f79a74cdb20fd03ba8ef @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_59a74c6141c6f79a74cdb20fd03ba8ef @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_59a74c6141c6f79a74cdb20fd03ba8ef))
  :named refinement_kinding_Tm_refine_59a74c6141c6f79a74cdb20fd03ba8ef))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_5dfd9970765c73a63d7d40e8c4db182d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5dfd9970765c73a63d7d40e8c4db182d @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5dfd9970765c73a63d7d40e8c4db182d))
  :named refinement_kinding_Tm_refine_5dfd9970765c73a63d7d40e8c4db182d))
; refinement kinding
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,27-87,28); use=FStar.UInt32.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
  :named refinement_kinding_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
; refinement kinding
;;; Fact-ids: Name FStar.UInt32.div; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(167,37-167,38); use=FStar.UInt32.fsti(167,37-167,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_74d1ae07763cf2ce5f26906c9df0d2cc @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_74d1ae07763cf2ce5f26906c9df0d2cc @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_74d1ae07763cf2ce5f26906c9df0d2cc))
  :named refinement_kinding_Tm_refine_74d1ae07763cf2ce5f26906c9df0d2cc))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(131,4-142,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_7a16d75db7a0d6a0342f83cfb654e34e @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7a16d75db7a0d6a0342f83cfb654e34e @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7a16d75db7a0d6a0342f83cfb654e34e))
  :named refinement_kinding_Tm_refine_7a16d75db7a0d6a0342f83cfb654e34e))
; refinement kinding
;;; Fact-ids: Name FStar.UInt32.sub; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(115,27-115,28); use=FStar.UInt32.fsti(115,27-115,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_aa4b3d268075d84252df525db1f85524))
  :named refinement_kinding_Tm_refine_aa4b3d268075d84252df525db1f85524))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(31,27-31,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f86bdd4d456110fdcf6781fb51c8fc5c @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f86bdd4d456110fdcf6781fb51c8fc5c @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f86bdd4d456110fdcf6781fb51c8fc5c))
  :named refinement_kinding_Tm_refine_f86bdd4d456110fdcf6781fb51c8fc5c))
; Name-token correspondence
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,4-57,13); use=FStar.UInt32.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (= (ApplyTT FStar.UInt32.uint_to_t@tok @x0) (FStar.UInt32.uint_to_t @x0))
    :pattern ((ApplyTT FStar.UInt32.uint_to_t@tok @x0))
    :qid token_correspondence_FStar.UInt32.uint_to_t))
  :named token_correspondence_FStar.UInt32.uint_to_t))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,6-31,7); use=Pulse.Lib.BoundedIntegers.fst(31,6-31,7)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.BoundedIntegers.op_Less@tok @x0) (Pulse.Lib.BoundedIntegers.op_Less @x0))
    :pattern ((ApplyTT Pulse.Lib.BoundedIntegers.op_Less@tok @x0))
    :qid token_correspondence_Pulse.Lib.BoundedIntegers.op_Less))
  :named token_correspondence_Pulse.Lib.BoundedIntegers.op_Less))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(29,6-29,7); use=Pulse.Lib.BoundedIntegers.fst(29,6-29,7)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.BoundedIntegers.op_Plus@tok @x0) (Pulse.Lib.BoundedIntegers.op_Plus @x0))
    :pattern ((ApplyTT Pulse.Lib.BoundedIntegers.op_Plus@tok @x0))
    :qid token_correspondence_Pulse.Lib.BoundedIntegers.op_Plus))
  :named token_correspondence_Pulse.Lib.BoundedIntegers.op_Plus))
; tot_fun_Tm_abs_18fb7ca5feda527746052adcf35f4c83
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_18fb7ca5feda527746052adcf35f4c83)
   ;; def=Pulse.Lib.BoundedIntegers.fst(135,24-135,44); use=Pulse.Lib.BoundedIntegers.fst(135,24-135,44)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_18fb7ca5feda527746052adcf35f4c83 @x0))
     :pattern ((ApplyTT Tm_abs_18fb7ca5feda527746052adcf35f4c83 @x0))
     :qid tot_fun_Tm_abs_18fb7ca5feda527746052adcf35f4c83)))
  :named tot_fun_Tm_abs_18fb7ca5feda527746052adcf35f4c83))
; tot_fun_Tm_abs_5cc87307b197f7e721a12f5164164fea
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_5cc87307b197f7e721a12f5164164fea)
   ;; def=Pulse.Lib.BoundedIntegers.fst(134,24-134,44); use=Pulse.Lib.BoundedIntegers.fst(134,24-134,44)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_5cc87307b197f7e721a12f5164164fea @x0))
     :pattern ((ApplyTT Tm_abs_5cc87307b197f7e721a12f5164164fea @x0))
     :qid tot_fun_Tm_abs_5cc87307b197f7e721a12f5164164fea)))
  :named tot_fun_Tm_abs_5cc87307b197f7e721a12f5164164fea))
; tot_fun_Tm_abs_757eafe9aa6a11d2e0328324af9b4e1d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_757eafe9aa6a11d2e0328324af9b4e1d)
   ;; def=Pulse.Lib.BoundedIntegers.fst(141,37-141,46); use=Pulse.Lib.BoundedIntegers.fst(141,37-141,46)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_757eafe9aa6a11d2e0328324af9b4e1d @x0))
     :pattern ((ApplyTT Tm_abs_757eafe9aa6a11d2e0328324af9b4e1d @x0))
     :qid tot_fun_Tm_abs_757eafe9aa6a11d2e0328324af9b4e1d)))
  :named tot_fun_Tm_abs_757eafe9aa6a11d2e0328324af9b4e1d))
; tot_fun_Tm_abs_d42937132b33980d22e6ed22825e138d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_d42937132b33980d22e6ed22825e138d)
   ;; def=Pulse.Lib.BoundedIntegers.fst(140,37-140,43); use=Pulse.Lib.BoundedIntegers.fst(140,37-140,43)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_d42937132b33980d22e6ed22825e138d @x0))
     :pattern ((ApplyTT Tm_abs_d42937132b33980d22e6ed22825e138d @x0))
     :qid tot_fun_Tm_abs_d42937132b33980d22e6ed22825e138d)))
  :named tot_fun_Tm_abs_d42937132b33980d22e6ed22825e138d))
; free var typing
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,4-87,7); use=FStar.UInt32.fsti(87,4-87,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.UInt32.fsti(88,12-88,32)
      (Valid
       ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.UInt32.fsti(88,12-88,32)
       (FStar.UInt.size (Prims.op_Addition (FStar.UInt32.v @x0) (FStar.UInt32.v @x1)) (BoxInt 32)))
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt32.add @x0 @x1) (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1)))
    :pattern ((FStar.UInt32.add @x0 @x1))
    :qid typing_FStar.UInt32.add))
  :named typing_FStar.UInt32.add))
; free var typing
;;; Fact-ids: Name FStar.UInt32.div; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(167,4-167,7); use=FStar.UInt32.fsti(167,4-167,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      (HasType @x1 Tm_refine_0941c9ff95557f2d53bc8f8179ab793e))
     (HasType (FStar.UInt32.div @x0 @x1) (Tm_refine_74d1ae07763cf2ce5f26906c9df0d2cc @x0 @x1)))
    :pattern ((FStar.UInt32.div @x0 @x1))
    :qid typing_FStar.UInt32.div))
  :named typing_FStar.UInt32.div))
; free var typing
;;; Fact-ids: Name FStar.UInt32.gt; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(240,4-240,6); use=FStar.UInt32.fsti(240,4-240,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt32.t Dummy_value)) (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt32.gt @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt32.gt @x0 @x1))
    :qid typing_FStar.UInt32.gt))
  :named typing_FStar.UInt32.gt))
; free var typing
;;; Fact-ids: Name FStar.UInt32.gte; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(243,4-243,7); use=FStar.UInt32.fsti(243,4-243,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt32.t Dummy_value)) (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt32.gte @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt32.gte @x0 @x1))
    :qid typing_FStar.UInt32.gte))
  :named typing_FStar.UInt32.gte))
; free var typing
;;; Fact-ids: Name FStar.UInt32.lt; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(246,4-246,6); use=FStar.UInt32.fsti(246,4-246,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt32.t Dummy_value)) (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt32.lt @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt32.lt @x0 @x1))
    :qid typing_FStar.UInt32.lt))
  :named typing_FStar.UInt32.lt))
; free var typing
;;; Fact-ids: Name FStar.UInt32.lte; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(249,4-249,7); use=FStar.UInt32.fsti(249,4-249,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt32.t Dummy_value)) (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt32.lte @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt32.lte @x0 @x1))
    :qid typing_FStar.UInt32.lte))
  :named typing_FStar.UInt32.lte))
; free var typing
;;; Fact-ids: Name FStar.UInt32.rem; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(176,4-176,7); use=FStar.UInt32.fsti(176,4-176,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      (HasType @x1 Tm_refine_0941c9ff95557f2d53bc8f8179ab793e))
     (HasType (FStar.UInt32.rem @x0 @x1) (Tm_refine_19ac6a052799e5086e9c3eb3a21d54a5 @x0 @x1)))
    :pattern ((FStar.UInt32.rem @x0 @x1))
    :qid typing_FStar.UInt32.rem))
  :named typing_FStar.UInt32.rem))
; free var typing
;;; Fact-ids: Name FStar.UInt32.sub; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(115,4-115,7); use=FStar.UInt32.fsti(115,4-115,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.UInt32.fsti(116,12-116,32)
      (Valid
       ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.UInt32.fsti(116,12-116,32)
       (FStar.UInt.size (Prims.op_Subtraction (FStar.UInt32.v @x0) (FStar.UInt32.v @x1)) (BoxInt 32)))
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt32.sub @x0 @x1) (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1)))
    :pattern ((FStar.UInt32.sub @x0 @x1))
    :qid typing_FStar.UInt32.sub))
  :named typing_FStar.UInt32.sub))
; free var typing
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt32.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt32.t @u0))
    :qid typing_FStar.UInt32.t))
  :named typing_FStar.UInt32.t))
; free var typing
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,4-57,13); use=FStar.UInt32.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 32)))
     (HasType (FStar.UInt32.uint_to_t @x0) (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0)))
    :pattern ((FStar.UInt32.uint_to_t @x0))
    :qid typing_FStar.UInt32.uint_to_t))
  :named typing_FStar.UInt32.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt32.v; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(51,4-51,5); use=FStar.UInt32.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt32.t Dummy_value))
     (HasType (FStar.UInt32.v @x0) (FStar.UInt.uint_t (BoxInt 32))))
    :pattern ((FStar.UInt32.v @x0))
    :qid typing_FStar.UInt32.v))
  :named typing_FStar.UInt32.v))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,6-31,7); use=Pulse.Lib.BoundedIntegers.fst(31,6-31,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Pulse.Lib.BoundedIntegers.bounded_int @x0)))
     (HasType
      (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less @x0 @x1)
      (Tm_arrow_272cf3458a2ecaea7b8637d2039de954 @x0 @x1)))
    :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less @x0 @x1))
    :qid typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less))
  :named typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(29,6-29,7); use=Pulse.Lib.BoundedIntegers.fst(29,6-29,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Pulse.Lib.BoundedIntegers.bounded_int @x0)))
     (HasType
      (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus @x0 @x1)
      (Tm_arrow_093de7c293ee5a05570180ca7a7a6f80 @x0 @x1)))
    :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus @x0 @x1))
    :qid typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus))
  :named typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Plus))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(130,9-130,24); use=Pulse.Lib.BoundedIntegers.fst(130,9-130,24)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (Pulse.Lib.BoundedIntegers.bounded_int_u32 @u0)
     (Pulse.Lib.BoundedIntegers.bounded_int (FStar.UInt32.t Dummy_value)))
    :pattern ((Pulse.Lib.BoundedIntegers.bounded_int_u32 @u0))
    :qid typing_Pulse.Lib.BoundedIntegers.bounded_int_u32))
  :named typing_Pulse.Lib.BoundedIntegers.bounded_int_u32))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.ok; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(115,4-115,6); use=Pulse.Lib.BoundedIntegers.fst(115,4-115,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (Pulse.Lib.BoundedIntegers.bounded_int @x0))
      (HasType @x2 Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623)
      (HasType @x3 @x0)
      (HasType @x4 @x0))
     (HasType (Pulse.Lib.BoundedIntegers.ok @x0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((Pulse.Lib.BoundedIntegers.ok @x0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.BoundedIntegers.ok))
  :named typing_Pulse.Lib.BoundedIntegers.ok))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,6-31,7); use=Pulse.Lib.BoundedIntegers.fst(31,6-31,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.eqtype)
     (HasType
      (Pulse.Lib.BoundedIntegers.op_Less @x0)
      (Tm_arrow_3e10e4ddef9971d2aa4251c487982982 @x0)))
    :pattern ((Pulse.Lib.BoundedIntegers.op_Less @x0))
    :qid typing_Pulse.Lib.BoundedIntegers.op_Less))
  :named typing_Pulse.Lib.BoundedIntegers.op_Less))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(29,6-29,7); use=Pulse.Lib.BoundedIntegers.fst(29,6-29,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.eqtype)
     (HasType
      (Pulse.Lib.BoundedIntegers.op_Plus @x0)
      (Tm_arrow_0be56538dc85bb93851f4f57fa5c172d @x0)))
    :pattern ((Pulse.Lib.BoundedIntegers.op_Plus @x0))
    :qid typing_Pulse.Lib.BoundedIntegers.op_Plus))
  :named typing_Pulse.Lib.BoundedIntegers.op_Plus))
; typing_Tm_abs_1c7dd7ff1cd5bfcd98bb39f7b99a094e
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Plus; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,0-42,1); use=Pulse.Lib.BoundedIntegers.fst(25,0-42,1)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_1c7dd7ff1cd5bfcd98bb39f7b99a094e @x0)
     (Tm_arrow_0be56538dc85bb93851f4f57fa5c172d @x0))
    :pattern ((Tm_abs_1c7dd7ff1cd5bfcd98bb39f7b99a094e @x0))
    :qid typing_Tm_abs_1c7dd7ff1cd5bfcd98bb39f7b99a094e))
  :named typing_Tm_abs_1c7dd7ff1cd5bfcd98bb39f7b99a094e))
; typing_Tm_abs_21dc0ff3e1f2b842fd5e44a0b0989cce
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_21dc0ff3e1f2b842fd5e44a0b0989cce Tm_arrow_d68379b063bbed7a67ae25dc6b892929)
  :named typing_Tm_abs_21dc0ff3e1f2b842fd5e44a0b0989cce))
; typing_Tm_abs_2aecfa5f30bde31a1c2257bff1e58e7b
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_2aecfa5f30bde31a1c2257bff1e58e7b Tm_arrow_3a9c22ddc54716caa0276c05e792d97e)
  :named typing_Tm_abs_2aecfa5f30bde31a1c2257bff1e58e7b))
; typing_Tm_abs_4fb2551b2b90b37473485403c65b515b
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_4fb2551b2b90b37473485403c65b515b Tm_arrow_dd6395bd5ebbe4daa4c5ce294d1416d3)
  :named typing_Tm_abs_4fb2551b2b90b37473485403c65b515b))
; typing_Tm_abs_640ea0d2a5785c2bf69170bf394ad9c4
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_640ea0d2a5785c2bf69170bf394ad9c4 Tm_ghost_arrow_755c79c2bc580d8b4fb5156ea583813e)
  :named typing_Tm_abs_640ea0d2a5785c2bf69170bf394ad9c4))
; typing_Tm_abs_6fb9339249bc93d04cc2b2d2f6d946ce
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_6fb9339249bc93d04cc2b2d2f6d946ce Tm_arrow_c8dfe6e8a32ac81b0fba0339610aaa9c)
  :named typing_Tm_abs_6fb9339249bc93d04cc2b2d2f6d946ce))
; typing_Tm_abs_769403ada3dfd67c4aa2a4406ca5ba07
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,0-42,1); use=Pulse.Lib.BoundedIntegers.fst(25,0-42,1)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_769403ada3dfd67c4aa2a4406ca5ba07 @x0)
     (Tm_arrow_3e10e4ddef9971d2aa4251c487982982 @x0))
    :pattern ((Tm_abs_769403ada3dfd67c4aa2a4406ca5ba07 @x0))
    :qid typing_Tm_abs_769403ada3dfd67c4aa2a4406ca5ba07))
  :named typing_Tm_abs_769403ada3dfd67c4aa2a4406ca5ba07))
; typing_Tm_abs_be325ca82c39d2e41881281c1e1eafc5
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_be325ca82c39d2e41881281c1e1eafc5 Tm_arrow_389c8ece049d4bb71454bfddd2433135)
  :named typing_Tm_abs_be325ca82c39d2e41881281c1e1eafc5))
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_ab9e801949ce1b59da52e81e86846cb3 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(179,31-179,64); use=Pulse.Lib.BoundedIntegers.fst(179,31-179,64)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ab9e801949ce1b59da52e81e86846cb3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ab9e801949ce1b59da52e81e86846cb3 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ab9e801949ce1b59da52e81e86846cb3))
  :named refinement_kinding_Tm_refine_ab9e801949ce1b59da52e81e86846cb3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(179,31-179,64); use=Pulse.Lib.BoundedIntegers.fst(179,31-179,64)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ab9e801949ce1b59da52e81e86846cb3 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=Pulse.Lib.BoundedIntegers.fst(179,51-179,61); use=Pulse.Lib.BoundedIntegers.fst(179,51-179,61)
      (Valid
       ;; def=Pulse.Lib.BoundedIntegers.fst(179,51-179,61); use=Pulse.Lib.BoundedIntegers.fst(179,51-179,61)
       (Pulse.Lib.BoundedIntegers.ok
        (FStar.UInt32.t Dummy_value)
        (Pulse.Lib.BoundedIntegers.bounded_int_u32 Dummy_value)
        (ApplyTT
         (ApplyTT Pulse.Lib.BoundedIntegers.op_Plus@tok Prims.int)
         (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
        @x2
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ab9e801949ce1b59da52e81e86846cb3 @x2)))
    :qid refinement_interpretation_Tm_refine_ab9e801949ce1b59da52e81e86846cb3))
  :named refinement_interpretation_Tm_refine_ab9e801949ce1b59da52e81e86846cb3))
; haseq for Tm_refine_ab9e801949ce1b59da52e81e86846cb3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(179,31-179,64); use=Pulse.Lib.BoundedIntegers.fst(179,31-179,64)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ab9e801949ce1b59da52e81e86846cb3 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ab9e801949ce1b59da52e81e86846cb3 @x0))))
    :qid haseqTm_refine_ab9e801949ce1b59da52e81e86846cb3))
  :named haseqTm_refine_ab9e801949ce1b59da52e81e86846cb3))



; Encoding query formula : forall (x: FStar.UInt32.t)
;   (y: FStar.UInt32.t{Pulse.Lib.BoundedIntegers.ok Pulse.Lib.BoundedIntegers.op_Plus x y}).
;   (* - Could not prove post-condition *)
;   Pulse.Lib.BoundedIntegers.bounded_int_u32.fits (Pulse.Lib.BoundedIntegers.bounded_int_u32.v x +
;       Pulse.Lib.BoundedIntegers.bounded_int_u32.v y)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let add_u32’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.UInt32.t Dummy_value))
       (HasType @x1 (Tm_refine_ab9e801949ce1b59da52e81e86846cb3 @x0)))
      ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(179,69-179,70)
      (or
       label_1
       ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(179,69-179,70)
       (Valid
        ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(179,69-179,70)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok
           (FStar.UInt32.t Dummy_value))
          (Pulse.Lib.BoundedIntegers.bounded_int_u32 Dummy_value))
         (Prims.op_Addition
          (ApplyTT
           (ApplyTT
            (ApplyTT
             Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok
             (FStar.UInt32.t Dummy_value))
            (Pulse.Lib.BoundedIntegers.bounded_int_u32 Dummy_value))
           @x0)
          (ApplyTT
           (ApplyTT
            (ApplyTT
             Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok
             (FStar.UInt32.t Dummy_value))
            (Pulse.Lib.BoundedIntegers.bounded_int_u32 Dummy_value))
           @x1))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.BoundedIntegers.add_u32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)



; Encoding query formula : forall (x: FStar.UInt32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (y: FStar.UInt32.t).
;     (* - Subtyping check failed\n  - Expected type _: Prims.int -> _: Prims.int -> Prims.int\n    got type x: Prims.int -> y: Prims.int -> Prims.Pure Prims.int *)
;     forall (x: Prims.int) (y: Prims.int).
;       Pulse.Lib.BoundedIntegers.bounded_int_int.fits (Pulse.Lib.BoundedIntegers.bounded_int_int.v x +
;           Pulse.Lib.BoundedIntegers.bounded_int_int.v y)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let add_u32’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=Pulse.Lib.BoundedIntegers.fst(179,67-179,72); use=Pulse.Lib.BoundedIntegers.fst(179,67-179,72)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.UInt32.t Dummy_value))
         ;; def=Pulse.Lib.BoundedIntegers.fst(179,55-179,56); use=Pulse.Lib.BoundedIntegers.fst(179,67-179,72)
         (forall ((@x2 Term) (@x3 Term))
          (! (implies
            (and (HasType @x2 Prims.int) (HasType @x3 Prims.int))
            ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(179,55-179,56)
            (or
             label_1
             ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(179,67-179,72)
             (Valid
              ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(179,67-179,72)
              (ApplyTT
               (ApplyTT
                (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok Prims.int)
                (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
               (Prims.op_Addition
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok Prims.int)
                  (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                 @x2)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok Prims.int)
                  (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                 @x3))))))
           :qid @query.2)))
        :qid @query.1)))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.BoundedIntegers.add_u32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Subtraction (Term Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Subtraction (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Subtraction@tok () Term)
(declare-fun Tm_abs_ffda29343b8bcc8dfbddfd47f78a6220 (Term) Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> Pure t
(declare-fun Tm_arrow_42757ec7ad622dea27944af833cdf642 (Term) Term)
; y: t -> Pure t
(declare-fun Tm_arrow_8f919392c02985b510603452bca23d38 (Term Term Term) Term)
; x: t -> y: t -> Pure t
(declare-fun Tm_arrow_cea64be5f381b0397d2243a1f832e4e1 (Term Term) Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> Pure t
(declare-fun Tm_arrow_e177c25f5fdbd567471b511eb1d6f90b () Term)
; x: t -> y: t -> Pure t
(declare-fun Tm_arrow_ed392fb05abe040eb7b81f2c22d33379 (Term Term) Term)
(declare-fun Tm_refine_90f2ff0ce61c96488df7c961377e0bb2 (Term Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.safe_add; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.op_Subtraction@tok))
  :named @kick_partial_app_39126fd826a38371f5f33823cfef679c))
; interpretation_Tm_arrow_42757ec7ad622dea27944af833cdf642
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-30,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_42757ec7ad622dea27944af833cdf642 @x1))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-30,7)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Pulse.Lib.BoundedIntegers.bounded_int @x1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_cea64be5f381b0397d2243a1f832e4e1 @x1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_42757ec7ad622dea27944af833cdf642.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_42757ec7ad622dea27944af833cdf642 @x1)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_42757ec7ad622dea27944af833cdf642))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_42757ec7ad622dea27944af833cdf642))
; interpretation_Tm_arrow_8f919392c02985b510603452bca23d38
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8f919392c02985b510603452bca23d38 @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
      (forall ((@x4 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(30,44-30,60); use=Pulse.Lib.BoundedIntegers.fst(30,6-30,7)
          (Valid
           ;; def=Pulse.Lib.BoundedIntegers.fst(30,44-30,60); use=Pulse.Lib.BoundedIntegers.fst(30,6-30,7)
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok @x1)
             @x2)
            (Prims.op_Subtraction
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x1)
               @x2)
              @x3)
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x1)
               @x2)
              @x4))))
          (HasType @x4 @x1))
         (HasType (ApplyTT @x0 @x4) (Tm_refine_90f2ff0ce61c96488df7c961377e0bb2 @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_8f919392c02985b510603452bca23d38.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8f919392c02985b510603452bca23d38 @x1 @x2 @x3)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_8f919392c02985b510603452bca23d38))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_8f919392c02985b510603452bca23d38))
; interpretation_Tm_arrow_cea64be5f381b0397d2243a1f832e4e1
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cea64be5f381b0397d2243a1f832e4e1 @x1 @x2))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_8f919392c02985b510603452bca23d38 @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_cea64be5f381b0397d2243a1f832e4e1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cea64be5f381b0397d2243a1f832e4e1 @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_cea64be5f381b0397d2243a1f832e4e1))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_cea64be5f381b0397d2243a1f832e4e1))
; interpretation_Tm_arrow_e177c25f5fdbd567471b511eb1d6f90b
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,27); use=Pulse.Lib.BoundedIntegers.fst(25,19-30,7)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_e177c25f5fdbd567471b511eb1d6f90b)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,27); use=Pulse.Lib.BoundedIntegers.fst(25,19-30,7)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_42757ec7ad622dea27944af833cdf642 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e177c25f5fdbd567471b511eb1d6f90b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_e177c25f5fdbd567471b511eb1d6f90b))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e177c25f5fdbd567471b511eb1d6f90b))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e177c25f5fdbd567471b511eb1d6f90b))
; interpretation_Tm_arrow_ed392fb05abe040eb7b81f2c22d33379
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ed392fb05abe040eb7b81f2c22d33379 @x1 @x2))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(30,44-30,60); use=Pulse.Lib.BoundedIntegers.fst(30,44-30,60)
          (Valid
           ;; def=Pulse.Lib.BoundedIntegers.fst(30,44-30,60); use=Pulse.Lib.BoundedIntegers.fst(30,44-30,60)
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok @x1)
             @x2)
            (Prims.op_Subtraction
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x1)
               @x2)
              @x3)
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x1)
               @x2)
              @x4))))
          (HasType @x3 @x1)
          (HasType @x4 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (Tm_refine_90f2ff0ce61c96488df7c961377e0bb2 @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_ed392fb05abe040eb7b81f2c22d33379.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_ed392fb05abe040eb7b81f2c22d33379.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ed392fb05abe040eb7b81f2c22d33379 @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_ed392fb05abe040eb7b81f2c22d33379))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_ed392fb05abe040eb7b81f2c22d33379))
; Equation for Pulse.Lib.BoundedIntegers.op_Subtraction
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(30,6-30,7); use=Pulse.Lib.BoundedIntegers.fst(30,6-30,7)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.op_Subtraction @x0)
     (Tm_abs_ffda29343b8bcc8dfbddfd47f78a6220 @x0))
    :pattern ((Pulse.Lib.BoundedIntegers.op_Subtraction @x0))
    :qid equation_Pulse.Lib.BoundedIntegers.op_Subtraction))
  :named equation_Pulse.Lib.BoundedIntegers.op_Subtraction))
; function token typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(30,6-30,7); use=Pulse.Lib.BoundedIntegers.fst(30,6-30,7)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       Pulse.Lib.BoundedIntegers.op_Subtraction@tok
       Tm_arrow_e177c25f5fdbd567471b511eb1d6f90b))
     ;; def=Pulse.Lib.BoundedIntegers.fst(30,6-30,7); use=Pulse.Lib.BoundedIntegers.fst(30,6-30,7)
     (forall ((@x1 Term))
      (! (=
        (ApplyTT Pulse.Lib.BoundedIntegers.op_Subtraction@tok @x1)
        (Pulse.Lib.BoundedIntegers.op_Subtraction @x1))
       :pattern ((Pulse.Lib.BoundedIntegers.op_Subtraction @x1))
       :qid function_token_typing_Pulse.Lib.BoundedIntegers.op_Subtraction.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.BoundedIntegers.op_Subtraction@tok))
    :qid function_token_typing_Pulse.Lib.BoundedIntegers.op_Subtraction))
  :named function_token_typing_Pulse.Lib.BoundedIntegers.op_Subtraction))
; haseq for Tm_refine_90f2ff0ce61c96488df7c961377e0bb2
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_90f2ff0ce61c96488df7c961377e0bb2 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero @x0)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_90f2ff0ce61c96488df7c961377e0bb2 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_90f2ff0ce61c96488df7c961377e0bb2))
  :named haseqTm_refine_90f2ff0ce61c96488df7c961377e0bb2))
; interpretation_Tm_abs_ffda29343b8bcc8dfbddfd47f78a6220
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,0-42,1); use=Pulse.Lib.BoundedIntegers.fst(25,0-42,1)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_ffda29343b8bcc8dfbddfd47f78a6220 @x1) @x0)
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Subtraction @x1 @x0))
    :pattern ((ApplyTT (Tm_abs_ffda29343b8bcc8dfbddfd47f78a6220 @x1) @x0))
    :qid interpretation_Tm_abs_ffda29343b8bcc8dfbddfd47f78a6220))
  :named interpretation_Tm_abs_ffda29343b8bcc8dfbddfd47f78a6220))
; kinding_Tm_arrow_42757ec7ad622dea27944af833cdf642
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-30,7)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_42757ec7ad622dea27944af833cdf642 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_42757ec7ad622dea27944af833cdf642 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_42757ec7ad622dea27944af833cdf642))
  :named kinding_Tm_arrow_42757ec7ad622dea27944af833cdf642))
; kinding_Tm_arrow_8f919392c02985b510603452bca23d38
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_8f919392c02985b510603452bca23d38 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_8f919392c02985b510603452bca23d38 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_8f919392c02985b510603452bca23d38))
  :named kinding_Tm_arrow_8f919392c02985b510603452bca23d38))
; kinding_Tm_arrow_cea64be5f381b0397d2243a1f832e4e1
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_cea64be5f381b0397d2243a1f832e4e1 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_cea64be5f381b0397d2243a1f832e4e1 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_cea64be5f381b0397d2243a1f832e4e1))
  :named kinding_Tm_arrow_cea64be5f381b0397d2243a1f832e4e1))
; kinding_Tm_arrow_e177c25f5fdbd567471b511eb1d6f90b
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_e177c25f5fdbd567471b511eb1d6f90b (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_e177c25f5fdbd567471b511eb1d6f90b))
; kinding_Tm_arrow_ed392fb05abe040eb7b81f2c22d33379
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_ed392fb05abe040eb7b81f2c22d33379 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_ed392fb05abe040eb7b81f2c22d33379 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_ed392fb05abe040eb7b81f2c22d33379))
  :named kinding_Tm_arrow_ed392fb05abe040eb7b81f2c22d33379))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(30,6-30,7); use=Pulse.Lib.BoundedIntegers.fst(30,6-30,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Subtraction @x0 @x1)
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Subtraction @x1))
    :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Subtraction @x0 @x1))
    :qid proj_equation_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Subtraction))
  :named proj_equation_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Subtraction))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_90f2ff0ce61c96488df7c961377e0bb2 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=Pulse.Lib.BoundedIntegers.fst(30,80-30,96); use=Pulse.Lib.BoundedIntegers.fst(30,80-30,96)
      (=
       (ApplyTT
        (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x2) @x3)
        @x1)
       (Prims.op_Subtraction
        (ApplyTT
         (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x2) @x3)
         @x4)
        (ApplyTT
         (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x2) @x3)
         @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_90f2ff0ce61c96488df7c961377e0bb2 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_90f2ff0ce61c96488df7c961377e0bb2))
  :named refinement_interpretation_Tm_refine_90f2ff0ce61c96488df7c961377e0bb2))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-25,20); use=Pulse.Lib.BoundedIntegers.fst(25,19-25,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_90f2ff0ce61c96488df7c961377e0bb2 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_90f2ff0ce61c96488df7c961377e0bb2 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_90f2ff0ce61c96488df7c961377e0bb2))
  :named refinement_kinding_Tm_refine_90f2ff0ce61c96488df7c961377e0bb2))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(30,6-30,7); use=Pulse.Lib.BoundedIntegers.fst(30,6-30,7)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Pulse.Lib.BoundedIntegers.op_Subtraction@tok @x0)
     (Pulse.Lib.BoundedIntegers.op_Subtraction @x0))
    :pattern ((ApplyTT Pulse.Lib.BoundedIntegers.op_Subtraction@tok @x0))
    :qid token_correspondence_Pulse.Lib.BoundedIntegers.op_Subtraction))
  :named token_correspondence_Pulse.Lib.BoundedIntegers.op_Subtraction))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(30,6-30,7); use=Pulse.Lib.BoundedIntegers.fst(30,6-30,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Pulse.Lib.BoundedIntegers.bounded_int @x0)))
     (HasType
      (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Subtraction @x0 @x1)
      (Tm_arrow_ed392fb05abe040eb7b81f2c22d33379 @x0 @x1)))
    :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Subtraction @x0 @x1))
    :qid typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Subtraction))
  :named typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Subtraction))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(30,6-30,7); use=Pulse.Lib.BoundedIntegers.fst(30,6-30,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.eqtype)
     (HasType
      (Pulse.Lib.BoundedIntegers.op_Subtraction @x0)
      (Tm_arrow_42757ec7ad622dea27944af833cdf642 @x0)))
    :pattern ((Pulse.Lib.BoundedIntegers.op_Subtraction @x0))
    :qid typing_Pulse.Lib.BoundedIntegers.op_Subtraction))
  :named typing_Pulse.Lib.BoundedIntegers.op_Subtraction))
; typing_Tm_abs_ffda29343b8bcc8dfbddfd47f78a6220
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Subtraction; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,0-42,1); use=Pulse.Lib.BoundedIntegers.fst(25,0-42,1)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_ffda29343b8bcc8dfbddfd47f78a6220 @x0)
     (Tm_arrow_42757ec7ad622dea27944af833cdf642 @x0))
    :pattern ((Tm_abs_ffda29343b8bcc8dfbddfd47f78a6220 @x0))
    :qid typing_Tm_abs_ffda29343b8bcc8dfbddfd47f78a6220))
  :named typing_Tm_abs_ffda29343b8bcc8dfbddfd47f78a6220))
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_c5d9c420062ac270818bf8f7fa357453 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(181,31-181,63); use=Pulse.Lib.BoundedIntegers.fst(181,31-181,63)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c5d9c420062ac270818bf8f7fa357453 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c5d9c420062ac270818bf8f7fa357453 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c5d9c420062ac270818bf8f7fa357453))
  :named refinement_kinding_Tm_refine_c5d9c420062ac270818bf8f7fa357453))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(181,31-181,63); use=Pulse.Lib.BoundedIntegers.fst(181,31-181,63)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c5d9c420062ac270818bf8f7fa357453 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=Pulse.Lib.BoundedIntegers.fst(181,51-181,61); use=Pulse.Lib.BoundedIntegers.fst(181,51-181,61)
      (Valid
       ;; def=Pulse.Lib.BoundedIntegers.fst(181,51-181,61); use=Pulse.Lib.BoundedIntegers.fst(181,51-181,61)
       (Pulse.Lib.BoundedIntegers.ok
        (FStar.UInt32.t Dummy_value)
        (Pulse.Lib.BoundedIntegers.bounded_int_u32 Dummy_value)
        (ApplyTT
         (ApplyTT Pulse.Lib.BoundedIntegers.op_Subtraction@tok Prims.int)
         (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
        @x2
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c5d9c420062ac270818bf8f7fa357453 @x2)))
    :qid refinement_interpretation_Tm_refine_c5d9c420062ac270818bf8f7fa357453))
  :named refinement_interpretation_Tm_refine_c5d9c420062ac270818bf8f7fa357453))
; haseq for Tm_refine_c5d9c420062ac270818bf8f7fa357453
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(181,31-181,63); use=Pulse.Lib.BoundedIntegers.fst(181,31-181,63)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c5d9c420062ac270818bf8f7fa357453 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c5d9c420062ac270818bf8f7fa357453 @x0))))
    :qid haseqTm_refine_c5d9c420062ac270818bf8f7fa357453))
  :named haseqTm_refine_c5d9c420062ac270818bf8f7fa357453))



; Encoding query formula : forall (x: FStar.UInt32.t)
;   (y: FStar.UInt32.t{Pulse.Lib.BoundedIntegers.ok Pulse.Lib.BoundedIntegers.op_Subtraction x y}).
;   (* - Could not prove post-condition *)
;   Pulse.Lib.BoundedIntegers.bounded_int_u32.fits (Pulse.Lib.BoundedIntegers.bounded_int_u32.v x -
;       Pulse.Lib.BoundedIntegers.bounded_int_u32.v y)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sub_u32’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.UInt32.t Dummy_value))
       (HasType @x1 (Tm_refine_c5d9c420062ac270818bf8f7fa357453 @x0)))
      ;; def=Pulse.Lib.BoundedIntegers.fst(30,44-30,60); use=Pulse.Lib.BoundedIntegers.fst(181,68-181,69)
      (or
       label_1
       ;; def=Pulse.Lib.BoundedIntegers.fst(30,44-30,60); use=Pulse.Lib.BoundedIntegers.fst(181,68-181,69)
       (Valid
        ;; def=Pulse.Lib.BoundedIntegers.fst(30,44-30,60); use=Pulse.Lib.BoundedIntegers.fst(181,68-181,69)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok
           (FStar.UInt32.t Dummy_value))
          (Pulse.Lib.BoundedIntegers.bounded_int_u32 Dummy_value))
         (Prims.op_Subtraction
          (ApplyTT
           (ApplyTT
            (ApplyTT
             Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok
             (FStar.UInt32.t Dummy_value))
            (Pulse.Lib.BoundedIntegers.bounded_int_u32 Dummy_value))
           @x0)
          (ApplyTT
           (ApplyTT
            (ApplyTT
             Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok
             (FStar.UInt32.t Dummy_value))
            (Pulse.Lib.BoundedIntegers.bounded_int_u32 Dummy_value))
           @x1))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.BoundedIntegers.sub_u32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)



; Encoding query formula : forall (x: FStar.UInt32.t).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (y: FStar.UInt32.t).
;     (* - Subtyping check failed\n  - Expected type _: Prims.int -> _: Prims.int -> Prims.int\n    got type x: Prims.int -> y: Prims.int -> Prims.Pure Prims.int *)
;     forall (x: Prims.int) (y: Prims.int).
;       Pulse.Lib.BoundedIntegers.bounded_int_int.fits (Pulse.Lib.BoundedIntegers.bounded_int_int.v x -
;           Pulse.Lib.BoundedIntegers.bounded_int_int.v y)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let sub_u32’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=Pulse.Lib.BoundedIntegers.fst(181,66-181,71); use=Pulse.Lib.BoundedIntegers.fst(181,66-181,71)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.UInt32.t Dummy_value))
         ;; def=Pulse.Lib.BoundedIntegers.fst(181,55-181,56); use=Pulse.Lib.BoundedIntegers.fst(181,66-181,71)
         (forall ((@x2 Term) (@x3 Term))
          (! (implies
            (and (HasType @x2 Prims.int) (HasType @x3 Prims.int))
            ;; def=Pulse.Lib.BoundedIntegers.fst(30,44-30,60); use=Pulse.Lib.BoundedIntegers.fst(181,55-181,56)
            (or
             label_1
             ;; def=Pulse.Lib.BoundedIntegers.fst(30,44-30,60); use=Pulse.Lib.BoundedIntegers.fst(181,66-181,71)
             (Valid
              ;; def=Pulse.Lib.BoundedIntegers.fst(30,44-30,60); use=Pulse.Lib.BoundedIntegers.fst(181,66-181,71)
              (ApplyTT
               (ApplyTT
                (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok Prims.int)
                (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
               (Prims.op_Subtraction
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok Prims.int)
                  (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                 @x2)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok Prims.int)
                  (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                 @x3))))))
           :qid @query.2)))
        :qid @query.1)))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.BoundedIntegers.sub_u32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)



; Encoding query formula : forall (x: Prims.nat).
;   (* - Could not prove post-condition *)
;   Pulse.Lib.BoundedIntegers.bounded_int_int.fits (Pulse.Lib.BoundedIntegers.bounded_int_int.v x +
;       Pulse.Lib.BoundedIntegers.bounded_int_int.v 1)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let add_nat_1’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.nat)
      ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(184,26-184,27)
      (or
       label_1
       ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(184,26-184,27)
       (Valid
        ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(184,26-184,27)
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok Prims.int)
          (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
         (Prims.op_Addition
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok Prims.int)
            (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
           @x0)
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok Prims.int)
            (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
           (BoxInt 1)))))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.BoundedIntegers.add_nat_1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.BoundedIntegers.nat_as_int (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.nat_as_int@tok () Term)
; n: Prims.nat -> Prims.int
(declare-fun Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb () Term)
; interpretation_Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,15-45,29); use=FStar.UInt.fsti(45,15-45,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb)
     (and
      ;; def=FStar.UInt.fsti(45,15-45,29); use=FStar.UInt.fsti(45,15-45,29)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (HasType (ApplyTT @x0 @x1) Prims.int))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.UInt_interpretation_Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb))
    :qid FStar.UInt_interpretation_Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb))
  :named FStar.UInt_interpretation_Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb))
; Equation for Pulse.Lib.BoundedIntegers.nat_as_int
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.nat_as_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(190,4-190,14); use=Pulse.Lib.BoundedIntegers.fst(190,4-190,14)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.BoundedIntegers.nat_as_int @x0) @x0)
    :pattern ((Pulse.Lib.BoundedIntegers.nat_as_int @x0))
    :qid equation_Pulse.Lib.BoundedIntegers.nat_as_int))
  :named equation_Pulse.Lib.BoundedIntegers.nat_as_int))
; function token typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.nat_as_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(190,4-190,14); use=Pulse.Lib.BoundedIntegers.fst(190,4-190,14)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType Pulse.Lib.BoundedIntegers.nat_as_int@tok Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb))
     ;; def=Pulse.Lib.BoundedIntegers.fst(190,4-190,14); use=Pulse.Lib.BoundedIntegers.fst(190,4-190,14)
     (forall ((@x1 Term))
      (! (=
        (ApplyTT Pulse.Lib.BoundedIntegers.nat_as_int@tok @x1)
        (Pulse.Lib.BoundedIntegers.nat_as_int @x1))
       :pattern ((Pulse.Lib.BoundedIntegers.nat_as_int @x1))
       :qid function_token_typing_Pulse.Lib.BoundedIntegers.nat_as_int.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.BoundedIntegers.nat_as_int@tok))
    :qid function_token_typing_Pulse.Lib.BoundedIntegers.nat_as_int))
  :named function_token_typing_Pulse.Lib.BoundedIntegers.nat_as_int))
; kinding_Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! (HasType Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb (Tm_type U_zero))
  :named kinding_Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.nat_as_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(190,4-190,14); use=Pulse.Lib.BoundedIntegers.fst(190,4-190,14)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Pulse.Lib.BoundedIntegers.nat_as_int@tok @x0)
     (Pulse.Lib.BoundedIntegers.nat_as_int @x0))
    :pattern ((ApplyTT Pulse.Lib.BoundedIntegers.nat_as_int@tok @x0))
    :qid token_correspondence_Pulse.Lib.BoundedIntegers.nat_as_int))
  :named token_correspondence_Pulse.Lib.BoundedIntegers.nat_as_int))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.nat_as_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(190,4-190,14); use=Pulse.Lib.BoundedIntegers.fst(190,4-190,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (HasType (Pulse.Lib.BoundedIntegers.nat_as_int @x0) Prims.int))
    :pattern ((Pulse.Lib.BoundedIntegers.nat_as_int @x0))
    :qid typing_Pulse.Lib.BoundedIntegers.nat_as_int))
  :named typing_Pulse.Lib.BoundedIntegers.nat_as_int))
(push) ;; push{1
(declare-fun label_21 () Bool)
(declare-fun label_20 () Bool)
(declare-fun label_19 () Bool)
(declare-fun label_18 () Bool)
(declare-fun label_17 () Bool)
(declare-fun label_16 () Bool)
(declare-fun label_15 () Bool)
(declare-fun label_14 () Bool)
(declare-fun label_13 () Bool)
(declare-fun label_12 () Bool)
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


(declare-fun Tm_abs_6df06731f34ec7aba527547f31b2b983 () Term)
; typing_Tm_abs_6df06731f34ec7aba527547f31b2b983
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_6df06731f34ec7aba527547f31b2b983 Tm_arrow_3a9c22ddc54716caa0276c05e792d97e)
  :named typing_Tm_abs_6df06731f34ec7aba527547f31b2b983))
; interpretation_Tm_abs_6df06731f34ec7aba527547f31b2b983
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(195,18-195,19)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_6df06731f34ec7aba527547f31b2b983 @x0)
     (Prims.b2t
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
         (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
        @x0)
       (BoxInt 0))))
    :pattern ((ApplyTT Tm_abs_6df06731f34ec7aba527547f31b2b983 @x0))
    :qid interpretation_Tm_abs_6df06731f34ec7aba527547f31b2b983))
  :named interpretation_Tm_abs_6df06731f34ec7aba527547f31b2b983))




























(declare-fun Tm_refine_ba683becb6bab255541e879967ffefab (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ba683becb6bab255541e879967ffefab @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ba683becb6bab255541e879967ffefab @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ba683becb6bab255541e879967ffefab))
  :named refinement_kinding_Tm_refine_ba683becb6bab255541e879967ffefab))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ba683becb6bab255541e879967ffefab @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
      ;; def=Pulse.Lib.BoundedIntegers.fst(29,80-29,96); use=Prims.fst(422,7-422,10)
      (=
       (Pulse.Lib.BoundedIntegers.nat_as_int @x1)
       (Prims.op_Addition
        (Pulse.Lib.BoundedIntegers.nat_as_int @x2)
        (Pulse.Lib.BoundedIntegers.nat_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ba683becb6bab255541e879967ffefab @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ba683becb6bab255541e879967ffefab))
  :named refinement_interpretation_Tm_refine_ba683becb6bab255541e879967ffefab))
; haseq for Tm_refine_ba683becb6bab255541e879967ffefab
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ba683becb6bab255541e879967ffefab @x0 @x1)))
     (Valid
      (Prims.hasEq U_zero (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ba683becb6bab255541e879967ffefab @x0 @x1))))
    :qid haseqTm_refine_ba683becb6bab255541e879967ffefab))
  :named haseqTm_refine_ba683becb6bab255541e879967ffefab))

; x: fits_t (fun x -> x >= 0) -> y: fits_t (fun x -> x >= 0) -> Pure (fits_t (fun x -> x >= 0))
(declare-fun Tm_arrow_0708790d7a6fae02ae8b7165b641ded1 () Term)
; kinding_Tm_arrow_0708790d7a6fae02ae8b7165b641ded1
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_0708790d7a6fae02ae8b7165b641ded1 (Tm_type U_zero))
  :named kinding_Tm_arrow_0708790d7a6fae02ae8b7165b641ded1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_0708790d7a6fae02ae8b7165b641ded1)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_0708790d7a6fae02ae8b7165b641ded1))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_0708790d7a6fae02ae8b7165b641ded1))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_0708790d7a6fae02ae8b7165b641ded1))
; interpretation_Tm_arrow_0708790d7a6fae02ae8b7165b641ded1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_0708790d7a6fae02ae8b7165b641ded1)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (Prims.op_Addition
              (Pulse.Lib.BoundedIntegers.nat_as_int @x1)
              (Pulse.Lib.BoundedIntegers.nat_as_int @x2)))
            (BoxInt 0)))
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_ba683becb6bab255541e879967ffefab @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_0708790d7a6fae02ae8b7165b641ded1.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_0708790d7a6fae02ae8b7165b641ded1.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_0708790d7a6fae02ae8b7165b641ded1))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_0708790d7a6fae02ae8b7165b641ded1))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_0708790d7a6fae02ae8b7165b641ded1))


























(declare-fun Tm_refine_5c9a62d5d7ffafb6ac5cc42d161f4df8 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_5c9a62d5d7ffafb6ac5cc42d161f4df8 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5c9a62d5d7ffafb6ac5cc42d161f4df8 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5c9a62d5d7ffafb6ac5cc42d161f4df8))
  :named refinement_kinding_Tm_refine_5c9a62d5d7ffafb6ac5cc42d161f4df8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5c9a62d5d7ffafb6ac5cc42d161f4df8 @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
      ;; def=Pulse.Lib.BoundedIntegers.fst(30,80-30,96); use=Prims.fst(422,7-422,10)
      (=
       (Pulse.Lib.BoundedIntegers.nat_as_int @x1)
       (Prims.op_Subtraction
        (Pulse.Lib.BoundedIntegers.nat_as_int @x2)
        (Pulse.Lib.BoundedIntegers.nat_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5c9a62d5d7ffafb6ac5cc42d161f4df8 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_5c9a62d5d7ffafb6ac5cc42d161f4df8))
  :named refinement_interpretation_Tm_refine_5c9a62d5d7ffafb6ac5cc42d161f4df8))
; haseq for Tm_refine_5c9a62d5d7ffafb6ac5cc42d161f4df8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5c9a62d5d7ffafb6ac5cc42d161f4df8 @x0 @x1)))
     (Valid
      (Prims.hasEq U_zero (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5c9a62d5d7ffafb6ac5cc42d161f4df8 @x0 @x1))))
    :qid haseqTm_refine_5c9a62d5d7ffafb6ac5cc42d161f4df8))
  :named haseqTm_refine_5c9a62d5d7ffafb6ac5cc42d161f4df8))

; x: fits_t (fun x -> x >= 0) -> y: fits_t (fun x -> x >= 0) -> Pure (fits_t (fun x -> x >= 0))
(declare-fun Tm_arrow_a85dbfa0f044776a138e227c7646be2b () Term)
; kinding_Tm_arrow_a85dbfa0f044776a138e227c7646be2b
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_a85dbfa0f044776a138e227c7646be2b (Tm_type U_zero))
  :named kinding_Tm_arrow_a85dbfa0f044776a138e227c7646be2b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_a85dbfa0f044776a138e227c7646be2b)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_a85dbfa0f044776a138e227c7646be2b))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_a85dbfa0f044776a138e227c7646be2b))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_a85dbfa0f044776a138e227c7646be2b))
; interpretation_Tm_arrow_a85dbfa0f044776a138e227c7646be2b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_a85dbfa0f044776a138e227c7646be2b)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (Prims.op_Subtraction
              (Pulse.Lib.BoundedIntegers.nat_as_int @x1)
              (Pulse.Lib.BoundedIntegers.nat_as_int @x2)))
            (BoxInt 0)))
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_5c9a62d5d7ffafb6ac5cc42d161f4df8 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_a85dbfa0f044776a138e227c7646be2b.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_a85dbfa0f044776a138e227c7646be2b.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_a85dbfa0f044776a138e227c7646be2b))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_a85dbfa0f044776a138e227c7646be2b))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_a85dbfa0f044776a138e227c7646be2b))












(declare-fun Tm_refine_8f325c21defeeb963fe2182ae63ca54f (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_8f325c21defeeb963fe2182ae63ca54f @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8f325c21defeeb963fe2182ae63ca54f @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8f325c21defeeb963fe2182ae63ca54f))
  :named refinement_kinding_Tm_refine_8f325c21defeeb963fe2182ae63ca54f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8f325c21defeeb963fe2182ae63ca54f @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Prims.fst(422,7-422,10)
      (=
       @x1
       (Prims.op_LessThan
        (Pulse.Lib.BoundedIntegers.nat_as_int @x2)
        (Pulse.Lib.BoundedIntegers.nat_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8f325c21defeeb963fe2182ae63ca54f @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_8f325c21defeeb963fe2182ae63ca54f))
  :named refinement_interpretation_Tm_refine_8f325c21defeeb963fe2182ae63ca54f))
; haseq for Tm_refine_8f325c21defeeb963fe2182ae63ca54f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8f325c21defeeb963fe2182ae63ca54f @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8f325c21defeeb963fe2182ae63ca54f @x0 @x1))))
    :qid haseqTm_refine_8f325c21defeeb963fe2182ae63ca54f))
  :named haseqTm_refine_8f325c21defeeb963fe2182ae63ca54f))
; x: fits_t (fun x -> x >= 0) -> y: fits_t (fun x -> x >= 0)   -> b: bool{b = (nat_as_int x < nat_as_int y)}
(declare-fun Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca () Term)
; kinding_Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca (Tm_type U_zero))
  :named kinding_Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-31,52); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca))
; interpretation_Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-31,52); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-31,52); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_8f325c21defeeb963fe2182ae63ca54f @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-31,52); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca))












(declare-fun Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c))
  :named refinement_kinding_Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Prims.fst(422,7-422,10)
      (=
       @x1
       (Prims.op_LessThanOrEqual
        (Pulse.Lib.BoundedIntegers.nat_as_int @x2)
        (Pulse.Lib.BoundedIntegers.nat_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c))
  :named refinement_interpretation_Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c))
; haseq for Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c @x0 @x1))))
    :qid haseqTm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c))
  :named haseqTm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c))
; x: fits_t (fun x -> x >= 0) -> y: fits_t (fun x -> x >= 0)   -> b: bool{b = (nat_as_int x <= nat_as_int y)}
(declare-fun Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df () Term)
; kinding_Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df (Tm_type U_zero))
  :named kinding_Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-32,54); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df))
; interpretation_Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-32,54); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-32,54); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-32,54); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df))












(declare-fun Tm_refine_311b5459107b3c75e86ae52f1adb1048 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_311b5459107b3c75e86ae52f1adb1048 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_311b5459107b3c75e86ae52f1adb1048 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_311b5459107b3c75e86ae52f1adb1048))
  :named refinement_kinding_Tm_refine_311b5459107b3c75e86ae52f1adb1048))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_311b5459107b3c75e86ae52f1adb1048 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Prims.fst(422,7-422,10)
      (=
       @x1
       (Prims.op_GreaterThan
        (Pulse.Lib.BoundedIntegers.nat_as_int @x2)
        (Pulse.Lib.BoundedIntegers.nat_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_311b5459107b3c75e86ae52f1adb1048 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_311b5459107b3c75e86ae52f1adb1048))
  :named refinement_interpretation_Tm_refine_311b5459107b3c75e86ae52f1adb1048))
; haseq for Tm_refine_311b5459107b3c75e86ae52f1adb1048
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_311b5459107b3c75e86ae52f1adb1048 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_311b5459107b3c75e86ae52f1adb1048 @x0 @x1))))
    :qid haseqTm_refine_311b5459107b3c75e86ae52f1adb1048))
  :named haseqTm_refine_311b5459107b3c75e86ae52f1adb1048))
; x: fits_t (fun x -> x >= 0) -> y: fits_t (fun x -> x >= 0)   -> b: bool{b = (nat_as_int x > nat_as_int y)}
(declare-fun Tm_arrow_e070cbaef871813662950e737144c003 () Term)
; kinding_Tm_arrow_e070cbaef871813662950e737144c003
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_e070cbaef871813662950e737144c003 (Tm_type U_zero))
  :named kinding_Tm_arrow_e070cbaef871813662950e737144c003))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-33,52); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_e070cbaef871813662950e737144c003)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_e070cbaef871813662950e737144c003))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_e070cbaef871813662950e737144c003))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_e070cbaef871813662950e737144c003))
; interpretation_Tm_arrow_e070cbaef871813662950e737144c003
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-33,52); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_e070cbaef871813662950e737144c003)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-33,52); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_311b5459107b3c75e86ae52f1adb1048 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e070cbaef871813662950e737144c003.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-33,52); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e070cbaef871813662950e737144c003.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_e070cbaef871813662950e737144c003))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e070cbaef871813662950e737144c003))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e070cbaef871813662950e737144c003))












(declare-fun Tm_refine_759bbd4824b629832769fbac42e8c7ea (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_759bbd4824b629832769fbac42e8c7ea @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_759bbd4824b629832769fbac42e8c7ea @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_759bbd4824b629832769fbac42e8c7ea))
  :named refinement_kinding_Tm_refine_759bbd4824b629832769fbac42e8c7ea))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_759bbd4824b629832769fbac42e8c7ea @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Prims.fst(422,7-422,10)
      (=
       @x1
       (Prims.op_GreaterThanOrEqual
        (Pulse.Lib.BoundedIntegers.nat_as_int @x2)
        (Pulse.Lib.BoundedIntegers.nat_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_759bbd4824b629832769fbac42e8c7ea @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_759bbd4824b629832769fbac42e8c7ea))
  :named refinement_interpretation_Tm_refine_759bbd4824b629832769fbac42e8c7ea))
; haseq for Tm_refine_759bbd4824b629832769fbac42e8c7ea
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_759bbd4824b629832769fbac42e8c7ea @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_759bbd4824b629832769fbac42e8c7ea @x0 @x1))))
    :qid haseqTm_refine_759bbd4824b629832769fbac42e8c7ea))
  :named haseqTm_refine_759bbd4824b629832769fbac42e8c7ea))
; x: fits_t (fun x -> x >= 0) -> y: fits_t (fun x -> x >= 0)   -> b: bool{b = (nat_as_int x >= nat_as_int y)}
(declare-fun Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c () Term)
; kinding_Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c (Tm_type U_zero))
  :named kinding_Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-34,54); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c))
; interpretation_Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-34,54); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-34,54); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_759bbd4824b629832769fbac42e8c7ea @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-34,54); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c))

































(declare-fun Tm_refine_e96d358dffd5a8611ca1aef962746340 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e96d358dffd5a8611ca1aef962746340 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e96d358dffd5a8611ca1aef962746340 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e96d358dffd5a8611ca1aef962746340))
  :named refinement_kinding_Tm_refine_e96d358dffd5a8611ca1aef962746340))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e96d358dffd5a8611ca1aef962746340 @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
      ;; def=Pulse.Lib.BoundedIntegers.fst(35,114-35,130); use=Prims.fst(422,7-422,10)
      (=
       (Pulse.Lib.BoundedIntegers.nat_as_int @x1)
       (Prims.op_Modulus
        (Pulse.Lib.BoundedIntegers.nat_as_int @x2)
        (Pulse.Lib.BoundedIntegers.nat_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e96d358dffd5a8611ca1aef962746340 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_e96d358dffd5a8611ca1aef962746340))
  :named refinement_interpretation_Tm_refine_e96d358dffd5a8611ca1aef962746340))
; haseq for Tm_refine_e96d358dffd5a8611ca1aef962746340
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e96d358dffd5a8611ca1aef962746340 @x0 @x1)))
     (Valid
      (Prims.hasEq U_zero (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e96d358dffd5a8611ca1aef962746340 @x0 @x1))))
    :qid haseqTm_refine_e96d358dffd5a8611ca1aef962746340))
  :named haseqTm_refine_e96d358dffd5a8611ca1aef962746340))

; x: fits_t (fun x -> x >= 0) -> y: fits_t (fun x -> x >= 0) -> Pure (fits_t (fun x -> x >= 0))
(declare-fun Tm_arrow_ccf55e3b02a425ddbf4fe334e2c4adcb () Term)
; kinding_Tm_arrow_ccf55e3b02a425ddbf4fe334e2c4adcb
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_ccf55e3b02a425ddbf4fe334e2c4adcb (Tm_type U_zero))
  :named kinding_Tm_arrow_ccf55e3b02a425ddbf4fe334e2c4adcb))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_ccf55e3b02a425ddbf4fe334e2c4adcb)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_ccf55e3b02a425ddbf4fe334e2c4adcb))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_ccf55e3b02a425ddbf4fe334e2c4adcb))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_ccf55e3b02a425ddbf4fe334e2c4adcb))
; interpretation_Tm_arrow_ccf55e3b02a425ddbf4fe334e2c4adcb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_ccf55e3b02a425ddbf4fe334e2c4adcb)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(35,44-35,74); use=Prims.fst(422,7-422,10)
          (> (BoxInt_proj_0 (Pulse.Lib.BoundedIntegers.nat_as_int @x2)) (BoxInt_proj_0 (BoxInt 0)))
          ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (Prims.op_Modulus
              (Pulse.Lib.BoundedIntegers.nat_as_int @x1)
              (Pulse.Lib.BoundedIntegers.nat_as_int @x2)))
            (BoxInt 0)))
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_e96d358dffd5a8611ca1aef962746340 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_ccf55e3b02a425ddbf4fe334e2c4adcb.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_ccf55e3b02a425ddbf4fe334e2c4adcb.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_ccf55e3b02a425ddbf4fe334e2c4adcb))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_ccf55e3b02a425ddbf4fe334e2c4adcb))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_ccf55e3b02a425ddbf4fe334e2c4adcb))

































(declare-fun Tm_refine_4a15d6d3800bf5357a96386f8dc7310e (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_4a15d6d3800bf5357a96386f8dc7310e @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4a15d6d3800bf5357a96386f8dc7310e @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4a15d6d3800bf5357a96386f8dc7310e))
  :named refinement_kinding_Tm_refine_4a15d6d3800bf5357a96386f8dc7310e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4a15d6d3800bf5357a96386f8dc7310e @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
      ;; def=Pulse.Lib.BoundedIntegers.fst(36,92-36,108); use=Prims.fst(422,7-422,10)
      (=
       (Pulse.Lib.BoundedIntegers.nat_as_int @x1)
       (Prims.op_Division
        (Pulse.Lib.BoundedIntegers.nat_as_int @x2)
        (Pulse.Lib.BoundedIntegers.nat_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4a15d6d3800bf5357a96386f8dc7310e @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_4a15d6d3800bf5357a96386f8dc7310e))
  :named refinement_interpretation_Tm_refine_4a15d6d3800bf5357a96386f8dc7310e))
; haseq for Tm_refine_4a15d6d3800bf5357a96386f8dc7310e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4a15d6d3800bf5357a96386f8dc7310e @x0 @x1)))
     (Valid
      (Prims.hasEq U_zero (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4a15d6d3800bf5357a96386f8dc7310e @x0 @x1))))
    :qid haseqTm_refine_4a15d6d3800bf5357a96386f8dc7310e))
  :named haseqTm_refine_4a15d6d3800bf5357a96386f8dc7310e))

; x: fits_t (fun x -> x >= 0) -> y: fits_t (fun x -> x >= 0) -> Pure (fits_t (fun x -> x >= 0))
(declare-fun Tm_arrow_c9198948e366b3c8dba1b192df27be53 () Term)
; kinding_Tm_arrow_c9198948e366b3c8dba1b192df27be53
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_c9198948e366b3c8dba1b192df27be53 (Tm_type U_zero))
  :named kinding_Tm_arrow_c9198948e366b3c8dba1b192df27be53))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_c9198948e366b3c8dba1b192df27be53)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_c9198948e366b3c8dba1b192df27be53))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_c9198948e366b3c8dba1b192df27be53))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_c9198948e366b3c8dba1b192df27be53))
; interpretation_Tm_arrow_c9198948e366b3c8dba1b192df27be53
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_c9198948e366b3c8dba1b192df27be53)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(36,44-36,52); use=Prims.fst(422,7-422,10)
          (not (= (Pulse.Lib.BoundedIntegers.nat_as_int @x2) (BoxInt 0)))
          ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (Prims.op_Division
              (Pulse.Lib.BoundedIntegers.nat_as_int @x1)
              (Pulse.Lib.BoundedIntegers.nat_as_int @x2)))
            (BoxInt 0)))
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_4a15d6d3800bf5357a96386f8dc7310e @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_c9198948e366b3c8dba1b192df27be53.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_c9198948e366b3c8dba1b192df27be53.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_c9198948e366b3c8dba1b192df27be53))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_c9198948e366b3c8dba1b192df27be53))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_c9198948e366b3c8dba1b192df27be53))










(declare-fun Tm_abs_2e99e112d110f73cc35ac1260610c953 () Term)
; tot_fun_Tm_abs_2e99e112d110f73cc35ac1260610c953
;;; Fact-ids: 
(assert
 (! (and
   (IsTotFun Tm_abs_2e99e112d110f73cc35ac1260610c953)
   ;; def=Pulse.Lib.BoundedIntegers.fst(203,24-203,45); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_2e99e112d110f73cc35ac1260610c953 @x0))
     :pattern ((ApplyTT Tm_abs_2e99e112d110f73cc35ac1260610c953 @x0))
     :qid tot_fun_Tm_abs_2e99e112d110f73cc35ac1260610c953)))
  :named tot_fun_Tm_abs_2e99e112d110f73cc35ac1260610c953))
; interpretation_Tm_abs_2e99e112d110f73cc35ac1260610c953
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(203,24-203,45); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_2e99e112d110f73cc35ac1260610c953 @x0) @x1)
     (Prims.op_Division @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_2e99e112d110f73cc35ac1260610c953 @x0) @x1))
    :qid interpretation_Tm_abs_2e99e112d110f73cc35ac1260610c953))
  :named interpretation_Tm_abs_2e99e112d110f73cc35ac1260610c953))






(declare-fun Tm_abs_fa4e6da948e882742302afce290f536a () Term)
; tot_fun_Tm_abs_fa4e6da948e882742302afce290f536a
;;; Fact-ids: 
(assert
 (! (and
   (IsTotFun Tm_abs_fa4e6da948e882742302afce290f536a)
   ;; def=Pulse.Lib.BoundedIntegers.fst(202,24-202,44); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_fa4e6da948e882742302afce290f536a @x0))
     :pattern ((ApplyTT Tm_abs_fa4e6da948e882742302afce290f536a @x0))
     :qid tot_fun_Tm_abs_fa4e6da948e882742302afce290f536a)))
  :named tot_fun_Tm_abs_fa4e6da948e882742302afce290f536a))
; interpretation_Tm_abs_fa4e6da948e882742302afce290f536a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(202,24-202,44); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_fa4e6da948e882742302afce290f536a @x0) @x1)
     (Prims.op_Modulus @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_fa4e6da948e882742302afce290f536a @x0) @x1))
    :qid interpretation_Tm_abs_fa4e6da948e882742302afce290f536a))
  :named interpretation_Tm_abs_fa4e6da948e882742302afce290f536a))














(declare-fun Tm_abs_762d21491f530fe44e2730f05c87c756 () Term)
; typing_Tm_abs_762d21491f530fe44e2730f05c87c756
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_762d21491f530fe44e2730f05c87c756 Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c)
  :named typing_Tm_abs_762d21491f530fe44e2730f05c87c756))
; interpretation_Tm_abs_762d21491f530fe44e2730f05c87c756
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(201,25-201,56); use=Pulse.Lib.BoundedIntegers.fst(201,25-201,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_762d21491f530fe44e2730f05c87c756 @x0) @x1)
     (Prims.op_GreaterThanOrEqual @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_762d21491f530fe44e2730f05c87c756 @x0) @x1))
    :qid interpretation_Tm_abs_762d21491f530fe44e2730f05c87c756))
  :named interpretation_Tm_abs_762d21491f530fe44e2730f05c87c756))














(declare-fun Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc () Term)
; typing_Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc Tm_arrow_e070cbaef871813662950e737144c003)
  :named typing_Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc))
; interpretation_Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(200,24-200,48); use=Pulse.Lib.BoundedIntegers.fst(200,24-200,48)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc @x0) @x1)
     (Prims.op_GreaterThan @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc @x0) @x1))
    :qid interpretation_Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc))
  :named interpretation_Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc))














(declare-fun Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6 () Term)
; typing_Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6 Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df)
  :named typing_Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6))
; interpretation_Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(199,25-199,53); use=Pulse.Lib.BoundedIntegers.fst(199,25-199,53)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6 @x0) @x1)
     (Prims.op_LessThanOrEqual @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6 @x0) @x1))
    :qid interpretation_Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6))
  :named interpretation_Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6))














(declare-fun Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e () Term)
; typing_Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca)
  :named typing_Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e))
; interpretation_Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(198,24-198,45); use=Pulse.Lib.BoundedIntegers.fst(198,24-198,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e @x0) @x1)
     (Prims.op_LessThan @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e @x0) @x1))
    :qid interpretation_Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e))
  :named interpretation_Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e))






(declare-fun Tm_abs_156bcfbd330354deb9c628f93be7b5a3 () Term)
; tot_fun_Tm_abs_156bcfbd330354deb9c628f93be7b5a3
;;; Fact-ids: 
(assert
 (! (and
   (IsTotFun Tm_abs_156bcfbd330354deb9c628f93be7b5a3)
   ;; def=Pulse.Lib.BoundedIntegers.fst(197,24-197,48); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_156bcfbd330354deb9c628f93be7b5a3 @x0))
     :pattern ((ApplyTT Tm_abs_156bcfbd330354deb9c628f93be7b5a3 @x0))
     :qid tot_fun_Tm_abs_156bcfbd330354deb9c628f93be7b5a3)))
  :named tot_fun_Tm_abs_156bcfbd330354deb9c628f93be7b5a3))
; interpretation_Tm_abs_156bcfbd330354deb9c628f93be7b5a3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(197,24-197,48); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_156bcfbd330354deb9c628f93be7b5a3 @x0) @x1)
     (Prims.op_Subtraction @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_156bcfbd330354deb9c628f93be7b5a3 @x0) @x1))
    :qid interpretation_Tm_abs_156bcfbd330354deb9c628f93be7b5a3))
  :named interpretation_Tm_abs_156bcfbd330354deb9c628f93be7b5a3))






(declare-fun Tm_abs_916d0202de9e2aa075448cec7ab25859 () Term)
; tot_fun_Tm_abs_916d0202de9e2aa075448cec7ab25859
;;; Fact-ids: 
(assert
 (! (and
   (IsTotFun Tm_abs_916d0202de9e2aa075448cec7ab25859)
   ;; def=Pulse.Lib.BoundedIntegers.fst(196,24-196,45); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_916d0202de9e2aa075448cec7ab25859 @x0))
     :pattern ((ApplyTT Tm_abs_916d0202de9e2aa075448cec7ab25859 @x0))
     :qid tot_fun_Tm_abs_916d0202de9e2aa075448cec7ab25859)))
  :named tot_fun_Tm_abs_916d0202de9e2aa075448cec7ab25859))
; interpretation_Tm_abs_916d0202de9e2aa075448cec7ab25859
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(196,24-196,45); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_916d0202de9e2aa075448cec7ab25859 @x0) @x1)
     (Prims.op_Addition @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_916d0202de9e2aa075448cec7ab25859 @x0) @x1))
    :qid interpretation_Tm_abs_916d0202de9e2aa075448cec7ab25859))
  :named interpretation_Tm_abs_916d0202de9e2aa075448cec7ab25859))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.nat_as_int@tok))
  :named @kick_partial_app_b895ed9477dc771794b40398536b276e))



; Encoding query formula : Prims.hasEq (Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)) /\
; (forall (return_val: Prims.eqtype).
;     return_val == Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0) ==>
;     (forall (x: Prims.int). x >= 0 ==> x >= 0) /\
;     (forall (any_result: (x: Prims.nat -> Prims.int)).
;         Pulse.Lib.BoundedIntegers.nat_as_int == any_result ==>
;         (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0))
;             (y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;             (* - Could not prove post-condition *)
;             forall (p: Prims.pure_post (Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0))).
;               Pulse.Lib.BoundedIntegers.nat_as_int x + Pulse.Lib.BoundedIntegers.nat_as_int y >= 0 /\
;               (forall (pure_result: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;                   Pulse.Lib.BoundedIntegers.nat_as_int pure_result ==
;                   Pulse.Lib.BoundedIntegers.nat_as_int x + Pulse.Lib.BoundedIntegers.nat_as_int y ==>
;                   p pure_result) ==>
;               x + y >= 0 /\
;               (forall (return_val: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;                   return_val == x + y ==> p return_val)) /\
;         (forall (any_result:
;             (
;                   x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0) ->
;                   y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)
;                 -> Prims.Pure (Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)))).
;             (fun x y -> x + y) == any_result ==>
;             (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0))
;                 (y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;                 (* - Could not prove post-condition *)
;                 forall (p: Prims.pure_post (Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0))).
;                   Pulse.Lib.BoundedIntegers.nat_as_int x - Pulse.Lib.BoundedIntegers.nat_as_int y >=
;                   0 /\
;                   (forall (pure_result: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;                       Pulse.Lib.BoundedIntegers.nat_as_int pure_result ==
;                       Pulse.Lib.BoundedIntegers.nat_as_int x -
;                       Pulse.Lib.BoundedIntegers.nat_as_int y ==>
;                       p pure_result) ==>
;                   x - y >= 0 /\
;                   (forall (return_val: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;                       return_val == x - y ==> p return_val)) /\
;             (forall (any_result:
;                 (
;                       x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0) ->
;                       y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)
;                     -> Prims.Pure (Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)))).
;                 (fun x y -> x - y) == any_result ==>
;                 (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0))
;                     (y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;                     (* - Could not prove post-condition *)
;                     x < y =
;                     (Pulse.Lib.BoundedIntegers.nat_as_int x < Pulse.Lib.BoundedIntegers.nat_as_int y)
;                 ) /\
;                 (forall (any_result:
;                     (
;                           x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0) ->
;                           y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)
;                         -> b:
;                           Prims.bool
;                             { b =
;                               (Pulse.Lib.BoundedIntegers.nat_as_int x <
;                               Pulse.Lib.BoundedIntegers.nat_as_int y) })).
;                     (fun x y -> x < y) == any_result ==>
;                     (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0))
;                         (y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;                         (* - Could not prove post-condition *)
;                         x <= y =
;                         (Pulse.Lib.BoundedIntegers.nat_as_int x <=
;                         Pulse.Lib.BoundedIntegers.nat_as_int y)) /\
;                     (forall (any_result:
;                         (
;                               x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0) ->
;                               y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)
;                             -> b:
;                               Prims.bool
;                                 { b =
;                                   (Pulse.Lib.BoundedIntegers.nat_as_int x <=
;                                   Pulse.Lib.BoundedIntegers.nat_as_int y) })).
;                         (fun x y -> x <= y) == any_result ==>
;                         (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0))
;                             (y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;                             (* - Could not prove post-condition *)
;                             x > y =
;                             (Pulse.Lib.BoundedIntegers.nat_as_int x >
;                             Pulse.Lib.BoundedIntegers.nat_as_int y)) /\
;                         (forall (any_result:
;                             (
;                                   x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0) ->
;                                   y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)
;                                 -> b:
;                                   Prims.bool
;                                     { b =
;                                       (Pulse.Lib.BoundedIntegers.nat_as_int x >
;                                       Pulse.Lib.BoundedIntegers.nat_as_int y) })).
;                             (fun x y -> x > y) == any_result ==>
;                             (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0))
;                                 (y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;                                 (* - Could not prove post-condition *)
;                                 x >= y =
;                                 (Pulse.Lib.BoundedIntegers.nat_as_int x >=
;                                 Pulse.Lib.BoundedIntegers.nat_as_int y)) /\
;                             (forall (any_result:
;                                 (
;                                       x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0) ->
;                                       y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)
;                                     -> b:
;                                       Prims.bool
;                                         { b =
;                                           (Pulse.Lib.BoundedIntegers.nat_as_int x >=
;                                           Pulse.Lib.BoundedIntegers.nat_as_int y) })).
;                                 (fun x y -> x >= y) == any_result ==>
;                                 (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0))
;                                     (y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;                                     (* - Could not prove post-condition *)
;                                     forall (p:
;                                       Prims.pure_post (Pulse.Lib.BoundedIntegers.fits_t (fun x ->
;                                                 x >= 0))).
;                                       Pulse.Lib.BoundedIntegers.nat_as_int y > 0 /\
;                                       Pulse.Lib.BoundedIntegers.nat_as_int x %
;                                       Pulse.Lib.BoundedIntegers.nat_as_int y >=
;                                       0 /\
;                                       (forall (pure_result:
;                                           Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;                                           Pulse.Lib.BoundedIntegers.nat_as_int pure_result ==
;                                           Pulse.Lib.BoundedIntegers.nat_as_int x %
;                                           Pulse.Lib.BoundedIntegers.nat_as_int y ==>
;                                           p pure_result) ==>
;                                       (y >= 0 ==> y <> 0) /\
;                                       (forall (any_result:
;                                           Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;                                           y == any_result ==>
;                                           (forall (any_result: Prims.int).
;                                               x % y == any_result ==>
;                                               x % y >= 0 /\
;                                               (forall (return_val:
;                                                   Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0))
;                                                 .
;                                                   return_val == x % y ==>
;                                                   return_val == x % y ==>
;                                                   (forall (return_val:
;                                                       Pulse.Lib.BoundedIntegers.fits_t (fun x ->
;                                                             x >= 0)).
;                                                       return_val == return_val ==> p return_val))))) /\
;                                 (forall (any_result:
;                                     (
;                                           x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0) ->
;                                           y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)
;                                         -> Prims.Pure
;                                           (Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)))).
;                                     (fun x y -> x % y) == any_result ==>
;                                     (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0))
;                                         (y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;                                         (* - Could not prove post-condition *)
;                                         forall (p:
;                                           Prims.pure_post (Pulse.Lib.BoundedIntegers.fits_t (fun
;                                                     x
;                                                     ->
;                                                     x >= 0))).
;                                           Pulse.Lib.BoundedIntegers.nat_as_int y <> 0 /\
;                                           Pulse.Lib.BoundedIntegers.nat_as_int x /
;                                           Pulse.Lib.BoundedIntegers.nat_as_int y >=
;                                           0 /\
;                                           (forall (pure_result:
;                                               Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;                                               Pulse.Lib.BoundedIntegers.nat_as_int pure_result ==
;                                               Pulse.Lib.BoundedIntegers.nat_as_int x /
;                                               Pulse.Lib.BoundedIntegers.nat_as_int y ==>
;                                               p pure_result) ==>
;                                           (y >= 0 ==> y <> 0) /\
;                                           (forall (any_result:
;                                               Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;                                               y == any_result ==>
;                                               (forall (any_result: Prims.int).
;                                                   x / y == any_result ==>
;                                                   x / y >= 0 /\
;                                                   (forall (return_val:
;                                                       Pulse.Lib.BoundedIntegers.fits_t (fun x ->
;                                                             x >= 0)).
;                                                       return_val == x / y ==>
;                                                       return_val == x / y ==>
;                                                       (forall (return_val:
;                                                           Pulse.Lib.BoundedIntegers.fits_t (fun x ->
;                                                                 x >= 0)).
;                                                           return_val == return_val ==> p return_val)
;                                                   )))) /\
;                                     (forall (any_result:
;                                         (
;                                               x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0) ->
;                                               y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)
;                                             -> Prims.Pure
;                                               (Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0))))
;                                       .
;                                         (fun x y -> x / y) == any_result ==>
;                                         (forall (x:
;                                             Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0)).
;                                             {:pattern Pulse.Lib.BoundedIntegers.nat_as_int x}
;                                             Pulse.Lib.BoundedIntegers.nat_as_int x >= 0)))))))))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bounded_int_nat’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
   (and
    ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.BoundedIntegers.fst(195,18-195,19)
    (or
     label_1
     ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.BoundedIntegers.fst(195,18-195,19)
     (Valid
      ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.BoundedIntegers.fst(195,18-195,19)
      (Prims.hasEq U_zero (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))))
    ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.eqtype)
        ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
        (= @x0 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
       ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
       (and
        ;; def=Pulse.Lib.BoundedIntegers.fst(194,8-194,18); use=Pulse.Lib.BoundedIntegers.fst(194,8-194,18)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 Prims.int)
            ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(194,8-194,18)
            (BoxBool_proj_0
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
                (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
               @x1)
              (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.BoundedIntegers.fst(194,8-194,18)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.BoundedIntegers.fst(194,8-194,18)
            (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))
        ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 Tm_arrow_fc34ca66de2f262c06145b17fb7ed6cb)
            ;; def=Pulse.Lib.BoundedIntegers.fst(27,4-194,18); use=Pulse.Lib.BoundedIntegers.fst(27,4-194,18)
            (= Pulse.Lib.BoundedIntegers.nat_as_int@tok @x1))
           ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
           (and
            (forall ((@x2 Term) (@x3 Term))
             (! (implies
               (and
                (HasType
                 @x2
                 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
                (HasType
                 @x3
                 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
               ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType
                    @x4
                    (Prims.pure_post
                     U_zero
                     (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
                   ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
                   (BoxBool_proj_0
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
                       (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                      (Prims.op_Addition
                       (Pulse.Lib.BoundedIntegers.nat_as_int @x2)
                       (Pulse.Lib.BoundedIntegers.nat_as_int @x3)))
                     (BoxInt 0)))
                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (or
                        label_3
                        (HasType
                         @x5
                         (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
                       ;; def=Pulse.Lib.BoundedIntegers.fst(29,80-29,96); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
                       (or
                        label_4
                        ;; def=Pulse.Lib.BoundedIntegers.fst(29,80-29,96); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
                        (=
                         (Pulse.Lib.BoundedIntegers.nat_as_int @x5)
                         (Prims.op_Addition
                          (Pulse.Lib.BoundedIntegers.nat_as_int @x2)
                          (Pulse.Lib.BoundedIntegers.nat_as_int @x3)))))
                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
                       (ApplyTT @x4 @x5)))
                     :pattern
                      (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
                        (ApplyTT @x4 @x5)))
                     :qid @query.5)))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
                  (and
                   ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
                   (or
                    label_5
                    ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
                    (BoxBool_proj_0
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
                        (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                       (Prims.op_Addition @x2 @x3))
                      (BoxInt 0))))
                   ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType
                        @x5
                        (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
                       ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
                       (= @x5 (Prims.op_Addition @x2 @x3)))
                      ;; def=Prims.fst(322,46-322,58); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
                      (Valid
                       ;; def=Prims.fst(322,46-322,58); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
                       (ApplyTT @x4 @x5)))
                     :qid @query.6))))
                 :qid @query.4)))
              :qid @query.3))
            ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Tm_arrow_0708790d7a6fae02ae8b7165b641ded1)
                ;; def=Pulse.Lib.BoundedIntegers.fst(29,6-196,45); use=Pulse.Lib.BoundedIntegers.fst(29,6-196,45)
                (= Tm_abs_916d0202de9e2aa075448cec7ab25859 @x2))
               ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
               (and
                (forall ((@x3 Term) (@x4 Term))
                 (! (implies
                   (and
                    (HasType
                     @x3
                     (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
                    (HasType
                     @x4
                     (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
                   ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType
                        @x5
                        (Prims.pure_post
                         U_zero
                         (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
                       ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
                       (BoxBool_proj_0
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
                           (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                          (Prims.op_Subtraction
                           (Pulse.Lib.BoundedIntegers.nat_as_int @x3)
                           (Pulse.Lib.BoundedIntegers.nat_as_int @x4)))
                         (BoxInt 0)))
                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (or
                            label_6
                            (HasType
                             @x6
                             (Pulse.Lib.BoundedIntegers.fits_t
                              Tm_abs_6df06731f34ec7aba527547f31b2b983)))
                           ;; def=Pulse.Lib.BoundedIntegers.fst(30,80-30,96); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
                           (or
                            label_7
                            ;; def=Pulse.Lib.BoundedIntegers.fst(30,80-30,96); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
                            (=
                             (Pulse.Lib.BoundedIntegers.nat_as_int @x6)
                             (Prims.op_Subtraction
                              (Pulse.Lib.BoundedIntegers.nat_as_int @x3)
                              (Pulse.Lib.BoundedIntegers.nat_as_int @x4)))))
                          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
                          (Valid
                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
                           (ApplyTT @x5 @x6)))
                         :pattern
                          (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
                           (Valid
                            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
                            (ApplyTT @x5 @x6)))
                         :qid @query.10)))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
                      (and
                       ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
                       (or
                        label_8
                        ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
                        (BoxBool_proj_0
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
                            (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                           (Prims.op_Subtraction @x3 @x4))
                          (BoxInt 0))))
                       ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType
                            @x6
                            (Pulse.Lib.BoundedIntegers.fits_t
                             Tm_abs_6df06731f34ec7aba527547f31b2b983))
                           ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
                           (= @x6 (Prims.op_Subtraction @x3 @x4)))
                          ;; def=Prims.fst(322,46-322,58); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
                          (Valid
                           ;; def=Prims.fst(322,46-322,58); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
                           (ApplyTT @x5 @x6)))
                         :qid @query.11))))
                     :qid @query.9)))
                  :qid @query.8))
                ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 Tm_arrow_a85dbfa0f044776a138e227c7646be2b)
                    ;; def=Pulse.Lib.BoundedIntegers.fst(30,6-197,48); use=Pulse.Lib.BoundedIntegers.fst(30,6-197,48)
                    (= Tm_abs_156bcfbd330354deb9c628f93be7b5a3 @x3))
                   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                   (and
                    (forall ((@x4 Term) (@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x4
                         (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
                        (HasType
                         @x5
                         (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
                       ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Pulse.Lib.BoundedIntegers.fst(198,24-198,45)
                       (or
                        label_9
                        ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Pulse.Lib.BoundedIntegers.fst(198,24-198,45)
                        (=
                         (Prims.op_LessThan @x4 @x5)
                         (Prims.op_LessThan
                          (Pulse.Lib.BoundedIntegers.nat_as_int @x4)
                          (Pulse.Lib.BoundedIntegers.nat_as_int @x5)))))
                      :qid @query.13))
                    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca)
                        ;; def=Pulse.Lib.BoundedIntegers.fst(31,6-198,45); use=Pulse.Lib.BoundedIntegers.fst(31,6-198,45)
                        (= Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e @x4))
                       ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                       (and
                        (forall ((@x5 Term) (@x6 Term))
                         (! (implies
                           (and
                            (HasType
                             @x5
                             (Pulse.Lib.BoundedIntegers.fits_t
                              Tm_abs_6df06731f34ec7aba527547f31b2b983))
                            (HasType
                             @x6
                             (Pulse.Lib.BoundedIntegers.fits_t
                              Tm_abs_6df06731f34ec7aba527547f31b2b983)))
                           ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Pulse.Lib.BoundedIntegers.fst(199,25-199,53)
                           (or
                            label_10
                            ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Pulse.Lib.BoundedIntegers.fst(199,25-199,53)
                            (=
                             (Prims.op_LessThanOrEqual @x5 @x6)
                             (Prims.op_LessThanOrEqual
                              (Pulse.Lib.BoundedIntegers.nat_as_int @x5)
                              (Pulse.Lib.BoundedIntegers.nat_as_int @x6)))))
                          :qid @query.15))
                        ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df)
                            ;; def=Pulse.Lib.BoundedIntegers.fst(32,6-199,53); use=Pulse.Lib.BoundedIntegers.fst(32,6-199,53)
                            (= Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6 @x5))
                           ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                           (and
                            (forall ((@x6 Term) (@x7 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x6
                                 (Pulse.Lib.BoundedIntegers.fits_t
                                  Tm_abs_6df06731f34ec7aba527547f31b2b983))
                                (HasType
                                 @x7
                                 (Pulse.Lib.BoundedIntegers.fits_t
                                  Tm_abs_6df06731f34ec7aba527547f31b2b983)))
                               ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Pulse.Lib.BoundedIntegers.fst(200,24-200,48)
                               (or
                                label_11
                                ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Pulse.Lib.BoundedIntegers.fst(200,24-200,48)
                                (=
                                 (Prims.op_GreaterThan @x6 @x7)
                                 (Prims.op_GreaterThan
                                  (Pulse.Lib.BoundedIntegers.nat_as_int @x6)
                                  (Pulse.Lib.BoundedIntegers.nat_as_int @x7)))))
                              :qid @query.17))
                            ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                            (forall ((@x6 Term))
                             (! (implies
                               (and
                                (HasType @x6 Tm_arrow_e070cbaef871813662950e737144c003)
                                ;; def=Pulse.Lib.BoundedIntegers.fst(33,7-200,48); use=Pulse.Lib.BoundedIntegers.fst(33,7-200,48)
                                (= Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc @x6))
                               ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                               (and
                                (forall ((@x7 Term) (@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x7
                                     (Pulse.Lib.BoundedIntegers.fits_t
                                      Tm_abs_6df06731f34ec7aba527547f31b2b983))
                                    (HasType
                                     @x8
                                     (Pulse.Lib.BoundedIntegers.fits_t
                                      Tm_abs_6df06731f34ec7aba527547f31b2b983)))
                                   ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Pulse.Lib.BoundedIntegers.fst(201,25-201,56)
                                   (or
                                    label_12
                                    ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Pulse.Lib.BoundedIntegers.fst(201,25-201,56)
                                    (=
                                     (Prims.op_GreaterThanOrEqual @x7 @x8)
                                     (Prims.op_GreaterThanOrEqual
                                      (Pulse.Lib.BoundedIntegers.nat_as_int @x7)
                                      (Pulse.Lib.BoundedIntegers.nat_as_int @x8)))))
                                  :qid @query.19))
                                ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                (forall ((@x7 Term))
                                 (! (implies
                                   (and
                                    (HasType @x7 Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c)
                                    ;; def=Pulse.Lib.BoundedIntegers.fst(34,7-201,56); use=Pulse.Lib.BoundedIntegers.fst(34,7-201,56)
                                    (= Tm_abs_762d21491f530fe44e2730f05c87c756 @x7))
                                   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                                   (and
                                    (forall ((@x8 Term) (@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType
                                         @x8
                                         (Pulse.Lib.BoundedIntegers.fits_t
                                          Tm_abs_6df06731f34ec7aba527547f31b2b983))
                                        (HasType
                                         @x9
                                         (Pulse.Lib.BoundedIntegers.fits_t
                                          Tm_abs_6df06731f34ec7aba527547f31b2b983)))
                                       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x10
                                            (Prims.pure_post
                                             U_zero
                                             (Pulse.Lib.BoundedIntegers.fits_t
                                              Tm_abs_6df06731f34ec7aba527547f31b2b983)))
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(35,44-35,74); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                           (>
                                            (BoxInt_proj_0
                                             (Pulse.Lib.BoundedIntegers.nat_as_int @x9))
                                            (BoxInt_proj_0 (BoxInt 0)))
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                           (BoxBool_proj_0
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok
                                                Prims.int)
                                               (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                Dummy_value))
                                              (Prims.op_Modulus
                                               (Pulse.Lib.BoundedIntegers.nat_as_int @x8)
                                               (Pulse.Lib.BoundedIntegers.nat_as_int @x9)))
                                             (BoxInt 0)))
                                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                           (forall ((@x11 Term))
                                            (! (implies
                                              (and
                                               (or
                                                label_13
                                                (HasType
                                                 @x11
                                                 (Pulse.Lib.BoundedIntegers.fits_t
                                                  Tm_abs_6df06731f34ec7aba527547f31b2b983)))
                                               ;; def=Pulse.Lib.BoundedIntegers.fst(35,114-35,130); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                               (or
                                                label_14
                                                ;; def=Pulse.Lib.BoundedIntegers.fst(35,114-35,130); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                                (=
                                                 (Pulse.Lib.BoundedIntegers.nat_as_int @x11)
                                                 (Prims.op_Modulus
                                                  (Pulse.Lib.BoundedIntegers.nat_as_int @x8)
                                                  (Pulse.Lib.BoundedIntegers.nat_as_int @x9)))))
                                              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                              (Valid
                                               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                               (ApplyTT @x10 @x11)))
                                             :pattern
                                              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                               (Valid
                                                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                                (ApplyTT @x10 @x11)))
                                             :qid @query.23)))
                                          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                          (and
                                           (implies
                                            ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(202,43-202,44)
                                            (BoxBool_proj_0
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok
                                                 Prims.int)
                                                (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                 Dummy_value))
                                               @x9)
                                              (BoxInt 0)))
                                            ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.BoundedIntegers.fst(202,43-202,44)
                                            (or
                                             label_15
                                             ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.BoundedIntegers.fst(202,43-202,44)
                                             (not (= @x9 (BoxInt 0)))))
                                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                           (forall ((@x11 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x11
                                                (Pulse.Lib.BoundedIntegers.fits_t
                                                 Tm_abs_6df06731f34ec7aba527547f31b2b983))
                                               ;; def=Pulse.Lib.BoundedIntegers.fst(202,24-202,44); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                               (= @x9 @x11))
                                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                              (forall ((@x12 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x12 Prims.int)
                                                  ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-202,44); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                                  (= (Prims.op_Modulus @x8 @x9) @x12))
                                                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                                 (and
                                                  ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                                  (or
                                                   label_16
                                                   ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                                   (BoxBool_proj_0
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok
                                                        Prims.int)
                                                       (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                        Dummy_value))
                                                      (Prims.op_Modulus @x8 @x9))
                                                     (BoxInt 0))))
                                                  ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                                  (forall ((@x13 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x13
                                                       (Pulse.Lib.BoundedIntegers.fits_t
                                                        Tm_abs_6df06731f34ec7aba527547f31b2b983))
                                                      ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                                      (= @x13 (Prims.op_Modulus @x8 @x9))
                                                      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-202,44); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
                                                      (= @x13 (Prims.op_Modulus @x8 @x9)))
                                                     ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                                     (forall ((@x14 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType
                                                          @x14
                                                          (Pulse.Lib.BoundedIntegers.fits_t
                                                           Tm_abs_6df06731f34ec7aba527547f31b2b983))
                                                         ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                                         (= @x14 @x13))
                                                        ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                        (Valid
                                                         ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                         (ApplyTT @x10 @x14)))
                                                       :qid @query.27)))
                                                    :qid @query.26))))
                                                :qid @query.25)))
                                             :qid @query.24))))
                                         :qid @query.22)))
                                      :qid @query.21))
                                    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                    (forall ((@x8 Term))
                                     (! (implies
                                       (and
                                        (HasType @x8 Tm_arrow_ccf55e3b02a425ddbf4fe334e2c4adcb)
                                        ;; def=Pulse.Lib.BoundedIntegers.fst(35,6-202,44); use=Pulse.Lib.BoundedIntegers.fst(35,6-202,44)
                                        (= Tm_abs_fa4e6da948e882742302afce290f536a @x8))
                                       ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                                       (and
                                        (forall ((@x9 Term) (@x10 Term))
                                         (! (implies
                                           (and
                                            (HasType
                                             @x9
                                             (Pulse.Lib.BoundedIntegers.fits_t
                                              Tm_abs_6df06731f34ec7aba527547f31b2b983))
                                            (HasType
                                             @x10
                                             (Pulse.Lib.BoundedIntegers.fits_t
                                              Tm_abs_6df06731f34ec7aba527547f31b2b983)))
                                           ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                                           (forall ((@x11 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x11
                                                (Prims.pure_post
                                                 U_zero
                                                 (Pulse.Lib.BoundedIntegers.fits_t
                                                  Tm_abs_6df06731f34ec7aba527547f31b2b983)))
                                               ;; def=Pulse.Lib.BoundedIntegers.fst(36,44-36,52); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                               (not
                                                (=
                                                 (Pulse.Lib.BoundedIntegers.nat_as_int @x10)
                                                 (BoxInt 0)))
                                               ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                               (BoxBool_proj_0
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok
                                                    Prims.int)
                                                   (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                    Dummy_value))
                                                  (Prims.op_Division
                                                   (Pulse.Lib.BoundedIntegers.nat_as_int @x9)
                                                   (Pulse.Lib.BoundedIntegers.nat_as_int @x10)))
                                                 (BoxInt 0)))
                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                               (forall ((@x12 Term))
                                                (! (implies
                                                  (and
                                                   (or
                                                    label_17
                                                    (HasType
                                                     @x12
                                                     (Pulse.Lib.BoundedIntegers.fits_t
                                                      Tm_abs_6df06731f34ec7aba527547f31b2b983)))
                                                   ;; def=Pulse.Lib.BoundedIntegers.fst(36,92-36,108); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                                   (or
                                                    label_18
                                                    ;; def=Pulse.Lib.BoundedIntegers.fst(36,92-36,108); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                                    (=
                                                     (Pulse.Lib.BoundedIntegers.nat_as_int @x12)
                                                     (Prims.op_Division
                                                      (Pulse.Lib.BoundedIntegers.nat_as_int @x9)
                                                      (Pulse.Lib.BoundedIntegers.nat_as_int @x10)))))
                                                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                                  (Valid
                                                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                                   (ApplyTT @x11 @x12)))
                                                 :pattern
                                                  (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                                   (Valid
                                                    ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                                    (ApplyTT @x11 @x12)))
                                                 :qid @query.31)))
                                              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                              (and
                                               (implies
                                                ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(203,44-203,45)
                                                (BoxBool_proj_0
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok
                                                     Prims.int)
                                                    (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                     Dummy_value))
                                                   @x10)
                                                  (BoxInt 0)))
                                                ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.BoundedIntegers.fst(203,44-203,45)
                                                (or
                                                 label_19
                                                 ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.BoundedIntegers.fst(203,44-203,45)
                                                 (not (= @x10 (BoxInt 0)))))
                                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                               (forall ((@x12 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x12
                                                    (Pulse.Lib.BoundedIntegers.fits_t
                                                     Tm_abs_6df06731f34ec7aba527547f31b2b983))
                                                   ;; def=Pulse.Lib.BoundedIntegers.fst(203,24-203,45); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                                   (= @x10 @x12))
                                                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                                  (forall ((@x13 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x13 Prims.int)
                                                      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-203,45); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                                      (= (Prims.op_Division @x9 @x10) @x13))
                                                     ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                                     (and
                                                      ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                                      (or
                                                       label_20
                                                       ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                                       (BoxBool_proj_0
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok
                                                            Prims.int)
                                                           (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                            Dummy_value))
                                                          (Prims.op_Division @x9 @x10))
                                                         (BoxInt 0))))
                                                      ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                                      (forall ((@x14 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType
                                                           @x14
                                                           (Pulse.Lib.BoundedIntegers.fits_t
                                                            Tm_abs_6df06731f34ec7aba527547f31b2b983))
                                                          ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                                          (= @x14 (Prims.op_Division @x9 @x10))
                                                          ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-203,45); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
                                                          (= @x14 (Prims.op_Division @x9 @x10)))
                                                         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                                         (forall ((@x15 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType
                                                              @x15
                                                              (Pulse.Lib.BoundedIntegers.fits_t
                                                               Tm_abs_6df06731f34ec7aba527547f31b2b983))
                                                             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                                             (= @x15 @x14))
                                                            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                            (Valid
                                                             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                             (ApplyTT @x11 @x15)))
                                                           :qid @query.35)))
                                                        :qid @query.34))))
                                                    :qid @query.33)))
                                                 :qid @query.32))))
                                             :qid @query.30)))
                                          :qid @query.29))
                                        ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                        (forall ((@x9 Term))
                                         (! (implies
                                           (and
                                            (HasType @x9 Tm_arrow_c9198948e366b3c8dba1b192df27be53)
                                            ;; def=Pulse.Lib.BoundedIntegers.fst(36,6-203,45); use=Pulse.Lib.BoundedIntegers.fst(36,6-203,45)
                                            (= Tm_abs_2e99e112d110f73cc35ac1260610c953 @x9))
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(38,23-40,5); use=Pulse.Lib.BoundedIntegers.fst(204,17-204,19)
                                           (forall ((@x10 Term))
                                            (! (implies
                                              (HasType
                                               @x10
                                               (Pulse.Lib.BoundedIntegers.fits_t
                                                Tm_abs_6df06731f34ec7aba527547f31b2b983))
                                              ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(204,17-204,19)
                                              (or
                                               label_21
                                               ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(204,17-204,19)
                                               (BoxBool_proj_0
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok
                                                    Prims.int)
                                                   (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                    Dummy_value))
                                                  (Pulse.Lib.BoundedIntegers.nat_as_int @x10))
                                                 (BoxInt 0)))))
                                             :pattern ((Pulse.Lib.BoundedIntegers.nat_as_int @x10))
                                             :qid @query.37)))
                                          :qid @query.36))))
                                      :qid @query.28))))
                                  :qid @query.20))))
                              :qid @query.18))))
                          :qid @query.16))))
                      :qid @query.14))))
                  :qid @query.12))))
              :qid @query.7))))
          :qid @query.2))))
      :qid @query))))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_21")
(echo "label_20")
(echo "label_19")
(echo "label_18")
(echo "label_17")
(echo "label_16")
(echo "label_15")
(echo "label_14")
(echo "label_13")
(echo "label_12")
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

; QUERY ID: (Pulse.Lib.BoundedIntegers.bounded_int_nat, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.BoundedIntegers.bounded_int_nat (Dummy_sort) Term)
(declare-fun Tm_abs_156bcfbd330354deb9c628f93be7b5a3 () Term)
(declare-fun Tm_abs_2e99e112d110f73cc35ac1260610c953 () Term)
(declare-fun Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6 () Term)
(declare-fun Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e () Term)
(declare-fun Tm_abs_6df06731f34ec7aba527547f31b2b983 () Term)
(declare-fun Tm_abs_762d21491f530fe44e2730f05c87c756 () Term)
(declare-fun Tm_abs_916d0202de9e2aa075448cec7ab25859 () Term)
(declare-fun Tm_abs_a12595d5a2865717b0663cfbc8ba4666 () Term)
(declare-fun Tm_abs_fa4e6da948e882742302afce290f536a () Term)
(declare-fun Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc () Term)
; x: fits_t (fun x -> x >= 0) -> y: fits_t (fun x -> x >= 0)   -> b: bool{b = (nat_as_int x >= nat_as_int y)}
(declare-fun Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c () Term)
; x: fits_t (fun x -> x >= 0) -> y: fits_t (fun x -> x >= 0)   -> b: bool{b = (nat_as_int x < nat_as_int y)}
(declare-fun Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca () Term)
; x: fits_t (fun x -> x >= 0) -> y: fits_t (fun x -> x >= 0)   -> b: bool{b = (nat_as_int x > nat_as_int y)}
(declare-fun Tm_arrow_e070cbaef871813662950e737144c003 () Term)
; x: fits_t (fun x -> x >= 0) -> y: fits_t (fun x -> x >= 0)   -> b: bool{b = (nat_as_int x <= nat_as_int y)}
(declare-fun Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df () Term)
; x: fits_t (fun x -> x >= 0) -> Prims.GTot (fits_t (fun x -> x >= 0))
(declare-fun Tm_ghost_arrow_29a097b3867dea8c69df1b35ded42627 () Term)
(declare-fun Tm_refine_311b5459107b3c75e86ae52f1adb1048 (Term Term) Term)
(declare-fun Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c (Term Term) Term)
(declare-fun Tm_refine_759bbd4824b629832769fbac42e8c7ea (Term Term) Term)
(declare-fun Tm_refine_8f325c21defeeb963fe2182ae63ca54f (Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.nat_as_int@tok))
  :named @kick_partial_app_b895ed9477dc771794b40398536b276e))
; interpretation_Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-34,54); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-34,54); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_759bbd4824b629832769fbac42e8c7ea @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-34,54); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c))
; interpretation_Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-31,52); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-31,52); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_8f325c21defeeb963fe2182ae63ca54f @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-31,52); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca))
; interpretation_Tm_arrow_e070cbaef871813662950e737144c003
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-33,52); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_e070cbaef871813662950e737144c003)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-33,52); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_311b5459107b3c75e86ae52f1adb1048 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e070cbaef871813662950e737144c003.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-33,52); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e070cbaef871813662950e737144c003.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_e070cbaef871813662950e737144c003))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e070cbaef871813662950e737144c003))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e070cbaef871813662950e737144c003))
; interpretation_Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-32,54); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-32,54); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-32,54); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df))
; interpretation_Tm_ghost_arrow_29a097b3867dea8c69df1b35ded42627
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_ghost_arrow_29a097b3867dea8c69df1b35ded42627)
     ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
     (forall ((@x1 Term))
      (! (implies
        (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983))
        (HasType
         (ApplyTT @x0 @x1)
         (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)))
       :pattern ((ApplyTT @x0 @x1))
       :qid
        Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_29a097b3867dea8c69df1b35ded42627.1)))
    :pattern ((HasTypeZ @x0 Tm_ghost_arrow_29a097b3867dea8c69df1b35ded42627))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_29a097b3867dea8c69df1b35ded42627))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_29a097b3867dea8c69df1b35ded42627))
; Equation for Pulse.Lib.BoundedIntegers.bounded_int_nat
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(192,9-192,24); use=Pulse.Lib.BoundedIntegers.fst(192,9-192,24)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.BoundedIntegers.fst(192,9-192,24); use=Pulse.Lib.BoundedIntegers.fst(192,9-192,24)
     (Pulse.Lib.BoundedIntegers.bounded_int_nat @u0)
     (Pulse.Lib.BoundedIntegers.Mkbounded_int
      (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_6df06731f34ec7aba527547f31b2b983)
      Tm_abs_6df06731f34ec7aba527547f31b2b983
      Pulse.Lib.BoundedIntegers.nat_as_int@tok
      Tm_abs_a12595d5a2865717b0663cfbc8ba4666
      Tm_abs_916d0202de9e2aa075448cec7ab25859
      Tm_abs_156bcfbd330354deb9c628f93be7b5a3
      Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e
      Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6
      Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc
      Tm_abs_762d21491f530fe44e2730f05c87c756
      Tm_abs_fa4e6da948e882742302afce290f536a
      Tm_abs_2e99e112d110f73cc35ac1260610c953
      Tm_unit))
    :pattern
     (;; def=Pulse.Lib.BoundedIntegers.fst(192,9-192,24); use=Pulse.Lib.BoundedIntegers.fst(192,9-192,24)
      (Pulse.Lib.BoundedIntegers.bounded_int_nat @u0))
    :qid equation_Pulse.Lib.BoundedIntegers.bounded_int_nat))
  :named equation_Pulse.Lib.BoundedIntegers.bounded_int_nat))
; haseq for Tm_refine_311b5459107b3c75e86ae52f1adb1048
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_311b5459107b3c75e86ae52f1adb1048 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_311b5459107b3c75e86ae52f1adb1048 @x0 @x1))))
    :qid haseqTm_refine_311b5459107b3c75e86ae52f1adb1048))
  :named haseqTm_refine_311b5459107b3c75e86ae52f1adb1048))
; haseq for Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c @x0 @x1))))
    :qid haseqTm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c))
  :named haseqTm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c))
; haseq for Tm_refine_759bbd4824b629832769fbac42e8c7ea
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_759bbd4824b629832769fbac42e8c7ea @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_759bbd4824b629832769fbac42e8c7ea @x0 @x1))))
    :qid haseqTm_refine_759bbd4824b629832769fbac42e8c7ea))
  :named haseqTm_refine_759bbd4824b629832769fbac42e8c7ea))
; haseq for Tm_refine_8f325c21defeeb963fe2182ae63ca54f
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8f325c21defeeb963fe2182ae63ca54f @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8f325c21defeeb963fe2182ae63ca54f @x0 @x1))))
    :qid haseqTm_refine_8f325c21defeeb963fe2182ae63ca54f))
  :named haseqTm_refine_8f325c21defeeb963fe2182ae63ca54f))
; interpretation_Tm_abs_156bcfbd330354deb9c628f93be7b5a3
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(197,24-197,48); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_156bcfbd330354deb9c628f93be7b5a3 @x0) @x1)
     (Prims.op_Subtraction @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_156bcfbd330354deb9c628f93be7b5a3 @x0) @x1))
    :qid interpretation_Tm_abs_156bcfbd330354deb9c628f93be7b5a3))
  :named interpretation_Tm_abs_156bcfbd330354deb9c628f93be7b5a3))
; interpretation_Tm_abs_2e99e112d110f73cc35ac1260610c953
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(203,24-203,45); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_2e99e112d110f73cc35ac1260610c953 @x0) @x1)
     (Prims.op_Division @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_2e99e112d110f73cc35ac1260610c953 @x0) @x1))
    :qid interpretation_Tm_abs_2e99e112d110f73cc35ac1260610c953))
  :named interpretation_Tm_abs_2e99e112d110f73cc35ac1260610c953))
; interpretation_Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(199,25-199,53); use=Pulse.Lib.BoundedIntegers.fst(199,25-199,53)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6 @x0) @x1)
     (Prims.op_LessThanOrEqual @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6 @x0) @x1))
    :qid interpretation_Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6))
  :named interpretation_Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6))
; interpretation_Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(198,24-198,45); use=Pulse.Lib.BoundedIntegers.fst(198,24-198,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e @x0) @x1)
     (Prims.op_LessThan @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e @x0) @x1))
    :qid interpretation_Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e))
  :named interpretation_Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e))
; interpretation_Tm_abs_6df06731f34ec7aba527547f31b2b983
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(193,21-193,27); use=Pulse.Lib.BoundedIntegers.fst(195,18-195,19)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_6df06731f34ec7aba527547f31b2b983 @x0)
     (Prims.b2t
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
         (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
        @x0)
       (BoxInt 0))))
    :pattern ((ApplyTT Tm_abs_6df06731f34ec7aba527547f31b2b983 @x0))
    :qid interpretation_Tm_abs_6df06731f34ec7aba527547f31b2b983))
  :named interpretation_Tm_abs_6df06731f34ec7aba527547f31b2b983))
; interpretation_Tm_abs_762d21491f530fe44e2730f05c87c756
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(201,25-201,56); use=Pulse.Lib.BoundedIntegers.fst(201,25-201,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_762d21491f530fe44e2730f05c87c756 @x0) @x1)
     (Prims.op_GreaterThanOrEqual @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_762d21491f530fe44e2730f05c87c756 @x0) @x1))
    :qid interpretation_Tm_abs_762d21491f530fe44e2730f05c87c756))
  :named interpretation_Tm_abs_762d21491f530fe44e2730f05c87c756))
; interpretation_Tm_abs_916d0202de9e2aa075448cec7ab25859
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(196,24-196,45); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_916d0202de9e2aa075448cec7ab25859 @x0) @x1)
     (Prims.op_Addition @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_916d0202de9e2aa075448cec7ab25859 @x0) @x1))
    :qid interpretation_Tm_abs_916d0202de9e2aa075448cec7ab25859))
  :named interpretation_Tm_abs_916d0202de9e2aa075448cec7ab25859))
; interpretation_Tm_abs_a12595d5a2865717b0663cfbc8ba4666
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(195,13-195,14); use=Pulse.Lib.BoundedIntegers.fst(195,18-195,19)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_a12595d5a2865717b0663cfbc8ba4666 @x0) @x0)
    :pattern ((ApplyTT Tm_abs_a12595d5a2865717b0663cfbc8ba4666 @x0))
    :qid interpretation_Tm_abs_a12595d5a2865717b0663cfbc8ba4666))
  :named interpretation_Tm_abs_a12595d5a2865717b0663cfbc8ba4666))
; interpretation_Tm_abs_fa4e6da948e882742302afce290f536a
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(202,24-202,44); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_fa4e6da948e882742302afce290f536a @x0) @x1)
     (Prims.op_Modulus @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_fa4e6da948e882742302afce290f536a @x0) @x1))
    :qid interpretation_Tm_abs_fa4e6da948e882742302afce290f536a))
  :named interpretation_Tm_abs_fa4e6da948e882742302afce290f536a))
; interpretation_Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(200,24-200,48); use=Pulse.Lib.BoundedIntegers.fst(200,24-200,48)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc @x0) @x1)
     (Prims.op_GreaterThan @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc @x0) @x1))
    :qid interpretation_Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc))
  :named interpretation_Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc))
; kinding_Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c (Tm_type U_zero))
  :named kinding_Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c))
; kinding_Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca (Tm_type U_zero))
  :named kinding_Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca))
; kinding_Tm_arrow_e070cbaef871813662950e737144c003
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_e070cbaef871813662950e737144c003 (Tm_type U_zero))
  :named kinding_Tm_arrow_e070cbaef871813662950e737144c003))
; kinding_Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df (Tm_type U_zero))
  :named kinding_Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df))
; kinding_Tm_ghost_arrow_29a097b3867dea8c69df1b35ded42627
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_ghost_arrow_29a097b3867dea8c69df1b35ded42627 (Tm_type U_zero))
  :named kinding_Tm_ghost_arrow_29a097b3867dea8c69df1b35ded42627))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_311b5459107b3c75e86ae52f1adb1048 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
      (=
       @x1
       (Prims.op_GreaterThan
        (Pulse.Lib.BoundedIntegers.nat_as_int @x2)
        (Pulse.Lib.BoundedIntegers.nat_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_311b5459107b3c75e86ae52f1adb1048 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_311b5459107b3c75e86ae52f1adb1048))
  :named refinement_interpretation_Tm_refine_311b5459107b3c75e86ae52f1adb1048))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
      (=
       @x1
       (Prims.op_LessThanOrEqual
        (Pulse.Lib.BoundedIntegers.nat_as_int @x2)
        (Pulse.Lib.BoundedIntegers.nat_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c))
  :named refinement_interpretation_Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_759bbd4824b629832769fbac42e8c7ea @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
      (=
       @x1
       (Prims.op_GreaterThanOrEqual
        (Pulse.Lib.BoundedIntegers.nat_as_int @x2)
        (Pulse.Lib.BoundedIntegers.nat_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_759bbd4824b629832769fbac42e8c7ea @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_759bbd4824b629832769fbac42e8c7ea))
  :named refinement_interpretation_Tm_refine_759bbd4824b629832769fbac42e8c7ea))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8f325c21defeeb963fe2182ae63ca54f @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
      (=
       @x1
       (Prims.op_LessThan
        (Pulse.Lib.BoundedIntegers.nat_as_int @x2)
        (Pulse.Lib.BoundedIntegers.nat_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8f325c21defeeb963fe2182ae63ca54f @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_8f325c21defeeb963fe2182ae63ca54f))
  :named refinement_interpretation_Tm_refine_8f325c21defeeb963fe2182ae63ca54f))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_311b5459107b3c75e86ae52f1adb1048 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_311b5459107b3c75e86ae52f1adb1048 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_311b5459107b3c75e86ae52f1adb1048))
  :named refinement_kinding_Tm_refine_311b5459107b3c75e86ae52f1adb1048))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c))
  :named refinement_kinding_Tm_refine_47d5f05eee9e4b5c8e3a8c2342be8e1c))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_759bbd4824b629832769fbac42e8c7ea @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_759bbd4824b629832769fbac42e8c7ea @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_759bbd4824b629832769fbac42e8c7ea))
  :named refinement_kinding_Tm_refine_759bbd4824b629832769fbac42e8c7ea))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Pulse.Lib.BoundedIntegers.fst(193,4-204,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_8f325c21defeeb963fe2182ae63ca54f @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8f325c21defeeb963fe2182ae63ca54f @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8f325c21defeeb963fe2182ae63ca54f))
  :named refinement_kinding_Tm_refine_8f325c21defeeb963fe2182ae63ca54f))
; tot_fun_Tm_abs_156bcfbd330354deb9c628f93be7b5a3
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_156bcfbd330354deb9c628f93be7b5a3)
   ;; def=Pulse.Lib.BoundedIntegers.fst(197,24-197,48); use=Pulse.Lib.BoundedIntegers.fst(197,24-197,48)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_156bcfbd330354deb9c628f93be7b5a3 @x0))
     :pattern ((ApplyTT Tm_abs_156bcfbd330354deb9c628f93be7b5a3 @x0))
     :qid tot_fun_Tm_abs_156bcfbd330354deb9c628f93be7b5a3)))
  :named tot_fun_Tm_abs_156bcfbd330354deb9c628f93be7b5a3))
; tot_fun_Tm_abs_2e99e112d110f73cc35ac1260610c953
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_2e99e112d110f73cc35ac1260610c953)
   ;; def=Pulse.Lib.BoundedIntegers.fst(203,24-203,45); use=Pulse.Lib.BoundedIntegers.fst(203,24-203,45)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_2e99e112d110f73cc35ac1260610c953 @x0))
     :pattern ((ApplyTT Tm_abs_2e99e112d110f73cc35ac1260610c953 @x0))
     :qid tot_fun_Tm_abs_2e99e112d110f73cc35ac1260610c953)))
  :named tot_fun_Tm_abs_2e99e112d110f73cc35ac1260610c953))
; tot_fun_Tm_abs_916d0202de9e2aa075448cec7ab25859
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_916d0202de9e2aa075448cec7ab25859)
   ;; def=Pulse.Lib.BoundedIntegers.fst(196,24-196,45); use=Pulse.Lib.BoundedIntegers.fst(196,24-196,45)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_916d0202de9e2aa075448cec7ab25859 @x0))
     :pattern ((ApplyTT Tm_abs_916d0202de9e2aa075448cec7ab25859 @x0))
     :qid tot_fun_Tm_abs_916d0202de9e2aa075448cec7ab25859)))
  :named tot_fun_Tm_abs_916d0202de9e2aa075448cec7ab25859))
; tot_fun_Tm_abs_fa4e6da948e882742302afce290f536a
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_fa4e6da948e882742302afce290f536a)
   ;; def=Pulse.Lib.BoundedIntegers.fst(202,24-202,44); use=Pulse.Lib.BoundedIntegers.fst(202,24-202,44)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_fa4e6da948e882742302afce290f536a @x0))
     :pattern ((ApplyTT Tm_abs_fa4e6da948e882742302afce290f536a @x0))
     :qid tot_fun_Tm_abs_fa4e6da948e882742302afce290f536a)))
  :named tot_fun_Tm_abs_fa4e6da948e882742302afce290f536a))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(192,9-192,24); use=Pulse.Lib.BoundedIntegers.fst(192,9-192,24)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (Pulse.Lib.BoundedIntegers.bounded_int_nat @u0)
     (Pulse.Lib.BoundedIntegers.bounded_int Prims.nat))
    :pattern ((Pulse.Lib.BoundedIntegers.bounded_int_nat @u0))
    :qid typing_Pulse.Lib.BoundedIntegers.bounded_int_nat))
  :named typing_Pulse.Lib.BoundedIntegers.bounded_int_nat))
; typing_Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6 Tm_arrow_fc359d44ad2727bc3adbe6293d3d48df)
  :named typing_Tm_abs_48e05f44c8b2f8a9d744ff84ad38fff6))
; typing_Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e Tm_arrow_94d4f0ae225161ee4e12b6c77eecbaca)
  :named typing_Tm_abs_5c488ae6206d909b7cbfd57e2be7b46e))
; typing_Tm_abs_6df06731f34ec7aba527547f31b2b983
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_6df06731f34ec7aba527547f31b2b983 Tm_arrow_3a9c22ddc54716caa0276c05e792d97e)
  :named typing_Tm_abs_6df06731f34ec7aba527547f31b2b983))
; typing_Tm_abs_762d21491f530fe44e2730f05c87c756
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_762d21491f530fe44e2730f05c87c756 Tm_arrow_2ceb8dfa6ac2c00719d9d23fbf84077c)
  :named typing_Tm_abs_762d21491f530fe44e2730f05c87c756))
; typing_Tm_abs_a12595d5a2865717b0663cfbc8ba4666
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_a12595d5a2865717b0663cfbc8ba4666 Tm_ghost_arrow_29a097b3867dea8c69df1b35ded42627)
  :named typing_Tm_abs_a12595d5a2865717b0663cfbc8ba4666))
; typing_Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_nat; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc Tm_arrow_e070cbaef871813662950e737144c003)
  :named typing_Tm_abs_fbe3cc5c1674f7c26303135feeef4bfc))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (x: Prims.nat) (y: Prims.nat).
;   (* - Could not prove post-condition *)
;   Prims.hasEq Prims.nat /\
;   (forall (any_result: Type0).
;       Prims.nat == any_result ==>
;       Pulse.Lib.BoundedIntegers.bounded_int_nat.fits (Pulse.Lib.BoundedIntegers.bounded_int_nat.v x +
;           Pulse.Lib.BoundedIntegers.bounded_int_nat.v y))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let add_nat’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(207,24-207,29)
      (and
       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.BoundedIntegers.fst(207,24-207,25)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.BoundedIntegers.fst(207,24-207,25)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.BoundedIntegers.fst(207,24-207,25)
         (Prims.hasEq U_zero Prims.nat)))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.BoundedIntegers.fst(207,24-207,29)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Tm_type U_zero))
           ;; def=Pulse.Lib.BoundedIntegers.fst(207,24-207,29); use=Pulse.Lib.BoundedIntegers.fst(207,24-207,29)
           (= Prims.nat @x2))
          ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(207,26-207,27)
          (or
           label_2
           ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(207,26-207,27)
           (Valid
            ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(207,26-207,27)
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok Prims.nat)
              (Pulse.Lib.BoundedIntegers.bounded_int_nat Dummy_value))
             (Prims.op_Addition
              (ApplyTT
               (ApplyTT
                (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok Prims.nat)
                (Pulse.Lib.BoundedIntegers.bounded_int_nat Dummy_value))
               @x0)
              (ApplyTT
               (ApplyTT
                (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok Prims.nat)
                (Pulse.Lib.BoundedIntegers.bounded_int_nat Dummy_value))
               @x1))))))
         :qid @query.1))))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.BoundedIntegers.add_nat, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater (Term Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Greater (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Greater@tok () Term)
(declare-fun Pulse.Lib.BoundedIntegers.pos_as_int (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.pos_as_int@tok () Term)
(declare-fun Tm_abs_4d8dfd66a640170e13db2cc81f95aaa5 (Term) Term)
; n: Prims.pos -> Prims.int
(declare-fun Tm_arrow_08643d78e274903c12e67630bc27e2ff () Term)
; x: t -> y: t -> b: bool{b = (projectee.v x > projectee.v y)}
(declare-fun Tm_arrow_1186631f5079c3671392b2fa54618992 (Term Term) Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> b: bool{b = (projectee.v x > projectee.v y)}
(declare-fun Tm_arrow_5d25c87092b83076b1aa771fb4f0a479 () Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> b: bool{b = (projectee.v x > projectee.v y)}
(declare-fun Tm_arrow_b17cca89a3ee44189fc8aa2262e5a104 (Term) Term)
; y: t -> b: bool{b = (projectee.v x > projectee.v y)}
(declare-fun Tm_arrow_e6d614e47b5bb0d2c61dc4aff6c42346 (Term Term Term) Term)
; x: t -> y: t -> b: bool{b = (projectee.v x > projectee.v y)}
(declare-fun Tm_arrow_e9bf1a92228f9fe3844c4d237714c282 (Term Term) Term)
(declare-fun Tm_refine_b053b066c2921e00a6b5e7632f86a40d (Term Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.safe_mod; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.op_Greater@tok))
  :named @kick_partial_app_236a9ae5785ea7518f020aef3aeb8572))
; interpretation_Tm_arrow_08643d78e274903c12e67630bc27e2ff
;;; Fact-ids: Name FStar.Int.max_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(40,15-40,29); use=FStar.Int.fsti(40,15-40,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_08643d78e274903c12e67630bc27e2ff)
     (and
      ;; def=FStar.Int.fsti(40,15-40,29); use=FStar.Int.fsti(40,15-40,29)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.pos) (HasType (ApplyTT @x0 @x1) Prims.int))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Int_interpretation_Tm_arrow_08643d78e274903c12e67630bc27e2ff.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_08643d78e274903c12e67630bc27e2ff))
    :qid FStar.Int_interpretation_Tm_arrow_08643d78e274903c12e67630bc27e2ff))
  :named FStar.Int_interpretation_Tm_arrow_08643d78e274903c12e67630bc27e2ff))
; interpretation_Tm_arrow_1186631f5079c3671392b2fa54618992
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-33,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-33,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1186631f5079c3671392b2fa54618992 @x1 @x2))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-33,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-33,52)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (Tm_refine_b053b066c2921e00a6b5e7632f86a40d @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_1186631f5079c3671392b2fa54618992.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-33,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-33,52)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_1186631f5079c3671392b2fa54618992.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1186631f5079c3671392b2fa54618992 @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_1186631f5079c3671392b2fa54618992))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_1186631f5079c3671392b2fa54618992))
; interpretation_Tm_arrow_5d25c87092b83076b1aa771fb4f0a479
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-33,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-33,7)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_5d25c87092b83076b1aa771fb4f0a479)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-33,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-33,7)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.eqtype)
         (HasType (ApplyTT @x0 @x1) (Tm_arrow_b17cca89a3ee44189fc8aa2262e5a104 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_5d25c87092b83076b1aa771fb4f0a479.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_5d25c87092b83076b1aa771fb4f0a479))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_5d25c87092b83076b1aa771fb4f0a479))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_5d25c87092b83076b1aa771fb4f0a479))
; interpretation_Tm_arrow_b17cca89a3ee44189fc8aa2262e5a104
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-33,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-33,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b17cca89a3ee44189fc8aa2262e5a104 @x1))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-33,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-33,7)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Pulse.Lib.BoundedIntegers.bounded_int @x1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_e9bf1a92228f9fe3844c4d237714c282 @x1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b17cca89a3ee44189fc8aa2262e5a104.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b17cca89a3ee44189fc8aa2262e5a104 @x1)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b17cca89a3ee44189fc8aa2262e5a104))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_b17cca89a3ee44189fc8aa2262e5a104))
; interpretation_Tm_arrow_e6d614e47b5bb0d2c61dc4aff6c42346
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-33,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-33,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e6d614e47b5bb0d2c61dc4aff6c42346 @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-33,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-33,7)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_b053b066c2921e00a6b5e7632f86a40d @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e6d614e47b5bb0d2c61dc4aff6c42346.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e6d614e47b5bb0d2c61dc4aff6c42346 @x1 @x2 @x3)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e6d614e47b5bb0d2c61dc4aff6c42346))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e6d614e47b5bb0d2c61dc4aff6c42346))
; interpretation_Tm_arrow_e9bf1a92228f9fe3844c4d237714c282
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-33,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-33,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e9bf1a92228f9fe3844c4d237714c282 @x1 @x2))
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-33,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-33,7)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_e6d614e47b5bb0d2c61dc4aff6c42346 @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e9bf1a92228f9fe3844c4d237714c282.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e9bf1a92228f9fe3844c4d237714c282 @x1 @x2)))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e9bf1a92228f9fe3844c4d237714c282))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e9bf1a92228f9fe3844c4d237714c282))
; Equation for Pulse.Lib.BoundedIntegers.op_Greater
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,7-33,7); use=Pulse.Lib.BoundedIntegers.fst(33,7-33,7)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.BoundedIntegers.op_Greater @x0) (Tm_abs_4d8dfd66a640170e13db2cc81f95aaa5 @x0))
    :pattern ((Pulse.Lib.BoundedIntegers.op_Greater @x0))
    :qid equation_Pulse.Lib.BoundedIntegers.op_Greater))
  :named equation_Pulse.Lib.BoundedIntegers.op_Greater))
; Equation for Pulse.Lib.BoundedIntegers.pos_as_int
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.pos_as_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(210,4-210,14); use=Pulse.Lib.BoundedIntegers.fst(210,4-210,14)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.BoundedIntegers.pos_as_int @x0) @x0)
    :pattern ((Pulse.Lib.BoundedIntegers.pos_as_int @x0))
    :qid equation_Pulse.Lib.BoundedIntegers.pos_as_int))
  :named equation_Pulse.Lib.BoundedIntegers.pos_as_int))
; function token typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,7-33,7); use=Pulse.Lib.BoundedIntegers.fst(33,7-33,7)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType Pulse.Lib.BoundedIntegers.op_Greater@tok Tm_arrow_5d25c87092b83076b1aa771fb4f0a479))
     ;; def=Pulse.Lib.BoundedIntegers.fst(33,7-33,7); use=Pulse.Lib.BoundedIntegers.fst(33,7-33,7)
     (forall ((@x1 Term))
      (! (=
        (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater@tok @x1)
        (Pulse.Lib.BoundedIntegers.op_Greater @x1))
       :pattern ((Pulse.Lib.BoundedIntegers.op_Greater @x1))
       :qid function_token_typing_Pulse.Lib.BoundedIntegers.op_Greater.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.BoundedIntegers.op_Greater@tok))
    :qid function_token_typing_Pulse.Lib.BoundedIntegers.op_Greater))
  :named function_token_typing_Pulse.Lib.BoundedIntegers.op_Greater))
; function token typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.pos_as_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(210,4-210,14); use=Pulse.Lib.BoundedIntegers.fst(210,4-210,14)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType Pulse.Lib.BoundedIntegers.pos_as_int@tok Tm_arrow_08643d78e274903c12e67630bc27e2ff))
     ;; def=Pulse.Lib.BoundedIntegers.fst(210,4-210,14); use=Pulse.Lib.BoundedIntegers.fst(210,4-210,14)
     (forall ((@x1 Term))
      (! (=
        (ApplyTT Pulse.Lib.BoundedIntegers.pos_as_int@tok @x1)
        (Pulse.Lib.BoundedIntegers.pos_as_int @x1))
       :pattern ((Pulse.Lib.BoundedIntegers.pos_as_int @x1))
       :qid function_token_typing_Pulse.Lib.BoundedIntegers.pos_as_int.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.BoundedIntegers.pos_as_int@tok))
    :qid function_token_typing_Pulse.Lib.BoundedIntegers.pos_as_int))
  :named function_token_typing_Pulse.Lib.BoundedIntegers.pos_as_int))
; haseq for Tm_refine_b053b066c2921e00a6b5e7632f86a40d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(33,27-33,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b053b066c2921e00a6b5e7632f86a40d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b053b066c2921e00a6b5e7632f86a40d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b053b066c2921e00a6b5e7632f86a40d))
  :named haseqTm_refine_b053b066c2921e00a6b5e7632f86a40d))
; interpretation_Tm_abs_4d8dfd66a640170e13db2cc81f95aaa5
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,0-42,1); use=Pulse.Lib.BoundedIntegers.fst(25,0-42,1)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_4d8dfd66a640170e13db2cc81f95aaa5 @x1) @x0)
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater @x1 @x0))
    :pattern ((ApplyTT (Tm_abs_4d8dfd66a640170e13db2cc81f95aaa5 @x1) @x0))
    :qid interpretation_Tm_abs_4d8dfd66a640170e13db2cc81f95aaa5))
  :named interpretation_Tm_abs_4d8dfd66a640170e13db2cc81f95aaa5))
; kinding_Tm_arrow_08643d78e274903c12e67630bc27e2ff
;;; Fact-ids: Name FStar.Int.max_int; Namespace FStar.Int
(assert
 (! (HasType Tm_arrow_08643d78e274903c12e67630bc27e2ff (Tm_type U_zero))
  :named kinding_Tm_arrow_08643d78e274903c12e67630bc27e2ff))
; kinding_Tm_arrow_1186631f5079c3671392b2fa54618992
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-33,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-33,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_1186631f5079c3671392b2fa54618992 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_1186631f5079c3671392b2fa54618992 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_1186631f5079c3671392b2fa54618992))
  :named kinding_Tm_arrow_1186631f5079c3671392b2fa54618992))
; kinding_Tm_arrow_5d25c87092b83076b1aa771fb4f0a479
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_5d25c87092b83076b1aa771fb4f0a479 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_5d25c87092b83076b1aa771fb4f0a479))
; kinding_Tm_arrow_b17cca89a3ee44189fc8aa2262e5a104
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-33,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-33,7)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_b17cca89a3ee44189fc8aa2262e5a104 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_b17cca89a3ee44189fc8aa2262e5a104 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_b17cca89a3ee44189fc8aa2262e5a104))
  :named kinding_Tm_arrow_b17cca89a3ee44189fc8aa2262e5a104))
; kinding_Tm_arrow_e6d614e47b5bb0d2c61dc4aff6c42346
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-33,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-33,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_e6d614e47b5bb0d2c61dc4aff6c42346 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_e6d614e47b5bb0d2c61dc4aff6c42346 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_e6d614e47b5bb0d2c61dc4aff6c42346))
  :named kinding_Tm_arrow_e6d614e47b5bb0d2c61dc4aff6c42346))
; kinding_Tm_arrow_e9bf1a92228f9fe3844c4d237714c282
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-33,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-33,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_e9bf1a92228f9fe3844c4d237714c282 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_e9bf1a92228f9fe3844c4d237714c282 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_e9bf1a92228f9fe3844c4d237714c282))
  :named kinding_Tm_arrow_e9bf1a92228f9fe3844c4d237714c282))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,7-33,7); use=Pulse.Lib.BoundedIntegers.fst(33,7-33,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater @x0 @x1)
     (Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Greater @x1))
    :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater @x0 @x1))
    :qid proj_equation_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Greater))
  :named proj_equation_Pulse.Lib.BoundedIntegers.Mkbounded_int_@op_Greater))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(33,27-33,52)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b053b066c2921e00a6b5e7632f86a40d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Pulse.Lib.BoundedIntegers.fst(33,36-33,51)
      (=
       @x1
       (Prims.op_GreaterThan
        (ApplyTT
         (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x2) @x3)
         @x4)
        (ApplyTT
         (ApplyTT (ApplyTT Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok @x2) @x3)
         @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b053b066c2921e00a6b5e7632f86a40d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b053b066c2921e00a6b5e7632f86a40d))
  :named refinement_interpretation_Tm_refine_b053b066c2921e00a6b5e7632f86a40d))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Pulse.Lib.BoundedIntegers.fst(33,27-33,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b053b066c2921e00a6b5e7632f86a40d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b053b066c2921e00a6b5e7632f86a40d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b053b066c2921e00a6b5e7632f86a40d))
  :named refinement_kinding_Tm_refine_b053b066c2921e00a6b5e7632f86a40d))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,7-33,7); use=Pulse.Lib.BoundedIntegers.fst(33,7-33,7)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater@tok @x0)
     (Pulse.Lib.BoundedIntegers.op_Greater @x0))
    :pattern ((ApplyTT Pulse.Lib.BoundedIntegers.op_Greater@tok @x0))
    :qid token_correspondence_Pulse.Lib.BoundedIntegers.op_Greater))
  :named token_correspondence_Pulse.Lib.BoundedIntegers.op_Greater))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.pos_as_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(210,4-210,14); use=Pulse.Lib.BoundedIntegers.fst(210,4-210,14)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Pulse.Lib.BoundedIntegers.pos_as_int@tok @x0)
     (Pulse.Lib.BoundedIntegers.pos_as_int @x0))
    :pattern ((ApplyTT Pulse.Lib.BoundedIntegers.pos_as_int@tok @x0))
    :qid token_correspondence_Pulse.Lib.BoundedIntegers.pos_as_int))
  :named token_correspondence_Pulse.Lib.BoundedIntegers.pos_as_int))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,7-33,7); use=Pulse.Lib.BoundedIntegers.fst(33,7-33,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Pulse.Lib.BoundedIntegers.bounded_int @x0)))
     (HasType
      (Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater @x0 @x1)
      (Tm_arrow_1186631f5079c3671392b2fa54618992 @x0 @x1)))
    :pattern ((Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater @x0 @x1))
    :qid typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater))
  :named typing_Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,7-33,7); use=Pulse.Lib.BoundedIntegers.fst(33,7-33,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.eqtype)
     (HasType
      (Pulse.Lib.BoundedIntegers.op_Greater @x0)
      (Tm_arrow_b17cca89a3ee44189fc8aa2262e5a104 @x0)))
    :pattern ((Pulse.Lib.BoundedIntegers.op_Greater @x0))
    :qid typing_Pulse.Lib.BoundedIntegers.op_Greater))
  :named typing_Pulse.Lib.BoundedIntegers.op_Greater))
; free var typing
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.pos_as_int; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(210,4-210,14); use=Pulse.Lib.BoundedIntegers.fst(210,4-210,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.pos)
     (HasType (Pulse.Lib.BoundedIntegers.pos_as_int @x0) Prims.int))
    :pattern ((Pulse.Lib.BoundedIntegers.pos_as_int @x0))
    :qid typing_Pulse.Lib.BoundedIntegers.pos_as_int))
  :named typing_Pulse.Lib.BoundedIntegers.pos_as_int))
; typing_Tm_abs_4d8dfd66a640170e13db2cc81f95aaa5
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,0-42,1); use=Pulse.Lib.BoundedIntegers.fst(25,0-42,1)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_4d8dfd66a640170e13db2cc81f95aaa5 @x0)
     (Tm_arrow_b17cca89a3ee44189fc8aa2262e5a104 @x0))
    :pattern ((Tm_abs_4d8dfd66a640170e13db2cc81f95aaa5 @x0))
    :qid typing_Tm_abs_4d8dfd66a640170e13db2cc81f95aaa5))
  :named typing_Tm_abs_4d8dfd66a640170e13db2cc81f95aaa5))
(push) ;; push{1
(declare-fun label_21 () Bool)
(declare-fun label_20 () Bool)
(declare-fun label_19 () Bool)
(declare-fun label_18 () Bool)
(declare-fun label_17 () Bool)
(declare-fun label_16 () Bool)
(declare-fun label_15 () Bool)
(declare-fun label_14 () Bool)
(declare-fun label_13 () Bool)
(declare-fun label_12 () Bool)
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


(declare-fun Tm_abs_de270ec8cd5da64b1e04bb3827d11095 () Term)
; typing_Tm_abs_de270ec8cd5da64b1e04bb3827d11095
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_de270ec8cd5da64b1e04bb3827d11095 Tm_arrow_3a9c22ddc54716caa0276c05e792d97e)
  :named typing_Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
; interpretation_Tm_abs_de270ec8cd5da64b1e04bb3827d11095
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(215,18-215,19)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_de270ec8cd5da64b1e04bb3827d11095 @x0)
     (Prims.b2t
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater@tok Prims.int)
         (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
        @x0)
       (BoxInt 0))))
    :pattern ((ApplyTT Tm_abs_de270ec8cd5da64b1e04bb3827d11095 @x0))
    :qid interpretation_Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
  :named interpretation_Tm_abs_de270ec8cd5da64b1e04bb3827d11095))




























(declare-fun Tm_refine_2c0f9e756d810ba972c2b2eba97440e4 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2c0f9e756d810ba972c2b2eba97440e4 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2c0f9e756d810ba972c2b2eba97440e4 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c0f9e756d810ba972c2b2eba97440e4))
  :named refinement_kinding_Tm_refine_2c0f9e756d810ba972c2b2eba97440e4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c0f9e756d810ba972c2b2eba97440e4 @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
      ;; def=Pulse.Lib.BoundedIntegers.fst(29,80-29,96); use=Prims.fst(422,7-422,10)
      (=
       (Pulse.Lib.BoundedIntegers.pos_as_int @x1)
       (Prims.op_Addition
        (Pulse.Lib.BoundedIntegers.pos_as_int @x2)
        (Pulse.Lib.BoundedIntegers.pos_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c0f9e756d810ba972c2b2eba97440e4 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2c0f9e756d810ba972c2b2eba97440e4))
  :named refinement_interpretation_Tm_refine_2c0f9e756d810ba972c2b2eba97440e4))
; haseq for Tm_refine_2c0f9e756d810ba972c2b2eba97440e4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c0f9e756d810ba972c2b2eba97440e4 @x0 @x1)))
     (Valid
      (Prims.hasEq U_zero (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2c0f9e756d810ba972c2b2eba97440e4 @x0 @x1))))
    :qid haseqTm_refine_2c0f9e756d810ba972c2b2eba97440e4))
  :named haseqTm_refine_2c0f9e756d810ba972c2b2eba97440e4))

; x: fits_t (fun x -> x > 0) -> y: fits_t (fun x -> x > 0) -> Pure (fits_t (fun x -> x > 0))
(declare-fun Tm_arrow_2ad19fadcb1460f72582c3af3f2df4b7 () Term)
; kinding_Tm_arrow_2ad19fadcb1460f72582c3af3f2df4b7
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_2ad19fadcb1460f72582c3af3f2df4b7 (Tm_type U_zero))
  :named kinding_Tm_arrow_2ad19fadcb1460f72582c3af3f2df4b7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_2ad19fadcb1460f72582c3af3f2df4b7)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_2ad19fadcb1460f72582c3af3f2df4b7))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_2ad19fadcb1460f72582c3af3f2df4b7))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_2ad19fadcb1460f72582c3af3f2df4b7))
; interpretation_Tm_arrow_2ad19fadcb1460f72582c3af3f2df4b7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2ad19fadcb1460f72582c3af3f2df4b7)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (Prims.op_Addition
              (Pulse.Lib.BoundedIntegers.pos_as_int @x1)
              (Pulse.Lib.BoundedIntegers.pos_as_int @x2)))
            (BoxInt 0)))
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_2c0f9e756d810ba972c2b2eba97440e4 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2ad19fadcb1460f72582c3af3f2df4b7.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2ad19fadcb1460f72582c3af3f2df4b7.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_2ad19fadcb1460f72582c3af3f2df4b7))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2ad19fadcb1460f72582c3af3f2df4b7))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_2ad19fadcb1460f72582c3af3f2df4b7))


























(declare-fun Tm_refine_c3ba96ab87ece0a3c6cee2b8b7785389 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_c3ba96ab87ece0a3c6cee2b8b7785389 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c3ba96ab87ece0a3c6cee2b8b7785389 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c3ba96ab87ece0a3c6cee2b8b7785389))
  :named refinement_kinding_Tm_refine_c3ba96ab87ece0a3c6cee2b8b7785389))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c3ba96ab87ece0a3c6cee2b8b7785389 @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
      ;; def=Pulse.Lib.BoundedIntegers.fst(30,80-30,96); use=Prims.fst(422,7-422,10)
      (=
       (Pulse.Lib.BoundedIntegers.pos_as_int @x1)
       (Prims.op_Subtraction
        (Pulse.Lib.BoundedIntegers.pos_as_int @x2)
        (Pulse.Lib.BoundedIntegers.pos_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c3ba96ab87ece0a3c6cee2b8b7785389 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_c3ba96ab87ece0a3c6cee2b8b7785389))
  :named refinement_interpretation_Tm_refine_c3ba96ab87ece0a3c6cee2b8b7785389))
; haseq for Tm_refine_c3ba96ab87ece0a3c6cee2b8b7785389
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c3ba96ab87ece0a3c6cee2b8b7785389 @x0 @x1)))
     (Valid
      (Prims.hasEq U_zero (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c3ba96ab87ece0a3c6cee2b8b7785389 @x0 @x1))))
    :qid haseqTm_refine_c3ba96ab87ece0a3c6cee2b8b7785389))
  :named haseqTm_refine_c3ba96ab87ece0a3c6cee2b8b7785389))

; x: fits_t (fun x -> x > 0) -> y: fits_t (fun x -> x > 0) -> Pure (fits_t (fun x -> x > 0))
(declare-fun Tm_arrow_541861f94cdc61c669f494d14d04ed1c () Term)
; kinding_Tm_arrow_541861f94cdc61c669f494d14d04ed1c
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_541861f94cdc61c669f494d14d04ed1c (Tm_type U_zero))
  :named kinding_Tm_arrow_541861f94cdc61c669f494d14d04ed1c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_541861f94cdc61c669f494d14d04ed1c)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_541861f94cdc61c669f494d14d04ed1c))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_541861f94cdc61c669f494d14d04ed1c))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_541861f94cdc61c669f494d14d04ed1c))
; interpretation_Tm_arrow_541861f94cdc61c669f494d14d04ed1c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_541861f94cdc61c669f494d14d04ed1c)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (Prims.op_Subtraction
              (Pulse.Lib.BoundedIntegers.pos_as_int @x1)
              (Pulse.Lib.BoundedIntegers.pos_as_int @x2)))
            (BoxInt 0)))
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_c3ba96ab87ece0a3c6cee2b8b7785389 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_541861f94cdc61c669f494d14d04ed1c.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_541861f94cdc61c669f494d14d04ed1c.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_541861f94cdc61c669f494d14d04ed1c))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_541861f94cdc61c669f494d14d04ed1c))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_541861f94cdc61c669f494d14d04ed1c))












(declare-fun Tm_refine_93b124368ff31634e34fe1d03f7e3390 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_93b124368ff31634e34fe1d03f7e3390 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_93b124368ff31634e34fe1d03f7e3390 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_93b124368ff31634e34fe1d03f7e3390))
  :named refinement_kinding_Tm_refine_93b124368ff31634e34fe1d03f7e3390))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_93b124368ff31634e34fe1d03f7e3390 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Prims.fst(422,7-422,10)
      (=
       @x1
       (Prims.op_LessThan
        (Pulse.Lib.BoundedIntegers.pos_as_int @x2)
        (Pulse.Lib.BoundedIntegers.pos_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_93b124368ff31634e34fe1d03f7e3390 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_93b124368ff31634e34fe1d03f7e3390))
  :named refinement_interpretation_Tm_refine_93b124368ff31634e34fe1d03f7e3390))
; haseq for Tm_refine_93b124368ff31634e34fe1d03f7e3390
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-31,52); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_93b124368ff31634e34fe1d03f7e3390 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_93b124368ff31634e34fe1d03f7e3390 @x0 @x1))))
    :qid haseqTm_refine_93b124368ff31634e34fe1d03f7e3390))
  :named haseqTm_refine_93b124368ff31634e34fe1d03f7e3390))
; x: fits_t (fun x -> x > 0) -> y: fits_t (fun x -> x > 0)   -> b: bool{b = (pos_as_int x < pos_as_int y)}
(declare-fun Tm_arrow_655687d72a178d206837f90631a7e2f3 () Term)
; kinding_Tm_arrow_655687d72a178d206837f90631a7e2f3
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_655687d72a178d206837f90631a7e2f3 (Tm_type U_zero))
  :named kinding_Tm_arrow_655687d72a178d206837f90631a7e2f3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-31,52); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_655687d72a178d206837f90631a7e2f3)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_655687d72a178d206837f90631a7e2f3))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_655687d72a178d206837f90631a7e2f3))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_655687d72a178d206837f90631a7e2f3))
; interpretation_Tm_arrow_655687d72a178d206837f90631a7e2f3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-31,52); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_655687d72a178d206837f90631a7e2f3)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-31,52); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_93b124368ff31634e34fe1d03f7e3390 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_655687d72a178d206837f90631a7e2f3.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-31,52); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_655687d72a178d206837f90631a7e2f3.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_655687d72a178d206837f90631a7e2f3))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_655687d72a178d206837f90631a7e2f3))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_655687d72a178d206837f90631a7e2f3))












(declare-fun Tm_refine_77b6b54cc4f082ffe7bd08866626cd00 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_77b6b54cc4f082ffe7bd08866626cd00 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_77b6b54cc4f082ffe7bd08866626cd00 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_77b6b54cc4f082ffe7bd08866626cd00))
  :named refinement_kinding_Tm_refine_77b6b54cc4f082ffe7bd08866626cd00))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_77b6b54cc4f082ffe7bd08866626cd00 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Prims.fst(422,7-422,10)
      (=
       @x1
       (Prims.op_LessThanOrEqual
        (Pulse.Lib.BoundedIntegers.pos_as_int @x2)
        (Pulse.Lib.BoundedIntegers.pos_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_77b6b54cc4f082ffe7bd08866626cd00 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_77b6b54cc4f082ffe7bd08866626cd00))
  :named refinement_interpretation_Tm_refine_77b6b54cc4f082ffe7bd08866626cd00))
; haseq for Tm_refine_77b6b54cc4f082ffe7bd08866626cd00
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-32,54); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_77b6b54cc4f082ffe7bd08866626cd00 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_77b6b54cc4f082ffe7bd08866626cd00 @x0 @x1))))
    :qid haseqTm_refine_77b6b54cc4f082ffe7bd08866626cd00))
  :named haseqTm_refine_77b6b54cc4f082ffe7bd08866626cd00))
; x: fits_t (fun x -> x > 0) -> y: fits_t (fun x -> x > 0)   -> b: bool{b = (pos_as_int x <= pos_as_int y)}
(declare-fun Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4 () Term)
; kinding_Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4 (Tm_type U_zero))
  :named kinding_Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-32,54); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4))
; interpretation_Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-32,54); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-32,54); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_77b6b54cc4f082ffe7bd08866626cd00 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-32,54); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4))












(declare-fun Tm_refine_19b705e00a57b06c607e672fd048915d (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_19b705e00a57b06c607e672fd048915d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_19b705e00a57b06c607e672fd048915d @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_19b705e00a57b06c607e672fd048915d))
  :named refinement_kinding_Tm_refine_19b705e00a57b06c607e672fd048915d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_19b705e00a57b06c607e672fd048915d @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Prims.fst(422,7-422,10)
      (=
       @x1
       (Prims.op_GreaterThan
        (Pulse.Lib.BoundedIntegers.pos_as_int @x2)
        (Pulse.Lib.BoundedIntegers.pos_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_19b705e00a57b06c607e672fd048915d @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_19b705e00a57b06c607e672fd048915d))
  :named refinement_interpretation_Tm_refine_19b705e00a57b06c607e672fd048915d))
; haseq for Tm_refine_19b705e00a57b06c607e672fd048915d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-33,52); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_19b705e00a57b06c607e672fd048915d @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_19b705e00a57b06c607e672fd048915d @x0 @x1))))
    :qid haseqTm_refine_19b705e00a57b06c607e672fd048915d))
  :named haseqTm_refine_19b705e00a57b06c607e672fd048915d))
; x: fits_t (fun x -> x > 0) -> y: fits_t (fun x -> x > 0)   -> b: bool{b = (pos_as_int x > pos_as_int y)}
(declare-fun Tm_arrow_48655adc7066eeebc9e3b1616747a4c1 () Term)
; kinding_Tm_arrow_48655adc7066eeebc9e3b1616747a4c1
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_48655adc7066eeebc9e3b1616747a4c1 (Tm_type U_zero))
  :named kinding_Tm_arrow_48655adc7066eeebc9e3b1616747a4c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-33,52); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_48655adc7066eeebc9e3b1616747a4c1)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_48655adc7066eeebc9e3b1616747a4c1))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_48655adc7066eeebc9e3b1616747a4c1))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_48655adc7066eeebc9e3b1616747a4c1))
; interpretation_Tm_arrow_48655adc7066eeebc9e3b1616747a4c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-33,52); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_48655adc7066eeebc9e3b1616747a4c1)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-33,52); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_19b705e00a57b06c607e672fd048915d @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_48655adc7066eeebc9e3b1616747a4c1.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-33,52); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_48655adc7066eeebc9e3b1616747a4c1.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_48655adc7066eeebc9e3b1616747a4c1))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_48655adc7066eeebc9e3b1616747a4c1))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_48655adc7066eeebc9e3b1616747a4c1))












(declare-fun Tm_refine_aace19a615474ede1b321ae0fe728efe (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_aace19a615474ede1b321ae0fe728efe @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_aace19a615474ede1b321ae0fe728efe @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_aace19a615474ede1b321ae0fe728efe))
  :named refinement_kinding_Tm_refine_aace19a615474ede1b321ae0fe728efe))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_aace19a615474ede1b321ae0fe728efe @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Prims.fst(422,7-422,10)
      (=
       @x1
       (Prims.op_GreaterThanOrEqual
        (Pulse.Lib.BoundedIntegers.pos_as_int @x2)
        (Pulse.Lib.BoundedIntegers.pos_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_aace19a615474ede1b321ae0fe728efe @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_aace19a615474ede1b321ae0fe728efe))
  :named refinement_interpretation_Tm_refine_aace19a615474ede1b321ae0fe728efe))
; haseq for Tm_refine_aace19a615474ede1b321ae0fe728efe
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_aace19a615474ede1b321ae0fe728efe @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_aace19a615474ede1b321ae0fe728efe @x0 @x1))))
    :qid haseqTm_refine_aace19a615474ede1b321ae0fe728efe))
  :named haseqTm_refine_aace19a615474ede1b321ae0fe728efe))
; x: fits_t (fun x -> x > 0) -> y: fits_t (fun x -> x > 0)   -> b: bool{b = (pos_as_int x >= pos_as_int y)}
(declare-fun Tm_arrow_879850a048e8fb589669ed66bb97b15b () Term)
; kinding_Tm_arrow_879850a048e8fb589669ed66bb97b15b
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_879850a048e8fb589669ed66bb97b15b (Tm_type U_zero))
  :named kinding_Tm_arrow_879850a048e8fb589669ed66bb97b15b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-34,54); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_879850a048e8fb589669ed66bb97b15b)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_879850a048e8fb589669ed66bb97b15b))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_879850a048e8fb589669ed66bb97b15b))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_879850a048e8fb589669ed66bb97b15b))
; interpretation_Tm_arrow_879850a048e8fb589669ed66bb97b15b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-34,54); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_879850a048e8fb589669ed66bb97b15b)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-34,54); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_aace19a615474ede1b321ae0fe728efe @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_879850a048e8fb589669ed66bb97b15b.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-34,54); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_879850a048e8fb589669ed66bb97b15b.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_879850a048e8fb589669ed66bb97b15b))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_879850a048e8fb589669ed66bb97b15b))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_879850a048e8fb589669ed66bb97b15b))

































(declare-fun Tm_refine_593149b214896ee9c4a78a439b445667 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_593149b214896ee9c4a78a439b445667 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_593149b214896ee9c4a78a439b445667 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_593149b214896ee9c4a78a439b445667))
  :named refinement_kinding_Tm_refine_593149b214896ee9c4a78a439b445667))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_593149b214896ee9c4a78a439b445667 @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
      ;; def=Pulse.Lib.BoundedIntegers.fst(35,114-35,130); use=Prims.fst(422,7-422,10)
      (=
       (Pulse.Lib.BoundedIntegers.pos_as_int @x1)
       (Prims.op_Modulus
        (Pulse.Lib.BoundedIntegers.pos_as_int @x2)
        (Pulse.Lib.BoundedIntegers.pos_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_593149b214896ee9c4a78a439b445667 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_593149b214896ee9c4a78a439b445667))
  :named refinement_interpretation_Tm_refine_593149b214896ee9c4a78a439b445667))
; haseq for Tm_refine_593149b214896ee9c4a78a439b445667
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_593149b214896ee9c4a78a439b445667 @x0 @x1)))
     (Valid
      (Prims.hasEq U_zero (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_593149b214896ee9c4a78a439b445667 @x0 @x1))))
    :qid haseqTm_refine_593149b214896ee9c4a78a439b445667))
  :named haseqTm_refine_593149b214896ee9c4a78a439b445667))

; x: fits_t (fun x -> x > 0) -> y: fits_t (fun x -> x > 0) -> Pure (fits_t (fun x -> x > 0))
(declare-fun Tm_arrow_c3a488d27e127c4e1bd19e690b91546d () Term)
; kinding_Tm_arrow_c3a488d27e127c4e1bd19e690b91546d
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_c3a488d27e127c4e1bd19e690b91546d (Tm_type U_zero))
  :named kinding_Tm_arrow_c3a488d27e127c4e1bd19e690b91546d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_c3a488d27e127c4e1bd19e690b91546d)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_c3a488d27e127c4e1bd19e690b91546d))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_c3a488d27e127c4e1bd19e690b91546d))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_c3a488d27e127c4e1bd19e690b91546d))
; interpretation_Tm_arrow_c3a488d27e127c4e1bd19e690b91546d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_c3a488d27e127c4e1bd19e690b91546d)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(35,44-35,74); use=Prims.fst(422,7-422,10)
          (> (BoxInt_proj_0 (Pulse.Lib.BoundedIntegers.pos_as_int @x2)) (BoxInt_proj_0 (BoxInt 0)))
          ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (Prims.op_Modulus
              (Pulse.Lib.BoundedIntegers.pos_as_int @x1)
              (Pulse.Lib.BoundedIntegers.pos_as_int @x2)))
            (BoxInt 0)))
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_593149b214896ee9c4a78a439b445667 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_c3a488d27e127c4e1bd19e690b91546d.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_c3a488d27e127c4e1bd19e690b91546d.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_c3a488d27e127c4e1bd19e690b91546d))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_c3a488d27e127c4e1bd19e690b91546d))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_c3a488d27e127c4e1bd19e690b91546d))

































(declare-fun Tm_refine_4e1d3bf9e49952b30785045be2297592 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_4e1d3bf9e49952b30785045be2297592 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4e1d3bf9e49952b30785045be2297592 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4e1d3bf9e49952b30785045be2297592))
  :named refinement_kinding_Tm_refine_4e1d3bf9e49952b30785045be2297592))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4e1d3bf9e49952b30785045be2297592 @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
      ;; def=Pulse.Lib.BoundedIntegers.fst(36,92-36,108); use=Prims.fst(422,7-422,10)
      (=
       (Pulse.Lib.BoundedIntegers.pos_as_int @x1)
       (Prims.op_Division
        (Pulse.Lib.BoundedIntegers.pos_as_int @x2)
        (Pulse.Lib.BoundedIntegers.pos_as_int @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4e1d3bf9e49952b30785045be2297592 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_4e1d3bf9e49952b30785045be2297592))
  :named refinement_interpretation_Tm_refine_4e1d3bf9e49952b30785045be2297592))
; haseq for Tm_refine_4e1d3bf9e49952b30785045be2297592
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4e1d3bf9e49952b30785045be2297592 @x0 @x1)))
     (Valid
      (Prims.hasEq U_zero (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4e1d3bf9e49952b30785045be2297592 @x0 @x1))))
    :qid haseqTm_refine_4e1d3bf9e49952b30785045be2297592))
  :named haseqTm_refine_4e1d3bf9e49952b30785045be2297592))

; x: fits_t (fun x -> x > 0) -> y: fits_t (fun x -> x > 0) -> Pure (fits_t (fun x -> x > 0))
(declare-fun Tm_arrow_3cde5f85c2c99a6894ba2997ae56f9f8 () Term)
; kinding_Tm_arrow_3cde5f85c2c99a6894ba2997ae56f9f8
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_3cde5f85c2c99a6894ba2997ae56f9f8 (Tm_type U_zero))
  :named kinding_Tm_arrow_3cde5f85c2c99a6894ba2997ae56f9f8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_3cde5f85c2c99a6894ba2997ae56f9f8)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_3cde5f85c2c99a6894ba2997ae56f9f8))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_3cde5f85c2c99a6894ba2997ae56f9f8))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_3cde5f85c2c99a6894ba2997ae56f9f8))
; interpretation_Tm_arrow_3cde5f85c2c99a6894ba2997ae56f9f8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_3cde5f85c2c99a6894ba2997ae56f9f8)
     (and
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(36,44-36,52); use=Prims.fst(422,7-422,10)
          (not (= (Pulse.Lib.BoundedIntegers.pos_as_int @x2) (BoxInt 0)))
          ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (Prims.op_Division
              (Pulse.Lib.BoundedIntegers.pos_as_int @x1)
              (Pulse.Lib.BoundedIntegers.pos_as_int @x2)))
            (BoxInt 0)))
          (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
          (HasType @x2 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_4e1d3bf9e49952b30785045be2297592 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_3cde5f85c2c99a6894ba2997ae56f9f8.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_3cde5f85c2c99a6894ba2997ae56f9f8.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_3cde5f85c2c99a6894ba2997ae56f9f8))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_3cde5f85c2c99a6894ba2997ae56f9f8))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_3cde5f85c2c99a6894ba2997ae56f9f8))










(declare-fun Tm_abs_eee0779ea87cf703198e628cfe4b24d7 () Term)
; tot_fun_Tm_abs_eee0779ea87cf703198e628cfe4b24d7
;;; Fact-ids: 
(assert
 (! (and
   (IsTotFun Tm_abs_eee0779ea87cf703198e628cfe4b24d7)
   ;; def=Pulse.Lib.BoundedIntegers.fst(223,24-223,45); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_eee0779ea87cf703198e628cfe4b24d7 @x0))
     :pattern ((ApplyTT Tm_abs_eee0779ea87cf703198e628cfe4b24d7 @x0))
     :qid tot_fun_Tm_abs_eee0779ea87cf703198e628cfe4b24d7)))
  :named tot_fun_Tm_abs_eee0779ea87cf703198e628cfe4b24d7))
; interpretation_Tm_abs_eee0779ea87cf703198e628cfe4b24d7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(223,24-223,45); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_eee0779ea87cf703198e628cfe4b24d7 @x0) @x1)
     (Prims.op_Division @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_eee0779ea87cf703198e628cfe4b24d7 @x0) @x1))
    :qid interpretation_Tm_abs_eee0779ea87cf703198e628cfe4b24d7))
  :named interpretation_Tm_abs_eee0779ea87cf703198e628cfe4b24d7))






(declare-fun Tm_abs_f34e702e282993ec5f4d9ee9d417fbc8 () Term)
; tot_fun_Tm_abs_f34e702e282993ec5f4d9ee9d417fbc8
;;; Fact-ids: 
(assert
 (! (and
   (IsTotFun Tm_abs_f34e702e282993ec5f4d9ee9d417fbc8)
   ;; def=Pulse.Lib.BoundedIntegers.fst(222,24-222,44); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_f34e702e282993ec5f4d9ee9d417fbc8 @x0))
     :pattern ((ApplyTT Tm_abs_f34e702e282993ec5f4d9ee9d417fbc8 @x0))
     :qid tot_fun_Tm_abs_f34e702e282993ec5f4d9ee9d417fbc8)))
  :named tot_fun_Tm_abs_f34e702e282993ec5f4d9ee9d417fbc8))
; interpretation_Tm_abs_f34e702e282993ec5f4d9ee9d417fbc8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(222,24-222,44); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_f34e702e282993ec5f4d9ee9d417fbc8 @x0) @x1)
     (Prims.op_Modulus @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_f34e702e282993ec5f4d9ee9d417fbc8 @x0) @x1))
    :qid interpretation_Tm_abs_f34e702e282993ec5f4d9ee9d417fbc8))
  :named interpretation_Tm_abs_f34e702e282993ec5f4d9ee9d417fbc8))














(declare-fun Tm_abs_546e55d004d408f51dcb568866a74d0a () Term)
; typing_Tm_abs_546e55d004d408f51dcb568866a74d0a
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_546e55d004d408f51dcb568866a74d0a Tm_arrow_879850a048e8fb589669ed66bb97b15b)
  :named typing_Tm_abs_546e55d004d408f51dcb568866a74d0a))
; interpretation_Tm_abs_546e55d004d408f51dcb568866a74d0a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(221,25-221,56); use=Pulse.Lib.BoundedIntegers.fst(221,25-221,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_546e55d004d408f51dcb568866a74d0a @x0) @x1)
     (Prims.op_GreaterThanOrEqual @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_546e55d004d408f51dcb568866a74d0a @x0) @x1))
    :qid interpretation_Tm_abs_546e55d004d408f51dcb568866a74d0a))
  :named interpretation_Tm_abs_546e55d004d408f51dcb568866a74d0a))














(declare-fun Tm_abs_765ff350a65037e63a5fbcf6e69ee544 () Term)
; typing_Tm_abs_765ff350a65037e63a5fbcf6e69ee544
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_765ff350a65037e63a5fbcf6e69ee544 Tm_arrow_48655adc7066eeebc9e3b1616747a4c1)
  :named typing_Tm_abs_765ff350a65037e63a5fbcf6e69ee544))
; interpretation_Tm_abs_765ff350a65037e63a5fbcf6e69ee544
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(220,24-220,48); use=Pulse.Lib.BoundedIntegers.fst(220,24-220,48)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_765ff350a65037e63a5fbcf6e69ee544 @x0) @x1)
     (Prims.op_GreaterThan @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_765ff350a65037e63a5fbcf6e69ee544 @x0) @x1))
    :qid interpretation_Tm_abs_765ff350a65037e63a5fbcf6e69ee544))
  :named interpretation_Tm_abs_765ff350a65037e63a5fbcf6e69ee544))














(declare-fun Tm_abs_7372e380d7d211382d128feb83f7663a () Term)
; typing_Tm_abs_7372e380d7d211382d128feb83f7663a
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_7372e380d7d211382d128feb83f7663a Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4)
  :named typing_Tm_abs_7372e380d7d211382d128feb83f7663a))
; interpretation_Tm_abs_7372e380d7d211382d128feb83f7663a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(219,25-219,53); use=Pulse.Lib.BoundedIntegers.fst(219,25-219,53)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_7372e380d7d211382d128feb83f7663a @x0) @x1)
     (Prims.op_LessThanOrEqual @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_7372e380d7d211382d128feb83f7663a @x0) @x1))
    :qid interpretation_Tm_abs_7372e380d7d211382d128feb83f7663a))
  :named interpretation_Tm_abs_7372e380d7d211382d128feb83f7663a))














(declare-fun Tm_abs_27371ca5beb35b63b0736038757e2f8d () Term)
; typing_Tm_abs_27371ca5beb35b63b0736038757e2f8d
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_27371ca5beb35b63b0736038757e2f8d Tm_arrow_655687d72a178d206837f90631a7e2f3)
  :named typing_Tm_abs_27371ca5beb35b63b0736038757e2f8d))
; interpretation_Tm_abs_27371ca5beb35b63b0736038757e2f8d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(218,24-218,45); use=Pulse.Lib.BoundedIntegers.fst(218,24-218,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_27371ca5beb35b63b0736038757e2f8d @x0) @x1)
     (Prims.op_LessThan @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_27371ca5beb35b63b0736038757e2f8d @x0) @x1))
    :qid interpretation_Tm_abs_27371ca5beb35b63b0736038757e2f8d))
  :named interpretation_Tm_abs_27371ca5beb35b63b0736038757e2f8d))






(declare-fun Tm_abs_bbb2e74b971d85e30bdf181e13fb8f66 () Term)
; tot_fun_Tm_abs_bbb2e74b971d85e30bdf181e13fb8f66
;;; Fact-ids: 
(assert
 (! (and
   (IsTotFun Tm_abs_bbb2e74b971d85e30bdf181e13fb8f66)
   ;; def=Pulse.Lib.BoundedIntegers.fst(217,24-217,48); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_bbb2e74b971d85e30bdf181e13fb8f66 @x0))
     :pattern ((ApplyTT Tm_abs_bbb2e74b971d85e30bdf181e13fb8f66 @x0))
     :qid tot_fun_Tm_abs_bbb2e74b971d85e30bdf181e13fb8f66)))
  :named tot_fun_Tm_abs_bbb2e74b971d85e30bdf181e13fb8f66))
; interpretation_Tm_abs_bbb2e74b971d85e30bdf181e13fb8f66
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(217,24-217,48); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_bbb2e74b971d85e30bdf181e13fb8f66 @x0) @x1)
     (Prims.op_Subtraction @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_bbb2e74b971d85e30bdf181e13fb8f66 @x0) @x1))
    :qid interpretation_Tm_abs_bbb2e74b971d85e30bdf181e13fb8f66))
  :named interpretation_Tm_abs_bbb2e74b971d85e30bdf181e13fb8f66))






(declare-fun Tm_abs_e60ce2b617bffe33ed3dbc506ed61a68 () Term)
; tot_fun_Tm_abs_e60ce2b617bffe33ed3dbc506ed61a68
;;; Fact-ids: 
(assert
 (! (and
   (IsTotFun Tm_abs_e60ce2b617bffe33ed3dbc506ed61a68)
   ;; def=Pulse.Lib.BoundedIntegers.fst(216,24-216,45); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_e60ce2b617bffe33ed3dbc506ed61a68 @x0))
     :pattern ((ApplyTT Tm_abs_e60ce2b617bffe33ed3dbc506ed61a68 @x0))
     :qid tot_fun_Tm_abs_e60ce2b617bffe33ed3dbc506ed61a68)))
  :named tot_fun_Tm_abs_e60ce2b617bffe33ed3dbc506ed61a68))
; interpretation_Tm_abs_e60ce2b617bffe33ed3dbc506ed61a68
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(216,24-216,45); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_e60ce2b617bffe33ed3dbc506ed61a68 @x0) @x1)
     (Prims.op_Addition @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_e60ce2b617bffe33ed3dbc506ed61a68 @x0) @x1))
    :qid interpretation_Tm_abs_e60ce2b617bffe33ed3dbc506ed61a68))
  :named interpretation_Tm_abs_e60ce2b617bffe33ed3dbc506ed61a68))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.pos_as_int@tok))
  :named @kick_partial_app_99ac08e83e6432fdad9dfd074057ea6b))



; Encoding query formula : Prims.hasEq (Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)) /\
; (forall (return_val: Prims.eqtype).
;     return_val == Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0) ==>
;     (forall (x: Prims.int). x > 0 ==> x > 0) /\
;     (forall (any_result: (x: Prims.pos -> Prims.int)).
;         Pulse.Lib.BoundedIntegers.pos_as_int == any_result ==>
;         (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0))
;             (y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;             (* - Could not prove post-condition *)
;             forall (p: Prims.pure_post (Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0))).
;               Pulse.Lib.BoundedIntegers.pos_as_int x + Pulse.Lib.BoundedIntegers.pos_as_int y > 0 /\
;               (forall (pure_result: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;                   Pulse.Lib.BoundedIntegers.pos_as_int pure_result ==
;                   Pulse.Lib.BoundedIntegers.pos_as_int x + Pulse.Lib.BoundedIntegers.pos_as_int y ==>
;                   p pure_result) ==>
;               x + y > 0 /\
;               (forall (return_val: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;                   return_val == x + y ==> p return_val)) /\
;         (forall (any_result:
;             (
;                   x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0) ->
;                   y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)
;                 -> Prims.Pure (Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)))).
;             (fun x y -> x + y) == any_result ==>
;             (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0))
;                 (y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;                 (* - Could not prove post-condition *)
;                 forall (p: Prims.pure_post (Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0))).
;                   Pulse.Lib.BoundedIntegers.pos_as_int x - Pulse.Lib.BoundedIntegers.pos_as_int y >
;                   0 /\
;                   (forall (pure_result: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;                       Pulse.Lib.BoundedIntegers.pos_as_int pure_result ==
;                       Pulse.Lib.BoundedIntegers.pos_as_int x -
;                       Pulse.Lib.BoundedIntegers.pos_as_int y ==>
;                       p pure_result) ==>
;                   x - y > 0 /\
;                   (forall (return_val: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;                       return_val == x - y ==> p return_val)) /\
;             (forall (any_result:
;                 (
;                       x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0) ->
;                       y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)
;                     -> Prims.Pure (Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)))).
;                 (fun x y -> x - y) == any_result ==>
;                 (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0))
;                     (y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;                     (* - Could not prove post-condition *)
;                     x < y =
;                     (Pulse.Lib.BoundedIntegers.pos_as_int x < Pulse.Lib.BoundedIntegers.pos_as_int y)
;                 ) /\
;                 (forall (any_result:
;                     (
;                           x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0) ->
;                           y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)
;                         -> b:
;                           Prims.bool
;                             { b =
;                               (Pulse.Lib.BoundedIntegers.pos_as_int x <
;                               Pulse.Lib.BoundedIntegers.pos_as_int y) })).
;                     (fun x y -> x < y) == any_result ==>
;                     (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0))
;                         (y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;                         (* - Could not prove post-condition *)
;                         x <= y =
;                         (Pulse.Lib.BoundedIntegers.pos_as_int x <=
;                         Pulse.Lib.BoundedIntegers.pos_as_int y)) /\
;                     (forall (any_result:
;                         (
;                               x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0) ->
;                               y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)
;                             -> b:
;                               Prims.bool
;                                 { b =
;                                   (Pulse.Lib.BoundedIntegers.pos_as_int x <=
;                                   Pulse.Lib.BoundedIntegers.pos_as_int y) })).
;                         (fun x y -> x <= y) == any_result ==>
;                         (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0))
;                             (y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;                             (* - Could not prove post-condition *)
;                             x > y =
;                             (Pulse.Lib.BoundedIntegers.pos_as_int x >
;                             Pulse.Lib.BoundedIntegers.pos_as_int y)) /\
;                         (forall (any_result:
;                             (
;                                   x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0) ->
;                                   y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)
;                                 -> b:
;                                   Prims.bool
;                                     { b =
;                                       (Pulse.Lib.BoundedIntegers.pos_as_int x >
;                                       Pulse.Lib.BoundedIntegers.pos_as_int y) })).
;                             (fun x y -> x > y) == any_result ==>
;                             (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0))
;                                 (y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;                                 (* - Could not prove post-condition *)
;                                 x >= y =
;                                 (Pulse.Lib.BoundedIntegers.pos_as_int x >=
;                                 Pulse.Lib.BoundedIntegers.pos_as_int y)) /\
;                             (forall (any_result:
;                                 (
;                                       x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0) ->
;                                       y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)
;                                     -> b:
;                                       Prims.bool
;                                         { b =
;                                           (Pulse.Lib.BoundedIntegers.pos_as_int x >=
;                                           Pulse.Lib.BoundedIntegers.pos_as_int y) })).
;                                 (fun x y -> x >= y) == any_result ==>
;                                 (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0))
;                                     (y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;                                     (* - Could not prove post-condition *)
;                                     forall (p:
;                                       Prims.pure_post (Pulse.Lib.BoundedIntegers.fits_t (fun x ->
;                                                 x > 0))).
;                                       Pulse.Lib.BoundedIntegers.pos_as_int y > 0 /\
;                                       Pulse.Lib.BoundedIntegers.pos_as_int x %
;                                       Pulse.Lib.BoundedIntegers.pos_as_int y >
;                                       0 /\
;                                       (forall (pure_result:
;                                           Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;                                           Pulse.Lib.BoundedIntegers.pos_as_int pure_result ==
;                                           Pulse.Lib.BoundedIntegers.pos_as_int x %
;                                           Pulse.Lib.BoundedIntegers.pos_as_int y ==>
;                                           p pure_result) ==>
;                                       (y > 0 ==> y <> 0) /\
;                                       (forall (any_result:
;                                           Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;                                           y == any_result ==>
;                                           (forall (any_result: Prims.int).
;                                               x % y == any_result ==>
;                                               x % y > 0 /\
;                                               (forall (return_val:
;                                                   Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0))
;                                                 .
;                                                   return_val == x % y ==>
;                                                   return_val == x % y ==>
;                                                   (forall (return_val:
;                                                       Pulse.Lib.BoundedIntegers.fits_t (fun x ->
;                                                             x > 0)).
;                                                       return_val == return_val ==> p return_val))))) /\
;                                 (forall (any_result:
;                                     (
;                                           x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0) ->
;                                           y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)
;                                         -> Prims.Pure
;                                           (Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)))).
;                                     (fun x y -> x % y) == any_result ==>
;                                     (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0))
;                                         (y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;                                         (* - Could not prove post-condition *)
;                                         forall (p:
;                                           Prims.pure_post (Pulse.Lib.BoundedIntegers.fits_t (fun
;                                                     x
;                                                     ->
;                                                     x > 0))).
;                                           Pulse.Lib.BoundedIntegers.pos_as_int y <> 0 /\
;                                           Pulse.Lib.BoundedIntegers.pos_as_int x /
;                                           Pulse.Lib.BoundedIntegers.pos_as_int y >
;                                           0 /\
;                                           (forall (pure_result:
;                                               Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;                                               Pulse.Lib.BoundedIntegers.pos_as_int pure_result ==
;                                               Pulse.Lib.BoundedIntegers.pos_as_int x /
;                                               Pulse.Lib.BoundedIntegers.pos_as_int y ==>
;                                               p pure_result) ==>
;                                           (y > 0 ==> y <> 0) /\
;                                           (forall (any_result:
;                                               Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;                                               y == any_result ==>
;                                               (forall (any_result: Prims.int).
;                                                   x / y == any_result ==>
;                                                   x / y > 0 /\
;                                                   (forall (return_val:
;                                                       Pulse.Lib.BoundedIntegers.fits_t (fun x ->
;                                                             x > 0)).
;                                                       return_val == x / y ==>
;                                                       return_val == x / y ==>
;                                                       (forall (return_val:
;                                                           Pulse.Lib.BoundedIntegers.fits_t (fun x ->
;                                                                 x > 0)).
;                                                           return_val == return_val ==> p return_val)
;                                                   )))) /\
;                                     (forall (any_result:
;                                         (
;                                               x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0) ->
;                                               y: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)
;                                             -> Prims.Pure
;                                               (Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)))).
;                                         (fun x y -> x / y) == any_result ==>
;                                         (forall (x:
;                                             Pulse.Lib.BoundedIntegers.fits_t (fun x -> x > 0)).
;                                             {:pattern Pulse.Lib.BoundedIntegers.pos_as_int x}
;                                             Pulse.Lib.BoundedIntegers.pos_as_int x > 0)))))))))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bounded_int_pos’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
   (and
    ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.BoundedIntegers.fst(215,18-215,19)
    (or
     label_1
     ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.BoundedIntegers.fst(215,18-215,19)
     (Valid
      ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.BoundedIntegers.fst(215,18-215,19)
      (Prims.hasEq U_zero (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))))
    ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.eqtype)
        ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
        (= @x0 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
       ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
       (and
        ;; def=Pulse.Lib.BoundedIntegers.fst(214,8-214,18); use=Pulse.Lib.BoundedIntegers.fst(214,8-214,18)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 Prims.int)
            ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(214,8-214,18)
            (BoxBool_proj_0
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater@tok Prims.int)
                (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
               @x1)
              (BoxInt 0))))
           ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.BoundedIntegers.fst(214,8-214,18)
           (or
            label_2
            ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.BoundedIntegers.fst(214,8-214,18)
            (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))
        ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 Tm_arrow_08643d78e274903c12e67630bc27e2ff)
            ;; def=Pulse.Lib.BoundedIntegers.fst(27,4-214,18); use=Pulse.Lib.BoundedIntegers.fst(27,4-214,18)
            (= Pulse.Lib.BoundedIntegers.pos_as_int@tok @x1))
           ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
           (and
            (forall ((@x2 Term) (@x3 Term))
             (! (implies
               (and
                (HasType
                 @x2
                 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                (HasType
                 @x3
                 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
               ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType
                    @x4
                    (Prims.pure_post
                     U_zero
                     (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
                   ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
                   (BoxBool_proj_0
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater@tok Prims.int)
                       (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                      (Prims.op_Addition
                       (Pulse.Lib.BoundedIntegers.pos_as_int @x2)
                       (Pulse.Lib.BoundedIntegers.pos_as_int @x3)))
                     (BoxInt 0)))
                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (or
                        label_3
                        (HasType
                         @x5
                         (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
                       ;; def=Pulse.Lib.BoundedIntegers.fst(29,80-29,96); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
                       (or
                        label_4
                        ;; def=Pulse.Lib.BoundedIntegers.fst(29,80-29,96); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
                        (=
                         (Pulse.Lib.BoundedIntegers.pos_as_int @x5)
                         (Prims.op_Addition
                          (Pulse.Lib.BoundedIntegers.pos_as_int @x2)
                          (Pulse.Lib.BoundedIntegers.pos_as_int @x3)))))
                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
                       (ApplyTT @x4 @x5)))
                     :pattern
                      (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
                        (ApplyTT @x4 @x5)))
                     :qid @query.5)))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
                  (and
                   ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
                   (or
                    label_5
                    ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
                    (BoxBool_proj_0
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater@tok Prims.int)
                        (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                       (Prims.op_Addition @x2 @x3))
                      (BoxInt 0))))
                   ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType
                        @x5
                        (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                       ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
                       (= @x5 (Prims.op_Addition @x2 @x3)))
                      ;; def=Prims.fst(322,46-322,58); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
                      (Valid
                       ;; def=Prims.fst(322,46-322,58); use=Pulse.Lib.BoundedIntegers.fst(216,24-216,45)
                       (ApplyTT @x4 @x5)))
                     :qid @query.6))))
                 :qid @query.4)))
              :qid @query.3))
            ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Tm_arrow_2ad19fadcb1460f72582c3af3f2df4b7)
                ;; def=Pulse.Lib.BoundedIntegers.fst(29,6-216,45); use=Pulse.Lib.BoundedIntegers.fst(29,6-216,45)
                (= Tm_abs_e60ce2b617bffe33ed3dbc506ed61a68 @x2))
               ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
               (and
                (forall ((@x3 Term) (@x4 Term))
                 (! (implies
                   (and
                    (HasType
                     @x3
                     (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                    (HasType
                     @x4
                     (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
                   ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType
                        @x5
                        (Prims.pure_post
                         U_zero
                         (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
                       ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
                       (BoxBool_proj_0
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater@tok Prims.int)
                           (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                          (Prims.op_Subtraction
                           (Pulse.Lib.BoundedIntegers.pos_as_int @x3)
                           (Pulse.Lib.BoundedIntegers.pos_as_int @x4)))
                         (BoxInt 0)))
                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (or
                            label_6
                            (HasType
                             @x6
                             (Pulse.Lib.BoundedIntegers.fits_t
                              Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
                           ;; def=Pulse.Lib.BoundedIntegers.fst(30,80-30,96); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
                           (or
                            label_7
                            ;; def=Pulse.Lib.BoundedIntegers.fst(30,80-30,96); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
                            (=
                             (Pulse.Lib.BoundedIntegers.pos_as_int @x6)
                             (Prims.op_Subtraction
                              (Pulse.Lib.BoundedIntegers.pos_as_int @x3)
                              (Pulse.Lib.BoundedIntegers.pos_as_int @x4)))))
                          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
                          (Valid
                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
                           (ApplyTT @x5 @x6)))
                         :pattern
                          (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
                           (Valid
                            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
                            (ApplyTT @x5 @x6)))
                         :qid @query.10)))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
                      (and
                       ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
                       (or
                        label_8
                        ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
                        (BoxBool_proj_0
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater@tok Prims.int)
                            (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                           (Prims.op_Subtraction @x3 @x4))
                          (BoxInt 0))))
                       ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType
                            @x6
                            (Pulse.Lib.BoundedIntegers.fits_t
                             Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                           ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
                           (= @x6 (Prims.op_Subtraction @x3 @x4)))
                          ;; def=Prims.fst(322,46-322,58); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
                          (Valid
                           ;; def=Prims.fst(322,46-322,58); use=Pulse.Lib.BoundedIntegers.fst(217,24-217,48)
                           (ApplyTT @x5 @x6)))
                         :qid @query.11))))
                     :qid @query.9)))
                  :qid @query.8))
                ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 Tm_arrow_541861f94cdc61c669f494d14d04ed1c)
                    ;; def=Pulse.Lib.BoundedIntegers.fst(30,6-217,48); use=Pulse.Lib.BoundedIntegers.fst(30,6-217,48)
                    (= Tm_abs_bbb2e74b971d85e30bdf181e13fb8f66 @x3))
                   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                   (and
                    (forall ((@x4 Term) (@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x4
                         (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                        (HasType
                         @x5
                         (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
                       ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Pulse.Lib.BoundedIntegers.fst(218,24-218,45)
                       (or
                        label_9
                        ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Pulse.Lib.BoundedIntegers.fst(218,24-218,45)
                        (=
                         (Prims.op_LessThan @x4 @x5)
                         (Prims.op_LessThan
                          (Pulse.Lib.BoundedIntegers.pos_as_int @x4)
                          (Pulse.Lib.BoundedIntegers.pos_as_int @x5)))))
                      :qid @query.13))
                    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 Tm_arrow_655687d72a178d206837f90631a7e2f3)
                        ;; def=Pulse.Lib.BoundedIntegers.fst(31,6-218,45); use=Pulse.Lib.BoundedIntegers.fst(31,6-218,45)
                        (= Tm_abs_27371ca5beb35b63b0736038757e2f8d @x4))
                       ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                       (and
                        (forall ((@x5 Term) (@x6 Term))
                         (! (implies
                           (and
                            (HasType
                             @x5
                             (Pulse.Lib.BoundedIntegers.fits_t
                              Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                            (HasType
                             @x6
                             (Pulse.Lib.BoundedIntegers.fits_t
                              Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
                           ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Pulse.Lib.BoundedIntegers.fst(219,25-219,53)
                           (or
                            label_10
                            ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Pulse.Lib.BoundedIntegers.fst(219,25-219,53)
                            (=
                             (Prims.op_LessThanOrEqual @x5 @x6)
                             (Prims.op_LessThanOrEqual
                              (Pulse.Lib.BoundedIntegers.pos_as_int @x5)
                              (Pulse.Lib.BoundedIntegers.pos_as_int @x6)))))
                          :qid @query.15))
                        ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 Tm_arrow_ca6ce7c6460aab18aafeb048d11f6db4)
                            ;; def=Pulse.Lib.BoundedIntegers.fst(32,6-219,53); use=Pulse.Lib.BoundedIntegers.fst(32,6-219,53)
                            (= Tm_abs_7372e380d7d211382d128feb83f7663a @x5))
                           ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                           (and
                            (forall ((@x6 Term) (@x7 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x6
                                 (Pulse.Lib.BoundedIntegers.fits_t
                                  Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                                (HasType
                                 @x7
                                 (Pulse.Lib.BoundedIntegers.fits_t
                                  Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
                               ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Pulse.Lib.BoundedIntegers.fst(220,24-220,48)
                               (or
                                label_11
                                ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Pulse.Lib.BoundedIntegers.fst(220,24-220,48)
                                (=
                                 (Prims.op_GreaterThan @x6 @x7)
                                 (Prims.op_GreaterThan
                                  (Pulse.Lib.BoundedIntegers.pos_as_int @x6)
                                  (Pulse.Lib.BoundedIntegers.pos_as_int @x7)))))
                              :qid @query.17))
                            ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                            (forall ((@x6 Term))
                             (! (implies
                               (and
                                (HasType @x6 Tm_arrow_48655adc7066eeebc9e3b1616747a4c1)
                                ;; def=Pulse.Lib.BoundedIntegers.fst(33,7-220,48); use=Pulse.Lib.BoundedIntegers.fst(33,7-220,48)
                                (= Tm_abs_765ff350a65037e63a5fbcf6e69ee544 @x6))
                               ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                               (and
                                (forall ((@x7 Term) (@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x7
                                     (Pulse.Lib.BoundedIntegers.fits_t
                                      Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                                    (HasType
                                     @x8
                                     (Pulse.Lib.BoundedIntegers.fits_t
                                      Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
                                   ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Pulse.Lib.BoundedIntegers.fst(221,25-221,56)
                                   (or
                                    label_12
                                    ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Pulse.Lib.BoundedIntegers.fst(221,25-221,56)
                                    (=
                                     (Prims.op_GreaterThanOrEqual @x7 @x8)
                                     (Prims.op_GreaterThanOrEqual
                                      (Pulse.Lib.BoundedIntegers.pos_as_int @x7)
                                      (Pulse.Lib.BoundedIntegers.pos_as_int @x8)))))
                                  :qid @query.19))
                                ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                (forall ((@x7 Term))
                                 (! (implies
                                   (and
                                    (HasType @x7 Tm_arrow_879850a048e8fb589669ed66bb97b15b)
                                    ;; def=Pulse.Lib.BoundedIntegers.fst(34,7-221,56); use=Pulse.Lib.BoundedIntegers.fst(34,7-221,56)
                                    (= Tm_abs_546e55d004d408f51dcb568866a74d0a @x7))
                                   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                                   (and
                                    (forall ((@x8 Term) (@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType
                                         @x8
                                         (Pulse.Lib.BoundedIntegers.fits_t
                                          Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                                        (HasType
                                         @x9
                                         (Pulse.Lib.BoundedIntegers.fits_t
                                          Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
                                       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x10
                                            (Prims.pure_post
                                             U_zero
                                             (Pulse.Lib.BoundedIntegers.fits_t
                                              Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(35,44-35,74); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                           (>
                                            (BoxInt_proj_0
                                             (Pulse.Lib.BoundedIntegers.pos_as_int @x9))
                                            (BoxInt_proj_0 (BoxInt 0)))
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                           (BoxBool_proj_0
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                Pulse.Lib.BoundedIntegers.op_Greater@tok
                                                Prims.int)
                                               (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                Dummy_value))
                                              (Prims.op_Modulus
                                               (Pulse.Lib.BoundedIntegers.pos_as_int @x8)
                                               (Pulse.Lib.BoundedIntegers.pos_as_int @x9)))
                                             (BoxInt 0)))
                                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                           (forall ((@x11 Term))
                                            (! (implies
                                              (and
                                               (or
                                                label_13
                                                (HasType
                                                 @x11
                                                 (Pulse.Lib.BoundedIntegers.fits_t
                                                  Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
                                               ;; def=Pulse.Lib.BoundedIntegers.fst(35,114-35,130); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                               (or
                                                label_14
                                                ;; def=Pulse.Lib.BoundedIntegers.fst(35,114-35,130); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                                (=
                                                 (Pulse.Lib.BoundedIntegers.pos_as_int @x11)
                                                 (Prims.op_Modulus
                                                  (Pulse.Lib.BoundedIntegers.pos_as_int @x8)
                                                  (Pulse.Lib.BoundedIntegers.pos_as_int @x9)))))
                                              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                              (Valid
                                               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                               (ApplyTT @x10 @x11)))
                                             :pattern
                                              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                               (Valid
                                                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                                (ApplyTT @x10 @x11)))
                                             :qid @query.23)))
                                          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                          (and
                                           (implies
                                            ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(222,43-222,44)
                                            (BoxBool_proj_0
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 Pulse.Lib.BoundedIntegers.op_Greater@tok
                                                 Prims.int)
                                                (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                 Dummy_value))
                                               @x9)
                                              (BoxInt 0)))
                                            ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.BoundedIntegers.fst(222,43-222,44)
                                            (or
                                             label_15
                                             ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.BoundedIntegers.fst(222,43-222,44)
                                             (not (= @x9 (BoxInt 0)))))
                                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                           (forall ((@x11 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x11
                                                (Pulse.Lib.BoundedIntegers.fits_t
                                                 Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                                               ;; def=Pulse.Lib.BoundedIntegers.fst(222,24-222,44); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                               (= @x9 @x11))
                                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                              (forall ((@x12 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x12 Prims.int)
                                                  ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-222,44); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                                  (= (Prims.op_Modulus @x8 @x9) @x12))
                                                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                                 (and
                                                  ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                                  (or
                                                   label_16
                                                   ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                                   (BoxBool_proj_0
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        Pulse.Lib.BoundedIntegers.op_Greater@tok
                                                        Prims.int)
                                                       (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                        Dummy_value))
                                                      (Prims.op_Modulus @x8 @x9))
                                                     (BoxInt 0))))
                                                  ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                                  (forall ((@x13 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x13
                                                       (Pulse.Lib.BoundedIntegers.fits_t
                                                        Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                                                      ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                                      (= @x13 (Prims.op_Modulus @x8 @x9))
                                                      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-222,44); use=Pulse.Lib.BoundedIntegers.fst(222,24-222,44)
                                                      (= @x13 (Prims.op_Modulus @x8 @x9)))
                                                     ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                                     (forall ((@x14 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType
                                                          @x14
                                                          (Pulse.Lib.BoundedIntegers.fits_t
                                                           Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                                                         ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                                         (= @x14 @x13))
                                                        ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                        (Valid
                                                         ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                         (ApplyTT @x10 @x14)))
                                                       :qid @query.27)))
                                                    :qid @query.26))))
                                                :qid @query.25)))
                                             :qid @query.24))))
                                         :qid @query.22)))
                                      :qid @query.21))
                                    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                    (forall ((@x8 Term))
                                     (! (implies
                                       (and
                                        (HasType @x8 Tm_arrow_c3a488d27e127c4e1bd19e690b91546d)
                                        ;; def=Pulse.Lib.BoundedIntegers.fst(35,6-222,44); use=Pulse.Lib.BoundedIntegers.fst(35,6-222,44)
                                        (= Tm_abs_f34e702e282993ec5f4d9ee9d417fbc8 @x8))
                                       ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                                       (and
                                        (forall ((@x9 Term) (@x10 Term))
                                         (! (implies
                                           (and
                                            (HasType
                                             @x9
                                             (Pulse.Lib.BoundedIntegers.fits_t
                                              Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                                            (HasType
                                             @x10
                                             (Pulse.Lib.BoundedIntegers.fits_t
                                              Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
                                           ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                                           (forall ((@x11 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x11
                                                (Prims.pure_post
                                                 U_zero
                                                 (Pulse.Lib.BoundedIntegers.fits_t
                                                  Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
                                               ;; def=Pulse.Lib.BoundedIntegers.fst(36,44-36,52); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                               (not
                                                (=
                                                 (Pulse.Lib.BoundedIntegers.pos_as_int @x10)
                                                 (BoxInt 0)))
                                               ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                               (BoxBool_proj_0
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    Pulse.Lib.BoundedIntegers.op_Greater@tok
                                                    Prims.int)
                                                   (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                    Dummy_value))
                                                  (Prims.op_Division
                                                   (Pulse.Lib.BoundedIntegers.pos_as_int @x9)
                                                   (Pulse.Lib.BoundedIntegers.pos_as_int @x10)))
                                                 (BoxInt 0)))
                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                               (forall ((@x12 Term))
                                                (! (implies
                                                  (and
                                                   (or
                                                    label_17
                                                    (HasType
                                                     @x12
                                                     (Pulse.Lib.BoundedIntegers.fits_t
                                                      Tm_abs_de270ec8cd5da64b1e04bb3827d11095)))
                                                   ;; def=Pulse.Lib.BoundedIntegers.fst(36,92-36,108); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                                   (or
                                                    label_18
                                                    ;; def=Pulse.Lib.BoundedIntegers.fst(36,92-36,108); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                                    (=
                                                     (Pulse.Lib.BoundedIntegers.pos_as_int @x12)
                                                     (Prims.op_Division
                                                      (Pulse.Lib.BoundedIntegers.pos_as_int @x9)
                                                      (Pulse.Lib.BoundedIntegers.pos_as_int @x10)))))
                                                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                                  (Valid
                                                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                                   (ApplyTT @x11 @x12)))
                                                 :pattern
                                                  (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                                   (Valid
                                                    ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                                    (ApplyTT @x11 @x12)))
                                                 :qid @query.31)))
                                              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                              (and
                                               (implies
                                                ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(223,44-223,45)
                                                (BoxBool_proj_0
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     Pulse.Lib.BoundedIntegers.op_Greater@tok
                                                     Prims.int)
                                                    (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                     Dummy_value))
                                                   @x10)
                                                  (BoxInt 0)))
                                                ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.BoundedIntegers.fst(223,44-223,45)
                                                (or
                                                 label_19
                                                 ;; def=Prims.fst(648,22-648,28); use=Pulse.Lib.BoundedIntegers.fst(223,44-223,45)
                                                 (not (= @x10 (BoxInt 0)))))
                                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                               (forall ((@x12 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x12
                                                    (Pulse.Lib.BoundedIntegers.fits_t
                                                     Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                                                   ;; def=Pulse.Lib.BoundedIntegers.fst(223,24-223,45); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                                   (= @x10 @x12))
                                                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                                  (forall ((@x13 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x13 Prims.int)
                                                      ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-223,45); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                                      (= (Prims.op_Division @x9 @x10) @x13))
                                                     ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                                     (and
                                                      ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                                      (or
                                                       label_20
                                                       ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                                       (BoxBool_proj_0
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            Pulse.Lib.BoundedIntegers.op_Greater@tok
                                                            Prims.int)
                                                           (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                            Dummy_value))
                                                          (Prims.op_Division @x9 @x10))
                                                         (BoxInt 0))))
                                                      ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                                      (forall ((@x14 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType
                                                           @x14
                                                           (Pulse.Lib.BoundedIntegers.fits_t
                                                            Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                                                          ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                                          (= @x14 (Prims.op_Division @x9 @x10))
                                                          ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-223,45); use=Pulse.Lib.BoundedIntegers.fst(223,24-223,45)
                                                          (= @x14 (Prims.op_Division @x9 @x10)))
                                                         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                                         (forall ((@x15 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType
                                                              @x15
                                                              (Pulse.Lib.BoundedIntegers.fits_t
                                                               Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                                                             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                                             (= @x15 @x14))
                                                            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                            (Valid
                                                             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                             (ApplyTT @x11 @x15)))
                                                           :qid @query.35)))
                                                        :qid @query.34))))
                                                    :qid @query.33)))
                                                 :qid @query.32))))
                                             :qid @query.30)))
                                          :qid @query.29))
                                        ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                        (forall ((@x9 Term))
                                         (! (implies
                                           (and
                                            (HasType @x9 Tm_arrow_3cde5f85c2c99a6894ba2997ae56f9f8)
                                            ;; def=Pulse.Lib.BoundedIntegers.fst(36,6-223,45); use=Pulse.Lib.BoundedIntegers.fst(36,6-223,45)
                                            (= Tm_abs_eee0779ea87cf703198e628cfe4b24d7 @x9))
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(38,23-40,5); use=Pulse.Lib.BoundedIntegers.fst(224,17-224,19)
                                           (forall ((@x10 Term))
                                            (! (implies
                                              (HasType
                                               @x10
                                               (Pulse.Lib.BoundedIntegers.fits_t
                                                Tm_abs_de270ec8cd5da64b1e04bb3827d11095))
                                              ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(224,17-224,19)
                                              (or
                                               label_21
                                               ;; def=Pulse.Lib.BoundedIntegers.fst(213,21-213,26); use=Pulse.Lib.BoundedIntegers.fst(224,17-224,19)
                                               (BoxBool_proj_0
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    Pulse.Lib.BoundedIntegers.op_Greater@tok
                                                    Prims.int)
                                                   (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                    Dummy_value))
                                                  (Pulse.Lib.BoundedIntegers.pos_as_int @x10))
                                                 (BoxInt 0)))))
                                             :pattern ((Pulse.Lib.BoundedIntegers.pos_as_int @x10))
                                             :qid @query.37)))
                                          :qid @query.36))))
                                      :qid @query.28))))
                                  :qid @query.20))))
                              :qid @query.18))))
                          :qid @query.16))))
                      :qid @query.14))))
                  :qid @query.12))))
              :qid @query.7))))
          :qid @query.2))))
      :qid @query))))
  :named @query))
(set-option :rlimit 2500000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_21")
(echo "label_20")
(echo "label_19")
(echo "label_18")
(echo "label_17")
(echo "label_16")
(echo "label_15")
(echo "label_14")
(echo "label_13")
(echo "label_12")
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

; QUERY ID: (Pulse.Lib.BoundedIntegers.bounded_int_pos, 1)
; STATUS: unsat
