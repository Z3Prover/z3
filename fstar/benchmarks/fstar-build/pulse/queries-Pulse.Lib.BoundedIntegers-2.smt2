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
(declare-fun FStar.SizeT.add (Term Term) Term)
(declare-fun FStar.SizeT.div (Term Term) Term)
(declare-fun FStar.SizeT.fits (Term) Term)
(declare-fun FStar.SizeT.gt (Term Term) Term)
(declare-fun FStar.SizeT.gte (Term Term) Term)
(declare-fun FStar.SizeT.lt (Term Term) Term)
(declare-fun FStar.SizeT.lte (Term Term) Term)
(declare-fun FStar.SizeT.mod_spec (Term Term) Term)
(declare-fun FStar.SizeT.rem (Term Term) Term)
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
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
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
(declare-fun
 Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals
 (Term Term)
 Term)
(declare-fun Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v (Term Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok () Term)
; Constructor
(declare-fun Pulse.Lib.BoundedIntegers.bounded_int (Term) Term)
; token
(declare-fun Pulse.Lib.BoundedIntegers.bounded_int@tok () Term)
(declare-fun Pulse.Lib.BoundedIntegers.bounded_int_int (Dummy_sort) Term)
(declare-fun Pulse.Lib.BoundedIntegers.fits_t (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Greater_Equals (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok () Term)
(declare-fun Tm_abs_14d2b0d0c0696de9a0d700b4311e2a43 () Term)
(declare-fun Tm_abs_1c3d850187beb6f47c1eff641b705f9f () Term)
(declare-fun Tm_abs_3ac41043f5916fda181399393c3d8ba1 () Term)
(declare-fun Tm_abs_418a951de73adf75d5647448ca1e33ee () Term)
(declare-fun Tm_abs_51e2db6b7e137f88896d6321b9c301bf (Term) Term)
(declare-fun Tm_abs_6e8f37545bcb7de59c31a09ae7dc7709 () Term)
(declare-fun Tm_abs_8154ab71284c4a913019d0826babcbe6 () Term)
(declare-fun Tm_abs_cb2beec7a4fef604eeb3399dd7af7404 () Term)
(declare-fun Tm_abs_d5877b1288b93e8d3523f2652f6bfc84 () Term)
(declare-fun Tm_abs_e55f1efb8e787e6fd29c4794771ae0d5 () Term)
(declare-fun Tm_abs_f8b7175ad4f28c0bc3c11371abe1d18d () Term)
; x: t -> y: t -> Pure t
(declare-fun Tm_arrow_2005f98983732b42c0f32f1443ef819b (Term Term Term) Term)
; x: t -> y: t -> b: bool{b = (v x < v y)}
(declare-fun Tm_arrow_24d0be923ae50efe135f765200d37e4c (Term Term) Term)
; x: int -> y: int -> b: bool{b = (id x >= id y)}
(declare-fun Tm_arrow_2c388bd9024dc5968f2ac2051d66cbf1 () Term)
; _: int -> int
(declare-fun Tm_arrow_35447810753695c4fe25c93af1251992 () Term)
; x: Prims.int -> Prims.prop
(declare-fun Tm_arrow_3a9c22ddc54716caa0276c05e792d97e () Term)
; x: t -> y: t -> Prims.Pure Prims.bool
(declare-fun Tm_arrow_3ba06e4c12d431bb8decb21d117369bf () Term)
; x: t -> y: t -> Prims.Pure Prims.bool
(declare-fun Tm_arrow_4fb87aa2b11f10fff6bf118c542d6d95 () Term)
; x: t -> y: t -> Pure t
(declare-fun Tm_arrow_530f1c37a4f2c431d2660f2074118d65 (Term Term Term) Term)
; x: t -> y: t -> b: bool{b = (v x >= v y)}
(declare-fun Tm_arrow_54b8876c0a1e8c57aef13421643e1d3a (Term Term) Term)
; x: t -> y: t -> Pure t
(declare-fun Tm_arrow_74580e67f2a221c32ffcc01efe687ba2 (Term Term Term) Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> b: bool{b = (projectee.v x >= projectee.v y)}
(declare-fun Tm_arrow_7826e4205937504c893799102dc1262c () Term)
; y: t -> b: bool{b = (projectee.v x >= projectee.v y)}
(declare-fun Tm_arrow_7b6c9722d5a467ba8544f9ad151fa3d4 (Term Term Term) Term)
; x: t -> y: t -> b: bool{b = (projectee.v x >= projectee.v y)}
(declare-fun Tm_arrow_81ccf9cff57b7c23a702de2779e9bb81 (Term Term) Term)
; x: t -> y: t -> Prims.Pure Prims.bool
(declare-fun Tm_arrow_8afa17d239047ff9e126b23943854cd0 () Term)
; x: t -> y: t -> Prims.Pure Prims.bool
(declare-fun Tm_arrow_970fb1ec688ca4c284ee8ac6ccdc6d45 () Term)
; x: int -> y: int -> b: bool{b = (id x <= id y)}
(declare-fun Tm_arrow_9c7bc8eabfde210a1ed7e3e28b25a4ce () Term)
; projectee: bounded_int t -> _: t -> Prims.GTot int
(declare-fun Tm_arrow_a3365891894ca320d60c158b491d11f2 () Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> b: bool{b = (projectee.v x >= projectee.v y)}
(declare-fun Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23 (Term) Term)
; x: int -> y: int -> b: bool{b = (id x < id y)}
(declare-fun Tm_arrow_af12f091eaaf81dbb449a28881c2ba47 () Term)
; x: t -> y: t -> b: bool{b = (v x <= v y)}
(declare-fun Tm_arrow_b4fefcca33ccc8c5d81e439723e070d8 (Term Term) Term)
; x: t -> y: t -> b: bool{b = (projectee.v x >= projectee.v y)}
(declare-fun Tm_arrow_c67941173985d61b03eb5833815c72d0 (Term Term) Term)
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
; _: fits_t fits -> Prims.GTot t
(declare-fun Tm_ghost_arrow_5b3eb9b369fd60dbe26832458f1fbb6d (Term Term) Term)
; _: t -> Prims.GTot int
(declare-fun Tm_ghost_arrow_7c7fd6f0bd92993d0eb053fc53d3647b (Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_2068df505bb96b7ae2ff626581c0168f (Term Term) Term)
(declare-fun Tm_refine_207024d2522be2ff59992eb07d6dc785 (Term) Term)
(declare-fun Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b () Term)
(declare-fun Tm_refine_273f2eed36c66721a570d133ceb0e799 (Term Term Term Term) Term)
(declare-fun Tm_refine_2c9509c4fdf356ea8b390762a509ebbb (Term) Term)
(declare-fun Tm_refine_2cdd0b779b7e65376ec1ec73cce4cdb4 (Term Term Term) Term)
(declare-fun Tm_refine_2fa5cf54e8b3b6f52e5eb44bd038d58d (Term Term) Term)
(declare-fun Tm_refine_31989e8abdc6ba5299e22d3a8f67c3d3 (Term Term) Term)
(declare-fun Tm_refine_32d3ffa59ff922666b66efa200e0f77d (Term Term Term) Term)
(declare-fun Tm_refine_3794f0be703da817a572380f72b813d3 (Term Term Term Term) Term)
(declare-fun Tm_refine_38ce9442adebae4d75bbe3c281dbb3a6 (Term Term Term) Term)
(declare-fun Tm_refine_50c22e3613053f7070cbf8fb7d96f9c3 (Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_55034eb0b7285efc4cb3be441d0a887c (Term Term Term) Term)
(declare-fun Tm_refine_7345e45a081c530b535520410af62181 (Term Term) Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_7df43cb9feb536df62477b7b30ce1682 () Term)
(declare-fun Tm_refine_839ce6d58012d733d9f3ff233d62acf0 () Term)
(declare-fun Tm_refine_88d8ea78852f4a1221620757d8432af9 (Term Term) Term)
(declare-fun Tm_refine_92f2f20f00cb8521034edbe18626f521 (Term Term) Term)
(declare-fun Tm_refine_9b6814fd42e45bedf339f7a6d66952ad (Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_9d7ec74f4769f0fc0a7fcc42f2112ab2 (Term Term) Term)
(declare-fun Tm_refine_af6a22a26901b935247847c8aec50b22 (Term Term) Term)
(declare-fun Tm_refine_b0da9631d68d0c14bcd2b23c747e4caa (Term Term Term Term) Term)
(declare-fun Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1 () Term)
(declare-fun Tm_refine_ce32fa128b1462de9e092637c8c505fc (Term Term) Term)
(declare-fun Tm_refine_d0e26b5396345241439382488d6d50cb (Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_e6732b16454005b0e0a7beb2c775731f (Term Term Term Term) Term)
(declare-fun Tm_refine_f448e14e94546108c9b377f649f2a36b (Term Term) Term)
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
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok))
  :named @kick_partial_app_ff527e293ee25aade4c037b0d6e947a9))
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
; interpretation_Tm_arrow_3ba06e4c12d431bb8decb21d117369bf
;;; Fact-ids: Name FStar.SizeT.lt; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(167,12-167,26); use=FStar.SizeT.fsti(167,12-167,26)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_3ba06e4c12d431bb8decb21d117369bf)
     (and
      ;; def=FStar.SizeT.fsti(167,12-167,26); use=FStar.SizeT.fsti(167,12-167,26)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (FStar.SizeT.t Dummy_value)) (HasType @x2 (FStar.SizeT.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_31989e8abdc6ba5299e22d3a8f67c3d3 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.SizeT_interpretation_Tm_arrow_3ba06e4c12d431bb8decb21d117369bf.1))
      (IsTotFun @x0)
      ;; def=FStar.SizeT.fsti(167,12-167,26); use=FStar.SizeT.fsti(167,12-167,26)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.SizeT.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.SizeT_interpretation_Tm_arrow_3ba06e4c12d431bb8decb21d117369bf.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_3ba06e4c12d431bb8decb21d117369bf))
    :qid FStar.SizeT_interpretation_Tm_arrow_3ba06e4c12d431bb8decb21d117369bf))
  :named FStar.SizeT_interpretation_Tm_arrow_3ba06e4c12d431bb8decb21d117369bf))
; interpretation_Tm_arrow_4fb87aa2b11f10fff6bf118c542d6d95
;;; Fact-ids: Name FStar.SizeT.gt; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(157,12-157,26); use=FStar.SizeT.fsti(157,12-157,26)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_4fb87aa2b11f10fff6bf118c542d6d95)
     (and
      ;; def=FStar.SizeT.fsti(157,12-157,26); use=FStar.SizeT.fsti(157,12-157,26)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (FStar.SizeT.t Dummy_value)) (HasType @x2 (FStar.SizeT.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_88d8ea78852f4a1221620757d8432af9 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.SizeT_interpretation_Tm_arrow_4fb87aa2b11f10fff6bf118c542d6d95.1))
      (IsTotFun @x0)
      ;; def=FStar.SizeT.fsti(157,12-157,26); use=FStar.SizeT.fsti(157,12-157,26)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.SizeT.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.SizeT_interpretation_Tm_arrow_4fb87aa2b11f10fff6bf118c542d6d95.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_4fb87aa2b11f10fff6bf118c542d6d95))
    :qid FStar.SizeT_interpretation_Tm_arrow_4fb87aa2b11f10fff6bf118c542d6d95))
  :named FStar.SizeT_interpretation_Tm_arrow_4fb87aa2b11f10fff6bf118c542d6d95))
; interpretation_Tm_arrow_8afa17d239047ff9e126b23943854cd0
;;; Fact-ids: Name FStar.SizeT.lte; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(172,14-172,28); use=FStar.SizeT.fsti(172,14-172,28)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_8afa17d239047ff9e126b23943854cd0)
     (and
      ;; def=FStar.SizeT.fsti(172,14-172,28); use=FStar.SizeT.fsti(172,14-172,28)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (FStar.SizeT.t Dummy_value)) (HasType @x2 (FStar.SizeT.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_2fa5cf54e8b3b6f52e5eb44bd038d58d @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.SizeT_interpretation_Tm_arrow_8afa17d239047ff9e126b23943854cd0.1))
      (IsTotFun @x0)
      ;; def=FStar.SizeT.fsti(172,14-172,28); use=FStar.SizeT.fsti(172,14-172,28)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.SizeT.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.SizeT_interpretation_Tm_arrow_8afa17d239047ff9e126b23943854cd0.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_8afa17d239047ff9e126b23943854cd0))
    :qid FStar.SizeT_interpretation_Tm_arrow_8afa17d239047ff9e126b23943854cd0))
  :named FStar.SizeT_interpretation_Tm_arrow_8afa17d239047ff9e126b23943854cd0))
; interpretation_Tm_arrow_970fb1ec688ca4c284ee8ac6ccdc6d45
;;; Fact-ids: Name FStar.SizeT.gte; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(162,13-162,27); use=FStar.SizeT.fsti(162,13-162,27)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_970fb1ec688ca4c284ee8ac6ccdc6d45)
     (and
      ;; def=FStar.SizeT.fsti(162,13-162,27); use=FStar.SizeT.fsti(162,13-162,27)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (FStar.SizeT.t Dummy_value)) (HasType @x2 (FStar.SizeT.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_f448e14e94546108c9b377f649f2a36b @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.SizeT_interpretation_Tm_arrow_970fb1ec688ca4c284ee8ac6ccdc6d45.1))
      (IsTotFun @x0)
      ;; def=FStar.SizeT.fsti(162,13-162,27); use=FStar.SizeT.fsti(162,13-162,27)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.SizeT.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.SizeT_interpretation_Tm_arrow_970fb1ec688ca4c284ee8ac6ccdc6d45.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_970fb1ec688ca4c284ee8ac6ccdc6d45))
    :qid FStar.SizeT_interpretation_Tm_arrow_970fb1ec688ca4c284ee8ac6ccdc6d45))
  :named FStar.SizeT_interpretation_Tm_arrow_970fb1ec688ca4c284ee8ac6ccdc6d45))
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
; Equation for FStar.SizeT.mod_spec
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(134,4-134,12); use=FStar.SizeT.fsti(134,4-134,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.SizeT.mod_spec @x0 @x1)
     (Prims.op_Subtraction @x0 (Prims.op_Star (Prims.op_Division @x0 @x1) @x1)))
    :pattern ((FStar.SizeT.mod_spec @x0 @x1))
    :qid equation_FStar.SizeT.mod_spec))
  :named equation_FStar.SizeT.mod_spec))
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
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; haseq for Tm_refine_2068df505bb96b7ae2ff626581c0168f
;;; Fact-ids: Name FStar.SizeT.div; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(128,37-128,38); use=FStar.SizeT.fsti(128,37-128,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2068df505bb96b7ae2ff626581c0168f @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.SizeT.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2068df505bb96b7ae2ff626581c0168f @x0 @x1))))
    :qid haseqTm_refine_2068df505bb96b7ae2ff626581c0168f))
  :named haseqTm_refine_2068df505bb96b7ae2ff626581c0168f))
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
; haseq for Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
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
; haseq for Tm_refine_2fa5cf54e8b3b6f52e5eb44bd038d58d
;;; Fact-ids: Name FStar.SizeT.lte; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(172,24-172,28); use=FStar.SizeT.fsti(172,24-172,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2fa5cf54e8b3b6f52e5eb44bd038d58d @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2fa5cf54e8b3b6f52e5eb44bd038d58d @x0 @x1))))
    :qid haseqTm_refine_2fa5cf54e8b3b6f52e5eb44bd038d58d))
  :named haseqTm_refine_2fa5cf54e8b3b6f52e5eb44bd038d58d))
; haseq for Tm_refine_31989e8abdc6ba5299e22d3a8f67c3d3
;;; Fact-ids: Name FStar.SizeT.lt; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(167,22-167,26); use=FStar.SizeT.fsti(167,22-167,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_31989e8abdc6ba5299e22d3a8f67c3d3 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_31989e8abdc6ba5299e22d3a8f67c3d3 @x0 @x1))))
    :qid haseqTm_refine_31989e8abdc6ba5299e22d3a8f67c3d3))
  :named haseqTm_refine_31989e8abdc6ba5299e22d3a8f67c3d3))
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
; haseq for Tm_refine_7345e45a081c530b535520410af62181
;;; Fact-ids: Name FStar.SizeT.add; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(115,24-115,25); use=FStar.SizeT.fsti(115,24-115,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7345e45a081c530b535520410af62181 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.SizeT.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7345e45a081c530b535520410af62181 @x0 @x1))))
    :qid haseqTm_refine_7345e45a081c530b535520410af62181))
  :named haseqTm_refine_7345e45a081c530b535520410af62181))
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
; haseq for Tm_refine_839ce6d58012d733d9f3ff233d62acf0
;;; Fact-ids: Name FStar.SizeT.div; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_839ce6d58012d733d9f3ff233d62acf0))
   (Valid (Prims.hasEq U_zero (FStar.SizeT.t Dummy_value))))
  :named haseqTm_refine_839ce6d58012d733d9f3ff233d62acf0))
; haseq for Tm_refine_88d8ea78852f4a1221620757d8432af9
;;; Fact-ids: Name FStar.SizeT.gt; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(157,22-157,26); use=FStar.SizeT.fsti(157,22-157,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_88d8ea78852f4a1221620757d8432af9 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_88d8ea78852f4a1221620757d8432af9 @x0 @x1))))
    :qid haseqTm_refine_88d8ea78852f4a1221620757d8432af9))
  :named haseqTm_refine_88d8ea78852f4a1221620757d8432af9))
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
; haseq for Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
; haseq for Tm_refine_ce32fa128b1462de9e092637c8c505fc
;;; Fact-ids: Name FStar.SizeT.rem; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(142,37-142,38); use=FStar.SizeT.fsti(142,37-142,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ce32fa128b1462de9e092637c8c505fc @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.SizeT.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ce32fa128b1462de9e092637c8c505fc @x0 @x1))))
    :qid haseqTm_refine_ce32fa128b1462de9e092637c8c505fc))
  :named haseqTm_refine_ce32fa128b1462de9e092637c8c505fc))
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
; haseq for Tm_refine_f448e14e94546108c9b377f649f2a36b
;;; Fact-ids: Name FStar.SizeT.gte; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(162,23-162,27); use=FStar.SizeT.fsti(162,23-162,27)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f448e14e94546108c9b377f649f2a36b @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f448e14e94546108c9b377f649f2a36b @x0 @x1))))
    :qid haseqTm_refine_f448e14e94546108c9b377f649f2a36b))
  :named haseqTm_refine_f448e14e94546108c9b377f649f2a36b))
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
; kinding_Tm_arrow_3ba06e4c12d431bb8decb21d117369bf
;;; Fact-ids: Name FStar.SizeT.lt; Namespace FStar.SizeT
(assert
 (! (HasType Tm_arrow_3ba06e4c12d431bb8decb21d117369bf (Tm_type U_zero))
  :named kinding_Tm_arrow_3ba06e4c12d431bb8decb21d117369bf))
; kinding_Tm_arrow_4fb87aa2b11f10fff6bf118c542d6d95
;;; Fact-ids: Name FStar.SizeT.gt; Namespace FStar.SizeT
(assert
 (! (HasType Tm_arrow_4fb87aa2b11f10fff6bf118c542d6d95 (Tm_type U_zero))
  :named kinding_Tm_arrow_4fb87aa2b11f10fff6bf118c542d6d95))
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
; kinding_Tm_arrow_8afa17d239047ff9e126b23943854cd0
;;; Fact-ids: Name FStar.SizeT.lte; Namespace FStar.SizeT
(assert
 (! (HasType Tm_arrow_8afa17d239047ff9e126b23943854cd0 (Tm_type U_zero))
  :named kinding_Tm_arrow_8afa17d239047ff9e126b23943854cd0))
; kinding_Tm_arrow_970fb1ec688ca4c284ee8ac6ccdc6d45
;;; Fact-ids: Name FStar.SizeT.gte; Namespace FStar.SizeT
(assert
 (! (HasType Tm_arrow_970fb1ec688ca4c284ee8ac6ccdc6d45 (Tm_type U_zero))
  :named kinding_Tm_arrow_970fb1ec688ca4c284ee8ac6ccdc6d45))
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
; kinding_Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,8)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23))
  :named kinding_Tm_arrow_a6fc546c29938ca7a27bd7a71e382b23))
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
; kinding_Tm_arrow_c67941173985d61b03eb5833815c72d0
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-34,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-34,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_c67941173985d61b03eb5833815c72d0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c67941173985d61b03eb5833815c72d0 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c67941173985d61b03eb5833815c72d0))
  :named kinding_Tm_arrow_c67941173985d61b03eb5833815c72d0))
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
;;; Fact-ids: Name FStar.SizeT.div; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(128,37-128,38); use=FStar.SizeT.fsti(128,37-128,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2068df505bb96b7ae2ff626581c0168f @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.SizeT.t Dummy_value))
      ;; def=FStar.SizeT.fsti(130,21-130,36); use=FStar.SizeT.fsti(130,21-130,36)
      (= (Prims.op_Division (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)) (FStar.SizeT.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2068df505bb96b7ae2ff626581c0168f @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2068df505bb96b7ae2ff626581c0168f))
  :named refinement_interpretation_Tm_refine_2068df505bb96b7ae2ff626581c0168f))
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
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(134,29-134,54); use=FStar.SizeT.fsti(134,29-134,54)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.SizeT.fsti(134,36-134,42); use=FStar.SizeT.fsti(134,36-134,42)
      (Valid
       ;; def=FStar.SizeT.fsti(134,36-134,42); use=FStar.SizeT.fsti(134,36-134,42)
       (FStar.SizeT.fits @x1))
      ;; def=FStar.SizeT.fsti(134,46-134,52); use=FStar.SizeT.fsti(134,46-134,52)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
    :qid refinement_interpretation_Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
  :named refinement_interpretation_Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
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
;;; Fact-ids: Name FStar.SizeT.lte; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(172,24-172,28); use=FStar.SizeT.fsti(172,24-172,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2fa5cf54e8b3b6f52e5eb44bd038d58d @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=FStar.SizeT.fsti(174,21-174,38); use=FStar.SizeT.fsti(174,21-174,38)
      (= @x1 (Prims.op_LessThanOrEqual (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2fa5cf54e8b3b6f52e5eb44bd038d58d @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2fa5cf54e8b3b6f52e5eb44bd038d58d))
  :named refinement_interpretation_Tm_refine_2fa5cf54e8b3b6f52e5eb44bd038d58d))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.lt; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(167,22-167,26); use=FStar.SizeT.fsti(167,22-167,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_31989e8abdc6ba5299e22d3a8f67c3d3 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=FStar.SizeT.fsti(169,21-169,37); use=FStar.SizeT.fsti(169,21-169,37)
      (= @x1 (Prims.op_LessThan (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_31989e8abdc6ba5299e22d3a8f67c3d3 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_31989e8abdc6ba5299e22d3a8f67c3d3))
  :named refinement_interpretation_Tm_refine_31989e8abdc6ba5299e22d3a8f67c3d3))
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
;;; Fact-ids: Name FStar.SizeT.add; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(115,24-115,25); use=FStar.SizeT.fsti(115,24-115,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7345e45a081c530b535520410af62181 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.SizeT.t Dummy_value))
      ;; def=FStar.SizeT.fsti(117,21-117,37); use=FStar.SizeT.fsti(117,21-117,37)
      (= (FStar.SizeT.v @x1) (Prims.op_Addition (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7345e45a081c530b535520410af62181 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_7345e45a081c530b535520410af62181))
  :named refinement_interpretation_Tm_refine_7345e45a081c530b535520410af62181))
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
;;; Fact-ids: Name FStar.SizeT.div; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(128,14-128,29); use=FStar.SizeT.fsti(128,14-128,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_839ce6d58012d733d9f3ff233d62acf0)
     (and
      (HasTypeFuel @u0 @x1 (FStar.SizeT.t Dummy_value))
      ;; def=FStar.SizeT.fsti(128,19-128,27); use=FStar.SizeT.fsti(128,19-128,27)
      (not (= (FStar.SizeT.v @x1) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_839ce6d58012d733d9f3ff233d62acf0))
    :qid refinement_interpretation_Tm_refine_839ce6d58012d733d9f3ff233d62acf0))
  :named refinement_interpretation_Tm_refine_839ce6d58012d733d9f3ff233d62acf0))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.gt; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(157,22-157,26); use=FStar.SizeT.fsti(157,22-157,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_88d8ea78852f4a1221620757d8432af9 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=FStar.SizeT.fsti(159,21-159,37); use=FStar.SizeT.fsti(159,21-159,37)
      (= @x1 (Prims.op_GreaterThan (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_88d8ea78852f4a1221620757d8432af9 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_88d8ea78852f4a1221620757d8432af9))
  :named refinement_interpretation_Tm_refine_88d8ea78852f4a1221620757d8432af9))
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
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(134,13-134,28); use=FStar.SizeT.fsti(134,13-134,28)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.SizeT.fsti(134,20-134,26); use=FStar.SizeT.fsti(134,20-134,26)
      (Valid
       ;; def=FStar.SizeT.fsti(134,20-134,26); use=FStar.SizeT.fsti(134,20-134,26)
       (FStar.SizeT.fits @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
    :qid refinement_interpretation_Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
  :named refinement_interpretation_Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.rem; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(142,37-142,38); use=FStar.SizeT.fsti(142,37-142,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ce32fa128b1462de9e092637c8c505fc @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.SizeT.t Dummy_value))
      ;; def=FStar.SizeT.fsti(144,21-144,47); use=FStar.SizeT.fsti(144,21-144,47)
      (= (FStar.SizeT.mod_spec (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)) (FStar.SizeT.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ce32fa128b1462de9e092637c8c505fc @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ce32fa128b1462de9e092637c8c505fc))
  :named refinement_interpretation_Tm_refine_ce32fa128b1462de9e092637c8c505fc))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.gte; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(162,23-162,27); use=FStar.SizeT.fsti(162,23-162,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f448e14e94546108c9b377f649f2a36b @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=FStar.SizeT.fsti(164,21-164,38); use=FStar.SizeT.fsti(164,21-164,38)
      (= @x1 (Prims.op_GreaterThanOrEqual (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f448e14e94546108c9b377f649f2a36b @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f448e14e94546108c9b377f649f2a36b))
  :named refinement_interpretation_Tm_refine_f448e14e94546108c9b377f649f2a36b))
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
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.div; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(128,37-128,38); use=FStar.SizeT.fsti(128,37-128,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2068df505bb96b7ae2ff626581c0168f @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2068df505bb96b7ae2ff626581c0168f @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2068df505bb96b7ae2ff626581c0168f))
  :named refinement_kinding_Tm_refine_2068df505bb96b7ae2ff626581c0168f))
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
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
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
;;; Fact-ids: Name FStar.SizeT.lte; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(172,24-172,28); use=FStar.SizeT.fsti(172,24-172,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2fa5cf54e8b3b6f52e5eb44bd038d58d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2fa5cf54e8b3b6f52e5eb44bd038d58d @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2fa5cf54e8b3b6f52e5eb44bd038d58d))
  :named refinement_kinding_Tm_refine_2fa5cf54e8b3b6f52e5eb44bd038d58d))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.lt; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(167,22-167,26); use=FStar.SizeT.fsti(167,22-167,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_31989e8abdc6ba5299e22d3a8f67c3d3 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_31989e8abdc6ba5299e22d3a8f67c3d3 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_31989e8abdc6ba5299e22d3a8f67c3d3))
  :named refinement_kinding_Tm_refine_31989e8abdc6ba5299e22d3a8f67c3d3))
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
;;; Fact-ids: Name FStar.SizeT.add; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(115,24-115,25); use=FStar.SizeT.fsti(115,24-115,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_7345e45a081c530b535520410af62181 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7345e45a081c530b535520410af62181 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7345e45a081c530b535520410af62181))
  :named refinement_kinding_Tm_refine_7345e45a081c530b535520410af62181))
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
;;; Fact-ids: Name FStar.SizeT.div; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_839ce6d58012d733d9f3ff233d62acf0 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_839ce6d58012d733d9f3ff233d62acf0))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.gt; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(157,22-157,26); use=FStar.SizeT.fsti(157,22-157,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_88d8ea78852f4a1221620757d8432af9 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_88d8ea78852f4a1221620757d8432af9 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_88d8ea78852f4a1221620757d8432af9))
  :named refinement_kinding_Tm_refine_88d8ea78852f4a1221620757d8432af9))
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
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.rem; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(142,37-142,38); use=FStar.SizeT.fsti(142,37-142,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ce32fa128b1462de9e092637c8c505fc @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ce32fa128b1462de9e092637c8c505fc @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ce32fa128b1462de9e092637c8c505fc))
  :named refinement_kinding_Tm_refine_ce32fa128b1462de9e092637c8c505fc))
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
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Greater_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-34,54); use=Pulse.Lib.BoundedIntegers.fst(34,28-34,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e6732b16454005b0e0a7beb2c775731f @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e6732b16454005b0e0a7beb2c775731f @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e6732b16454005b0e0a7beb2c775731f))
  :named refinement_kinding_Tm_refine_e6732b16454005b0e0a7beb2c775731f))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.gte; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(162,23-162,27); use=FStar.SizeT.fsti(162,23-162,27)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f448e14e94546108c9b377f649f2a36b @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f448e14e94546108c9b377f649f2a36b @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f448e14e94546108c9b377f649f2a36b))
  :named refinement_kinding_Tm_refine_f448e14e94546108c9b377f649f2a36b))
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
;;; Fact-ids: Name FStar.SizeT.add; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(115,4-115,7); use=FStar.SizeT.fsti(115,4-115,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.SizeT.fsti(116,12-116,30); use=FStar.SizeT.fsti(116,12-116,30)
      (Valid
       ;; def=FStar.SizeT.fsti(116,12-116,30); use=FStar.SizeT.fsti(116,12-116,30)
       (FStar.SizeT.fits (Prims.op_Addition (FStar.SizeT.v @x0) (FStar.SizeT.v @x1))))
      (HasType @x0 (FStar.SizeT.t Dummy_value))
      (HasType @x1 (FStar.SizeT.t Dummy_value)))
     (HasType (FStar.SizeT.add @x0 @x1) (Tm_refine_7345e45a081c530b535520410af62181 @x0 @x1)))
    :pattern ((FStar.SizeT.add @x0 @x1))
    :qid typing_FStar.SizeT.add))
  :named typing_FStar.SizeT.add))
; free var typing
;;; Fact-ids: Name FStar.SizeT.div; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(128,4-128,7); use=FStar.SizeT.fsti(128,4-128,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.SizeT.t Dummy_value))
      (HasType @x1 Tm_refine_839ce6d58012d733d9f3ff233d62acf0))
     (HasType (FStar.SizeT.div @x0 @x1) (Tm_refine_2068df505bb96b7ae2ff626581c0168f @x0 @x1)))
    :pattern ((FStar.SizeT.div @x0 @x1))
    :qid typing_FStar.SizeT.div))
  :named typing_FStar.SizeT.div))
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
;;; Fact-ids: Name FStar.SizeT.gt; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(157,4-157,6); use=FStar.SizeT.fsti(157,4-157,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.SizeT.t Dummy_value)) (HasType @x1 (FStar.SizeT.t Dummy_value)))
     (HasType (FStar.SizeT.gt @x0 @x1) (Tm_refine_88d8ea78852f4a1221620757d8432af9 @x0 @x1)))
    :pattern ((FStar.SizeT.gt @x0 @x1))
    :qid typing_FStar.SizeT.gt))
  :named typing_FStar.SizeT.gt))
; free var typing
;;; Fact-ids: Name FStar.SizeT.gte; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(162,4-162,7); use=FStar.SizeT.fsti(162,4-162,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.SizeT.t Dummy_value)) (HasType @x1 (FStar.SizeT.t Dummy_value)))
     (HasType (FStar.SizeT.gte @x0 @x1) (Tm_refine_f448e14e94546108c9b377f649f2a36b @x0 @x1)))
    :pattern ((FStar.SizeT.gte @x0 @x1))
    :qid typing_FStar.SizeT.gte))
  :named typing_FStar.SizeT.gte))
; free var typing
;;; Fact-ids: Name FStar.SizeT.lt; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(167,4-167,6); use=FStar.SizeT.fsti(167,4-167,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.SizeT.t Dummy_value)) (HasType @x1 (FStar.SizeT.t Dummy_value)))
     (HasType (FStar.SizeT.lt @x0 @x1) (Tm_refine_31989e8abdc6ba5299e22d3a8f67c3d3 @x0 @x1)))
    :pattern ((FStar.SizeT.lt @x0 @x1))
    :qid typing_FStar.SizeT.lt))
  :named typing_FStar.SizeT.lt))
; free var typing
;;; Fact-ids: Name FStar.SizeT.lte; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(172,4-172,7); use=FStar.SizeT.fsti(172,4-172,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.SizeT.t Dummy_value)) (HasType @x1 (FStar.SizeT.t Dummy_value)))
     (HasType (FStar.SizeT.lte @x0 @x1) (Tm_refine_2fa5cf54e8b3b6f52e5eb44bd038d58d @x0 @x1)))
    :pattern ((FStar.SizeT.lte @x0 @x1))
    :qid typing_FStar.SizeT.lte))
  :named typing_FStar.SizeT.lte))
; free var typing
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(134,4-134,12); use=FStar.SizeT.fsti(134,4-134,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1)
      (HasType @x1 Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
     (HasType (FStar.SizeT.mod_spec @x0 @x1) Tm_refine_7df43cb9feb536df62477b7b30ce1682))
    :pattern ((FStar.SizeT.mod_spec @x0 @x1))
    :qid typing_FStar.SizeT.mod_spec))
  :named typing_FStar.SizeT.mod_spec))
; free var typing
;;; Fact-ids: Name FStar.SizeT.rem; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(142,4-142,7); use=FStar.SizeT.fsti(142,4-142,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.SizeT.t Dummy_value))
      (HasType @x1 Tm_refine_839ce6d58012d733d9f3ff233d62acf0))
     (HasType (FStar.SizeT.rem @x0 @x1) (Tm_refine_ce32fa128b1462de9e092637c8c505fc @x0 @x1)))
    :pattern ((FStar.SizeT.rem @x0 @x1))
    :qid typing_FStar.SizeT.rem))
  :named typing_FStar.SizeT.rem))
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


(declare-fun Tm_abs_c8405049f7f52c2539b40cb8f7e09595 () Term)
; typing_Tm_abs_c8405049f7f52c2539b40cb8f7e09595
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_c8405049f7f52c2539b40cb8f7e09595 Tm_arrow_3a9c22ddc54716caa0276c05e792d97e)
  :named typing_Tm_abs_c8405049f7f52c2539b40cb8f7e09595))
; interpretation_Tm_abs_c8405049f7f52c2539b40cb8f7e09595
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(232,21-232,49); use=Pulse.Lib.BoundedIntegers.fst(232,21-232,49)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_c8405049f7f52c2539b40cb8f7e09595 @x0)
     (Prims.l_and
      (Prims.b2t
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
          (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
         @x0)
        (BoxInt 0)))
      (FStar.SizeT.fits @x0)))
    :pattern ((ApplyTT Tm_abs_c8405049f7f52c2539b40cb8f7e09595 @x0))
    :qid interpretation_Tm_abs_c8405049f7f52c2539b40cb8f7e09595))
  :named interpretation_Tm_abs_c8405049f7f52c2539b40cb8f7e09595))



; _: fits_t (fun x -> x >= 0 /\ fits x) -> Prims.GTot t
(declare-fun Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67 () Term)
; kinding_Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67
;;; Fact-ids: 
(assert
 (! (HasType Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67 (Tm_type U_zero))
  :named kinding_Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67))
; interpretation_Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67)
     ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Prims.fst(422,7-422,10)
     (forall ((@x1 Term))
      (! (implies
        (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_c8405049f7f52c2539b40cb8f7e09595))
        (HasType (ApplyTT @x0 @x1) (FStar.SizeT.t Dummy_value)))
       :pattern ((ApplyTT @x0 @x1))
       :qid
        Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67.1)))
    :pattern ((HasTypeZ @x0 Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67))



; x: t -> y: t -> Pure t
(declare-fun Tm_arrow_faa25a210f857a4b94ead66abcf62a08 () Term)
; kinding_Tm_arrow_faa25a210f857a4b94ead66abcf62a08
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_faa25a210f857a4b94ead66abcf62a08 (Tm_type U_zero))
  :named kinding_Tm_arrow_faa25a210f857a4b94ead66abcf62a08))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_faa25a210f857a4b94ead66abcf62a08)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_faa25a210f857a4b94ead66abcf62a08))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_faa25a210f857a4b94ead66abcf62a08))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_faa25a210f857a4b94ead66abcf62a08))
; interpretation_Tm_arrow_faa25a210f857a4b94ead66abcf62a08
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_faa25a210f857a4b94ead66abcf62a08)
     (and
      ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(232,21-232,27); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (Prims.op_Addition (FStar.SizeT.v @x1) (FStar.SizeT.v @x2)))
            (BoxInt 0)))
          ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Prims.fst(422,7-422,10)
          (Valid
           ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Prims.fst(422,7-422,10)
           (FStar.SizeT.fits (Prims.op_Addition (FStar.SizeT.v @x1) (FStar.SizeT.v @x2))))
          (HasType @x1 (FStar.SizeT.t Dummy_value))
          (HasType @x2 (FStar.SizeT.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_7345e45a081c530b535520410af62181 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_faa25a210f857a4b94ead66abcf62a08.1))
      (IsTotFun @x0)
      ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.SizeT.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_faa25a210f857a4b94ead66abcf62a08.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_faa25a210f857a4b94ead66abcf62a08))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_faa25a210f857a4b94ead66abcf62a08))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_faa25a210f857a4b94ead66abcf62a08))



; x: t -> y: t -> Pure t
(declare-fun Tm_arrow_1503685132e085e8f33d30b7e35c254c () Term)
; kinding_Tm_arrow_1503685132e085e8f33d30b7e35c254c
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_1503685132e085e8f33d30b7e35c254c (Tm_type U_zero))
  :named kinding_Tm_arrow_1503685132e085e8f33d30b7e35c254c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1503685132e085e8f33d30b7e35c254c)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1503685132e085e8f33d30b7e35c254c))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_1503685132e085e8f33d30b7e35c254c))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_1503685132e085e8f33d30b7e35c254c))
; interpretation_Tm_arrow_1503685132e085e8f33d30b7e35c254c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1503685132e085e8f33d30b7e35c254c)
     (and
      ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(232,21-232,27); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (Prims.op_Subtraction (FStar.SizeT.v @x1) (FStar.SizeT.v @x2)))
            (BoxInt 0)))
          ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Prims.fst(422,7-422,10)
          (Valid
           ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Prims.fst(422,7-422,10)
           (FStar.SizeT.fits (Prims.op_Subtraction (FStar.SizeT.v @x1) (FStar.SizeT.v @x2))))
          (HasType @x1 (FStar.SizeT.t Dummy_value))
          (HasType @x2 (FStar.SizeT.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_d0e26b5396345241439382488d6d50cb @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_1503685132e085e8f33d30b7e35c254c.1))
      (IsTotFun @x0)
      ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.SizeT.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_1503685132e085e8f33d30b7e35c254c.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_1503685132e085e8f33d30b7e35c254c))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_1503685132e085e8f33d30b7e35c254c))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_1503685132e085e8f33d30b7e35c254c))









(declare-fun Tm_refine_a871f294f85f704f278fae02656b3614 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a871f294f85f704f278fae02656b3614 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a871f294f85f704f278fae02656b3614 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a871f294f85f704f278fae02656b3614))
  :named refinement_kinding_Tm_refine_a871f294f85f704f278fae02656b3614))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a871f294f85f704f278fae02656b3614 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.SizeT.t Dummy_value))
      ;; def=Pulse.Lib.BoundedIntegers.fst(35,114-35,130); use=Prims.fst(422,7-422,10)
      (= (FStar.SizeT.v @x1) (Prims.op_Modulus (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a871f294f85f704f278fae02656b3614 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a871f294f85f704f278fae02656b3614))
  :named refinement_interpretation_Tm_refine_a871f294f85f704f278fae02656b3614))
; haseq for Tm_refine_a871f294f85f704f278fae02656b3614
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a871f294f85f704f278fae02656b3614 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.SizeT.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a871f294f85f704f278fae02656b3614 @x0 @x1))))
    :qid haseqTm_refine_a871f294f85f704f278fae02656b3614))
  :named haseqTm_refine_a871f294f85f704f278fae02656b3614))

; x: t -> y: t -> Pure t
(declare-fun Tm_arrow_8f3cf1e0e258ad0d3142fce18e161007 () Term)
; kinding_Tm_arrow_8f3cf1e0e258ad0d3142fce18e161007
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_8f3cf1e0e258ad0d3142fce18e161007 (Tm_type U_zero))
  :named kinding_Tm_arrow_8f3cf1e0e258ad0d3142fce18e161007))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_8f3cf1e0e258ad0d3142fce18e161007)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_8f3cf1e0e258ad0d3142fce18e161007))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_8f3cf1e0e258ad0d3142fce18e161007))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_8f3cf1e0e258ad0d3142fce18e161007))
; interpretation_Tm_arrow_8f3cf1e0e258ad0d3142fce18e161007
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_8f3cf1e0e258ad0d3142fce18e161007)
     (and
      ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(35,44-35,74); use=Prims.fst(422,7-422,10)
          (> (BoxInt_proj_0 (FStar.SizeT.v @x2)) (BoxInt_proj_0 (BoxInt 0)))
          ;; def=Pulse.Lib.BoundedIntegers.fst(232,21-232,27); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (Prims.op_Modulus (FStar.SizeT.v @x1) (FStar.SizeT.v @x2)))
            (BoxInt 0)))
          ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Prims.fst(422,7-422,10)
          (Valid
           ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Prims.fst(422,7-422,10)
           (FStar.SizeT.fits (Prims.op_Modulus (FStar.SizeT.v @x1) (FStar.SizeT.v @x2))))
          (HasType @x1 (FStar.SizeT.t Dummy_value))
          (HasType @x2 (FStar.SizeT.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_a871f294f85f704f278fae02656b3614 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_8f3cf1e0e258ad0d3142fce18e161007.1))
      (IsTotFun @x0)
      ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.SizeT.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_8f3cf1e0e258ad0d3142fce18e161007.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_8f3cf1e0e258ad0d3142fce18e161007))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_8f3cf1e0e258ad0d3142fce18e161007))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_8f3cf1e0e258ad0d3142fce18e161007))

(declare-fun Tm_refine_5ab76dee75c723f8e3bfbb07b5fd03d0 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_5ab76dee75c723f8e3bfbb07b5fd03d0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5ab76dee75c723f8e3bfbb07b5fd03d0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5ab76dee75c723f8e3bfbb07b5fd03d0))
  :named refinement_kinding_Tm_refine_5ab76dee75c723f8e3bfbb07b5fd03d0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5ab76dee75c723f8e3bfbb07b5fd03d0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.SizeT.t Dummy_value))
      ;; def=Pulse.Lib.BoundedIntegers.fst(36,92-36,108); use=Prims.fst(422,7-422,10)
      (= (FStar.SizeT.v @x1) (Prims.op_Division (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5ab76dee75c723f8e3bfbb07b5fd03d0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_5ab76dee75c723f8e3bfbb07b5fd03d0))
  :named refinement_interpretation_Tm_refine_5ab76dee75c723f8e3bfbb07b5fd03d0))
; haseq for Tm_refine_5ab76dee75c723f8e3bfbb07b5fd03d0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5ab76dee75c723f8e3bfbb07b5fd03d0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.SizeT.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5ab76dee75c723f8e3bfbb07b5fd03d0 @x0 @x1))))
    :qid haseqTm_refine_5ab76dee75c723f8e3bfbb07b5fd03d0))
  :named haseqTm_refine_5ab76dee75c723f8e3bfbb07b5fd03d0))

; x: t -> y: t -> Pure t
(declare-fun Tm_arrow_e823be9ee47e56b68d8593cabec3caad () Term)
; kinding_Tm_arrow_e823be9ee47e56b68d8593cabec3caad
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_e823be9ee47e56b68d8593cabec3caad (Tm_type U_zero))
  :named kinding_Tm_arrow_e823be9ee47e56b68d8593cabec3caad))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_e823be9ee47e56b68d8593cabec3caad)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_e823be9ee47e56b68d8593cabec3caad))
    :qid Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_e823be9ee47e56b68d8593cabec3caad))
  :named Pulse.Lib.BoundedIntegers_pre_typing_Tm_arrow_e823be9ee47e56b68d8593cabec3caad))
; interpretation_Tm_arrow_e823be9ee47e56b68d8593cabec3caad
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_e823be9ee47e56b68d8593cabec3caad)
     (and
      ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=Pulse.Lib.BoundedIntegers.fst(36,44-36,52); use=Prims.fst(422,7-422,10)
          (not (= (FStar.SizeT.v @x2) (BoxInt 0)))
          ;; def=Pulse.Lib.BoundedIntegers.fst(232,21-232,27); use=Prims.fst(422,7-422,10)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
              (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
             (Prims.op_Division (FStar.SizeT.v @x1) (FStar.SizeT.v @x2)))
            (BoxInt 0)))
          ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Prims.fst(422,7-422,10)
          (Valid
           ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Prims.fst(422,7-422,10)
           (FStar.SizeT.fits (Prims.op_Division (FStar.SizeT.v @x1) (FStar.SizeT.v @x2))))
          (HasType @x1 (FStar.SizeT.t Dummy_value))
          (HasType @x2 (FStar.SizeT.t Dummy_value)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_5ab76dee75c723f8e3bfbb07b5fd03d0 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e823be9ee47e56b68d8593cabec3caad.1))
      (IsTotFun @x0)
      ;; def=FStar.SizeT.fsti(28,10-28,11); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (FStar.SizeT.t Dummy_value)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e823be9ee47e56b68d8593cabec3caad.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_e823be9ee47e56b68d8593cabec3caad))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e823be9ee47e56b68d8593cabec3caad))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_arrow_e823be9ee47e56b68d8593cabec3caad))

(declare-fun Tm_abs_a2a448825b0cf15b68bc1778d0732045 () Term)
; tot_fun_Tm_abs_a2a448825b0cf15b68bc1778d0732045
;;; Fact-ids: 
(assert
 (! (and
   (IsTotFun Tm_abs_a2a448825b0cf15b68bc1778d0732045)
   ;; def=Pulse.Lib.BoundedIntegers.fst(242,37-242,46); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_a2a448825b0cf15b68bc1778d0732045 @x0))
     :pattern ((ApplyTT Tm_abs_a2a448825b0cf15b68bc1778d0732045 @x0))
     :qid tot_fun_Tm_abs_a2a448825b0cf15b68bc1778d0732045)))
  :named tot_fun_Tm_abs_a2a448825b0cf15b68bc1778d0732045))
; interpretation_Tm_abs_a2a448825b0cf15b68bc1778d0732045
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(242,37-242,46); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_a2a448825b0cf15b68bc1778d0732045 @x0) @x1)
     (FStar.SizeT.div @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_a2a448825b0cf15b68bc1778d0732045 @x0) @x1))
    :qid interpretation_Tm_abs_a2a448825b0cf15b68bc1778d0732045))
  :named interpretation_Tm_abs_a2a448825b0cf15b68bc1778d0732045))
(declare-fun Tm_abs_3729d5ec1db42e214d5915398852302c () Term)
; tot_fun_Tm_abs_3729d5ec1db42e214d5915398852302c
;;; Fact-ids: 
(assert
 (! (and
   (IsTotFun Tm_abs_3729d5ec1db42e214d5915398852302c)
   ;; def=Pulse.Lib.BoundedIntegers.fst(241,37-241,43); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_3729d5ec1db42e214d5915398852302c @x0))
     :pattern ((ApplyTT Tm_abs_3729d5ec1db42e214d5915398852302c @x0))
     :qid tot_fun_Tm_abs_3729d5ec1db42e214d5915398852302c)))
  :named tot_fun_Tm_abs_3729d5ec1db42e214d5915398852302c))
; interpretation_Tm_abs_3729d5ec1db42e214d5915398852302c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(241,37-241,43); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_3729d5ec1db42e214d5915398852302c @x0) @x1)
     (FStar.SizeT.rem @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_3729d5ec1db42e214d5915398852302c @x0) @x1))
    :qid interpretation_Tm_abs_3729d5ec1db42e214d5915398852302c))
  :named interpretation_Tm_abs_3729d5ec1db42e214d5915398852302c))


(declare-fun Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16 () Term)
; typing_Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16 Tm_arrow_970fb1ec688ca4c284ee8ac6ccdc6d45)
  :named typing_Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16))
; interpretation_Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(240,38-240,45); use=Pulse.Lib.BoundedIntegers.fst(240,38-240,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16 @x0) @x1)
     (FStar.SizeT.gte @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16 @x0) @x1))
    :qid interpretation_Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16))
  :named interpretation_Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16))


(declare-fun Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4 () Term)
; typing_Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4 Tm_arrow_4fb87aa2b11f10fff6bf118c542d6d95)
  :named typing_Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4))
; interpretation_Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(239,37-239,43); use=Pulse.Lib.BoundedIntegers.fst(239,37-239,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4 @x0) @x1)
     (FStar.SizeT.gt @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4 @x0) @x1))
    :qid interpretation_Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4))
  :named interpretation_Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4))


(declare-fun Tm_abs_78a60ebce236d2dda5a04300895055f9 () Term)
; typing_Tm_abs_78a60ebce236d2dda5a04300895055f9
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_78a60ebce236d2dda5a04300895055f9 Tm_arrow_8afa17d239047ff9e126b23943854cd0)
  :named typing_Tm_abs_78a60ebce236d2dda5a04300895055f9))
; interpretation_Tm_abs_78a60ebce236d2dda5a04300895055f9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(238,38-238,45); use=Pulse.Lib.BoundedIntegers.fst(238,38-238,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_78a60ebce236d2dda5a04300895055f9 @x0) @x1)
     (FStar.SizeT.lte @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_78a60ebce236d2dda5a04300895055f9 @x0) @x1))
    :qid interpretation_Tm_abs_78a60ebce236d2dda5a04300895055f9))
  :named interpretation_Tm_abs_78a60ebce236d2dda5a04300895055f9))


(declare-fun Tm_abs_24a873797f26156ae9d97fe9aa2a95c1 () Term)
; typing_Tm_abs_24a873797f26156ae9d97fe9aa2a95c1
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_24a873797f26156ae9d97fe9aa2a95c1 Tm_arrow_3ba06e4c12d431bb8decb21d117369bf)
  :named typing_Tm_abs_24a873797f26156ae9d97fe9aa2a95c1))
; interpretation_Tm_abs_24a873797f26156ae9d97fe9aa2a95c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(237,37-237,43); use=Pulse.Lib.BoundedIntegers.fst(237,37-237,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_24a873797f26156ae9d97fe9aa2a95c1 @x0) @x1)
     (FStar.SizeT.lt @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_24a873797f26156ae9d97fe9aa2a95c1 @x0) @x1))
    :qid interpretation_Tm_abs_24a873797f26156ae9d97fe9aa2a95c1))
  :named interpretation_Tm_abs_24a873797f26156ae9d97fe9aa2a95c1))
(declare-fun Tm_abs_d00c31d72cfac94717a36fe076862bc3 () Term)
; tot_fun_Tm_abs_d00c31d72cfac94717a36fe076862bc3
;;; Fact-ids: 
(assert
 (! (and
   (IsTotFun Tm_abs_d00c31d72cfac94717a36fe076862bc3)
   ;; def=Pulse.Lib.BoundedIntegers.fst(236,24-236,43); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_d00c31d72cfac94717a36fe076862bc3 @x0))
     :pattern ((ApplyTT Tm_abs_d00c31d72cfac94717a36fe076862bc3 @x0))
     :qid tot_fun_Tm_abs_d00c31d72cfac94717a36fe076862bc3)))
  :named tot_fun_Tm_abs_d00c31d72cfac94717a36fe076862bc3))
; interpretation_Tm_abs_d00c31d72cfac94717a36fe076862bc3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(236,24-236,43); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_d00c31d72cfac94717a36fe076862bc3 @x0) @x1)
     (FStar.SizeT.sub @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_d00c31d72cfac94717a36fe076862bc3 @x0) @x1))
    :qid interpretation_Tm_abs_d00c31d72cfac94717a36fe076862bc3))
  :named interpretation_Tm_abs_d00c31d72cfac94717a36fe076862bc3))
(declare-fun Tm_abs_85aff10bd53fe71f32acdc9ed77bb693 () Term)
; tot_fun_Tm_abs_85aff10bd53fe71f32acdc9ed77bb693
;;; Fact-ids: 
(assert
 (! (and
   (IsTotFun Tm_abs_85aff10bd53fe71f32acdc9ed77bb693)
   ;; def=Pulse.Lib.BoundedIntegers.fst(235,24-235,43); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_85aff10bd53fe71f32acdc9ed77bb693 @x0))
     :pattern ((ApplyTT Tm_abs_85aff10bd53fe71f32acdc9ed77bb693 @x0))
     :qid tot_fun_Tm_abs_85aff10bd53fe71f32acdc9ed77bb693)))
  :named tot_fun_Tm_abs_85aff10bd53fe71f32acdc9ed77bb693))
; interpretation_Tm_abs_85aff10bd53fe71f32acdc9ed77bb693
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(235,24-235,43); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_85aff10bd53fe71f32acdc9ed77bb693 @x0) @x1)
     (FStar.SizeT.add @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_85aff10bd53fe71f32acdc9ed77bb693 @x0) @x1))
    :qid interpretation_Tm_abs_85aff10bd53fe71f32acdc9ed77bb693))
  :named interpretation_Tm_abs_85aff10bd53fe71f32acdc9ed77bb693))







(declare-fun Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d () Term)
; typing_Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67)
  :named typing_Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d))
; interpretation_Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(234,18-234,41); use=Pulse.Lib.BoundedIntegers.fst(234,18-234,41)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d @x0) (FStar.SizeT.uint_to_t @x0))
    :pattern ((ApplyTT Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d @x0))
    :qid interpretation_Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d))
  :named interpretation_Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d))
; Encoding query formula : (forall (x: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0 /\ FStar.SizeT.fits x)).
;     (* - Could not prove post-condition *) FStar.SizeT.fits x) /\
; (forall (any_result:
;     (_: Pulse.Lib.BoundedIntegers.fits_t (fun x -> x >= 0 /\ FStar.SizeT.fits x)
;         -> Prims.GTot FStar.SizeT.t)).
;     (fun x -> FStar.SizeT.uint_to_t x) == any_result ==>
;     (forall (x: FStar.SizeT.t) (y: FStar.SizeT.t).
;         (* - Could not prove post-condition *)
;         forall (p: Prims.pure_post FStar.SizeT.t).
;           FStar.SizeT.v x + FStar.SizeT.v y >= 0 /\
;           FStar.SizeT.fits (FStar.SizeT.v x + FStar.SizeT.v y) /\
;           (forall (pure_result: FStar.SizeT.t).
;               FStar.SizeT.v pure_result == FStar.SizeT.v x + FStar.SizeT.v y ==> p pure_result) ==>
;           FStar.SizeT.fits (FStar.SizeT.v x + FStar.SizeT.v y) /\
;           (forall (pure_result: FStar.SizeT.t).
;               FStar.SizeT.v pure_result == FStar.SizeT.v x + FStar.SizeT.v y ==>
;               pure_result == FStar.SizeT.add x y ==>
;               (forall (return_val: FStar.SizeT.t). return_val == pure_result ==> p return_val))) /\
;     (forall (any_result: (x: FStar.SizeT.t -> y: FStar.SizeT.t -> Prims.Pure FStar.SizeT.t)).
;         (fun x y -> FStar.SizeT.add x y) == any_result ==>
;         (forall (x: FStar.SizeT.t) (y: FStar.SizeT.t).
;             (* - Could not prove post-condition *)
;             forall (p: Prims.pure_post FStar.SizeT.t).
;               FStar.SizeT.v x - FStar.SizeT.v y >= 0 /\
;               FStar.SizeT.fits (FStar.SizeT.v x - FStar.SizeT.v y) /\
;               (forall (pure_result: FStar.SizeT.t).
;                   FStar.SizeT.v pure_result == FStar.SizeT.v x - FStar.SizeT.v y ==> p pure_result) ==>
;               FStar.SizeT.v x >= FStar.SizeT.v y /\
;               (forall (pure_result: FStar.SizeT.t).
;                   FStar.SizeT.v pure_result == FStar.SizeT.v x - FStar.SizeT.v y ==>
;                   pure_result == FStar.SizeT.sub x y ==>
;                   (forall (return_val: FStar.SizeT.t). return_val == pure_result ==> p return_val))) /\
;         (forall (any_result: (x: FStar.SizeT.t -> y: FStar.SizeT.t -> Prims.Pure FStar.SizeT.t)).
;             (fun x y -> FStar.SizeT.sub x y) == any_result ==>
;             (forall (x: FStar.SizeT.t) (y: FStar.SizeT.t).
;                 (* - Could not prove post-condition *)
;                 forall (pure_result: Prims.bool).
;                   pure_result == (FStar.SizeT.v x < FStar.SizeT.v y) ==>
;                   FStar.SizeT.lt x y == pure_result ==>
;                   FStar.SizeT.lt x y = (FStar.SizeT.v x < FStar.SizeT.v y)) /\
;             (forall (any_result:
;                 (x: FStar.SizeT.t -> y: FStar.SizeT.t
;                     -> b: Prims.bool{b = (FStar.SizeT.v x < FStar.SizeT.v y)})).
;                 (fun x y -> FStar.SizeT.lt x y) == any_result ==>
;                 (forall (x: FStar.SizeT.t) (y: FStar.SizeT.t).
;                     (* - Could not prove post-condition *)
;                     forall (pure_result: Prims.bool).
;                       pure_result == (FStar.SizeT.v x <= FStar.SizeT.v y) ==>
;                       FStar.SizeT.lte x y == pure_result ==>
;                       FStar.SizeT.lte x y = (FStar.SizeT.v x <= FStar.SizeT.v y)) /\
;                 (forall (any_result:
;                     (x: FStar.SizeT.t -> y: FStar.SizeT.t
;                         -> b: Prims.bool{b = (FStar.SizeT.v x <= FStar.SizeT.v y)})).
;                     (fun x y -> FStar.SizeT.lte x y) == any_result ==>
;                     (forall (x: FStar.SizeT.t) (y: FStar.SizeT.t).
;                         (* - Could not prove post-condition *)
;                         forall (pure_result: Prims.bool).
;                           pure_result == (FStar.SizeT.v x > FStar.SizeT.v y) ==>
;                           FStar.SizeT.gt x y == pure_result ==>
;                           FStar.SizeT.gt x y = (FStar.SizeT.v x > FStar.SizeT.v y)) /\
;                     (forall (any_result:
;                         (x: FStar.SizeT.t -> y: FStar.SizeT.t
;                             -> b: Prims.bool{b = (FStar.SizeT.v x > FStar.SizeT.v y)})).
;                         (fun x y -> FStar.SizeT.gt x y) == any_result ==>
;                         (forall (x: FStar.SizeT.t) (y: FStar.SizeT.t).
;                             (* - Could not prove post-condition *)
;                             forall (pure_result: Prims.bool).
;                               pure_result == (FStar.SizeT.v x >= FStar.SizeT.v y) ==>
;                               FStar.SizeT.gte x y == pure_result ==>
;                               FStar.SizeT.gte x y = (FStar.SizeT.v x >= FStar.SizeT.v y)) /\
;                         (forall (any_result:
;                             (x: FStar.SizeT.t -> y: FStar.SizeT.t
;                                 -> b: Prims.bool{b = (FStar.SizeT.v x >= FStar.SizeT.v y)})).
;                             (fun x y -> FStar.SizeT.gte x y) == any_result ==>
;                             (forall (x: FStar.SizeT.t) (y: FStar.SizeT.t).
;                                 (* - Could not prove post-condition *)
;                                 forall (p: Prims.pure_post FStar.SizeT.t).
;                                   FStar.SizeT.v y > 0 /\
;                                   (FStar.SizeT.v x % FStar.SizeT.v y >= 0) /\
;                                   FStar.SizeT.fits (FStar.SizeT.v x % FStar.SizeT.v y) /\
;                                   (forall (pure_result: FStar.SizeT.t).
;                                       FStar.SizeT.v pure_result == FStar.SizeT.v x % FStar.SizeT.v y ==>
;                                       p pure_result) ==>
;                                   FStar.SizeT.v y <> 0 /\
;                                   (forall (any_result: FStar.SizeT.t).
;                                       y == any_result ==>
;                                       (forall (pure_result: FStar.SizeT.t).
;                                           FStar.SizeT.mod_spec (FStar.SizeT.v x) (FStar.SizeT.v y) =
;                                           FStar.SizeT.v pure_result ==>
;                                           pure_result == FStar.SizeT.rem x y ==>
;                                           (forall (return_val: FStar.SizeT.t).
;                                               return_val == pure_result ==> p return_val)))) /\
;                             (forall (any_result:
;                                 (x: FStar.SizeT.t -> y: FStar.SizeT.t -> Prims.Pure FStar.SizeT.t)).
;                                 (fun x y -> FStar.SizeT.rem x y) == any_result ==>
;                                 (forall (x: FStar.SizeT.t) (y: FStar.SizeT.t).
;                                     (* - Could not prove post-condition *)
;                                     forall (p: Prims.pure_post FStar.SizeT.t).
;                                       FStar.SizeT.v y <> 0 /\
;                                       (FStar.SizeT.v x / FStar.SizeT.v y >= 0) /\
;                                       FStar.SizeT.fits (FStar.SizeT.v x / FStar.SizeT.v y) /\
;                                       (forall (pure_result: FStar.SizeT.t).
;                                           FStar.SizeT.v pure_result ==
;                                           FStar.SizeT.v x / FStar.SizeT.v y ==>
;                                           p pure_result) ==>
;                                       FStar.SizeT.v y <> 0 /\
;                                       (forall (any_result: FStar.SizeT.t).
;                                           y == any_result ==>
;                                           (forall (pure_result: FStar.SizeT.t).
;                                               FStar.SizeT.v x / FStar.SizeT.v y =
;                                               FStar.SizeT.v pure_result ==>
;                                               pure_result == FStar.SizeT.div x y ==>
;                                               (forall (return_val: FStar.SizeT.t).
;                                                   return_val == pure_result ==> p return_val)))) /\
;                                 (forall (any_result:
;                                     (x: FStar.SizeT.t -> y: FStar.SizeT.t
;                                         -> Prims.Pure FStar.SizeT.t)).
;                                     (fun x y -> FStar.SizeT.div x y) == any_result ==>
;                                     (forall (x: FStar.SizeT.t). {:pattern FStar.SizeT.v x}
;                                         FStar.SizeT.v x >= 0 /\ FStar.SizeT.fits (FStar.SizeT.v x)))
;                             ))))))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bounded_int_size_t’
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
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_c8405049f7f52c2539b40cb8f7e09595))
       ;; def=FStar.SizeT.fsti(39,12-39,20); use=Pulse.Lib.BoundedIntegers.fst(234,30-234,39)
       (or
        label_1
        ;; def=FStar.SizeT.fsti(39,12-39,20); use=Pulse.Lib.BoundedIntegers.fst(234,30-234,39)
        (Valid
         ;; def=FStar.SizeT.fsti(39,12-39,20); use=Pulse.Lib.BoundedIntegers.fst(234,30-234,39)
         (FStar.SizeT.fits @x0))))
      :qid @query))
    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67)
        ;; def=Pulse.Lib.BoundedIntegers.fst(28,4-234,41); use=Pulse.Lib.BoundedIntegers.fst(28,4-234,41)
        (= Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d @x0))
       ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
       (and
        (forall ((@x1 Term) (@x2 Term))
         (! (implies
           (and (HasType @x1 (FStar.SizeT.t Dummy_value)) (HasType @x2 (FStar.SizeT.t Dummy_value)))
           ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 (Prims.pure_post U_zero (FStar.SizeT.t Dummy_value)))
               ;; def=Pulse.Lib.BoundedIntegers.fst(232,21-232,27); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
               (BoxBool_proj_0
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
                   (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                  (Prims.op_Addition (FStar.SizeT.v @x1) (FStar.SizeT.v @x2)))
                 (BoxInt 0)))
               ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
               (Valid
                ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
                (FStar.SizeT.fits (Prims.op_Addition (FStar.SizeT.v @x1) (FStar.SizeT.v @x2))))
               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (or label_2 (HasType @x4 (FStar.SizeT.t Dummy_value)))
                   ;; def=Pulse.Lib.BoundedIntegers.fst(29,80-29,96); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
                   (or
                    label_3
                    ;; def=Pulse.Lib.BoundedIntegers.fst(29,80-29,96); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
                    (=
                     (FStar.SizeT.v @x4)
                     (Prims.op_Addition (FStar.SizeT.v @x1) (FStar.SizeT.v @x2)))))
                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
                   (ApplyTT @x3 @x4)))
                 :pattern
                  (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
                   (Valid
                    ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
                    (ApplyTT @x3 @x4)))
                 :qid @query.4)))
              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
              (and
               ;; def=FStar.SizeT.fsti(116,12-116,30); use=Pulse.Lib.BoundedIntegers.fst(235,36-235,39)
               (or
                label_4
                ;; def=FStar.SizeT.fsti(116,12-116,30); use=Pulse.Lib.BoundedIntegers.fst(235,36-235,39)
                (Valid
                 ;; def=FStar.SizeT.fsti(116,12-116,30); use=Pulse.Lib.BoundedIntegers.fst(235,36-235,39)
                 (FStar.SizeT.fits (Prims.op_Addition (FStar.SizeT.v @x1) (FStar.SizeT.v @x2)))))
               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 (FStar.SizeT.t Dummy_value))
                   ;; def=FStar.SizeT.fsti(117,21-117,37); use=Pulse.Lib.BoundedIntegers.fst(235,36-235,39)
                   (=
                    (FStar.SizeT.v @x4)
                    (Prims.op_Addition (FStar.SizeT.v @x1) (FStar.SizeT.v @x2)))
                   ;; def=Pulse.Lib.BoundedIntegers.fst(235,24-235,43); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
                   (= @x4 (FStar.SizeT.add @x1 @x2)))
                  ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 (FStar.SizeT.t Dummy_value))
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
            (HasType @x1 Tm_arrow_faa25a210f857a4b94ead66abcf62a08)
            ;; def=Pulse.Lib.BoundedIntegers.fst(29,6-235,43); use=Pulse.Lib.BoundedIntegers.fst(29,6-235,43)
            (= Tm_abs_85aff10bd53fe71f32acdc9ed77bb693 @x1))
           ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
           (and
            (forall ((@x2 Term) (@x3 Term))
             (! (implies
               (and
                (HasType @x2 (FStar.SizeT.t Dummy_value))
                (HasType @x3 (FStar.SizeT.t Dummy_value)))
               ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 (Prims.pure_post U_zero (FStar.SizeT.t Dummy_value)))
                   ;; def=Pulse.Lib.BoundedIntegers.fst(232,21-232,27); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
                   (BoxBool_proj_0
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
                       (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                      (Prims.op_Subtraction (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)))
                     (BoxInt 0)))
                   ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
                   (Valid
                    ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
                    (FStar.SizeT.fits (Prims.op_Subtraction (FStar.SizeT.v @x2) (FStar.SizeT.v @x3))))
                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (or label_5 (HasType @x5 (FStar.SizeT.t Dummy_value)))
                       ;; def=Pulse.Lib.BoundedIntegers.fst(30,80-30,96); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
                       (or
                        label_6
                        ;; def=Pulse.Lib.BoundedIntegers.fst(30,80-30,96); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
                        (=
                         (FStar.SizeT.v @x5)
                         (Prims.op_Subtraction (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)))))
                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
                       (ApplyTT @x4 @x5)))
                     :pattern
                      (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
                        (ApplyTT @x4 @x5)))
                     :qid @query.10)))
                  ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
                  (and
                   ;; def=FStar.SizeT.fsti(120,12-120,24); use=Pulse.Lib.BoundedIntegers.fst(236,36-236,39)
                   (or
                    label_7
                    ;; def=FStar.SizeT.fsti(120,12-120,24); use=Pulse.Lib.BoundedIntegers.fst(236,36-236,39)
                    (>= (BoxInt_proj_0 (FStar.SizeT.v @x2)) (BoxInt_proj_0 (FStar.SizeT.v @x3))))
                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 (FStar.SizeT.t Dummy_value))
                       ;; def=FStar.SizeT.fsti(121,21-121,37); use=Pulse.Lib.BoundedIntegers.fst(236,36-236,39)
                       (=
                        (FStar.SizeT.v @x5)
                        (Prims.op_Subtraction (FStar.SizeT.v @x2) (FStar.SizeT.v @x3)))
                       ;; def=Pulse.Lib.BoundedIntegers.fst(236,24-236,43); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
                       (= @x5 (FStar.SizeT.sub @x2 @x3)))
                      ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                      (forall ((@x6 Term))
                       (! (implies
                         (and
                          (HasType @x6 (FStar.SizeT.t Dummy_value))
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
                (HasType @x2 Tm_arrow_1503685132e085e8f33d30b7e35c254c)
                ;; def=Pulse.Lib.BoundedIntegers.fst(30,6-236,43); use=Pulse.Lib.BoundedIntegers.fst(30,6-236,43)
                (= Tm_abs_d00c31d72cfac94717a36fe076862bc3 @x2))
               ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
               (and
                (forall ((@x3 Term) (@x4 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.SizeT.t Dummy_value))
                    (HasType @x4 (FStar.SizeT.t Dummy_value)))
                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(237,39-237,41)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Prims.bool)
                       ;; def=FStar.SizeT.fsti(169,21-169,37); use=Pulse.Lib.BoundedIntegers.fst(237,39-237,41)
                       (= @x5 (Prims.op_LessThan (FStar.SizeT.v @x3) (FStar.SizeT.v @x4)))
                       ;; def=Pulse.Lib.BoundedIntegers.fst(31,27-237,43); use=Pulse.Lib.BoundedIntegers.fst(237,37-237,43)
                       (= (FStar.SizeT.lt @x3 @x4) @x5))
                      ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Pulse.Lib.BoundedIntegers.fst(237,37-237,43)
                      (or
                       label_8
                       ;; def=Pulse.Lib.BoundedIntegers.fst(31,36-31,51); use=Pulse.Lib.BoundedIntegers.fst(237,37-237,43)
                       (=
                        (FStar.SizeT.lt @x3 @x4)
                        (Prims.op_LessThan (FStar.SizeT.v @x3) (FStar.SizeT.v @x4)))))
                     :qid @query.15)))
                  :qid @query.14))
                ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 Tm_arrow_3ba06e4c12d431bb8decb21d117369bf)
                    ;; def=Pulse.Lib.BoundedIntegers.fst(31,6-237,43); use=Pulse.Lib.BoundedIntegers.fst(31,6-237,43)
                    (= Tm_abs_24a873797f26156ae9d97fe9aa2a95c1 @x3))
                   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                   (and
                    (forall ((@x4 Term) (@x5 Term))
                     (! (implies
                       (and
                        (HasType @x4 (FStar.SizeT.t Dummy_value))
                        (HasType @x5 (FStar.SizeT.t Dummy_value)))
                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(238,40-238,43)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 Prims.bool)
                           ;; def=FStar.SizeT.fsti(174,21-174,38); use=Pulse.Lib.BoundedIntegers.fst(238,40-238,43)
                           (= @x6 (Prims.op_LessThanOrEqual (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))
                           ;; def=Pulse.Lib.BoundedIntegers.fst(32,28-238,45); use=Pulse.Lib.BoundedIntegers.fst(238,38-238,45)
                           (= (FStar.SizeT.lte @x4 @x5) @x6))
                          ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Pulse.Lib.BoundedIntegers.fst(238,38-238,45)
                          (or
                           label_9
                           ;; def=Pulse.Lib.BoundedIntegers.fst(32,37-32,53); use=Pulse.Lib.BoundedIntegers.fst(238,38-238,45)
                           (=
                            (FStar.SizeT.lte @x4 @x5)
                            (Prims.op_LessThanOrEqual (FStar.SizeT.v @x4) (FStar.SizeT.v @x5)))))
                         :qid @query.18)))
                      :qid @query.17))
                    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 Tm_arrow_8afa17d239047ff9e126b23943854cd0)
                        ;; def=Pulse.Lib.BoundedIntegers.fst(32,6-238,45); use=Pulse.Lib.BoundedIntegers.fst(32,6-238,45)
                        (= Tm_abs_78a60ebce236d2dda5a04300895055f9 @x4))
                       ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                       (and
                        (forall ((@x5 Term) (@x6 Term))
                         (! (implies
                           (and
                            (HasType @x5 (FStar.SizeT.t Dummy_value))
                            (HasType @x6 (FStar.SizeT.t Dummy_value)))
                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(239,40-239,41)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType @x7 Prims.bool)
                               ;; def=FStar.SizeT.fsti(159,21-159,37); use=Pulse.Lib.BoundedIntegers.fst(239,40-239,41)
                               (= @x7 (Prims.op_GreaterThan (FStar.SizeT.v @x5) (FStar.SizeT.v @x6)))
                               ;; def=Pulse.Lib.BoundedIntegers.fst(33,27-239,43); use=Pulse.Lib.BoundedIntegers.fst(239,37-239,43)
                               (= (FStar.SizeT.gt @x5 @x6) @x7))
                              ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Pulse.Lib.BoundedIntegers.fst(239,37-239,43)
                              (or
                               label_10
                               ;; def=Pulse.Lib.BoundedIntegers.fst(33,36-33,51); use=Pulse.Lib.BoundedIntegers.fst(239,37-239,43)
                               (=
                                (FStar.SizeT.gt @x5 @x6)
                                (Prims.op_GreaterThan (FStar.SizeT.v @x5) (FStar.SizeT.v @x6)))))
                             :qid @query.21)))
                          :qid @query.20))
                        ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 Tm_arrow_4fb87aa2b11f10fff6bf118c542d6d95)
                            ;; def=Pulse.Lib.BoundedIntegers.fst(33,7-239,43); use=Pulse.Lib.BoundedIntegers.fst(33,7-239,43)
                            (= Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4 @x5))
                           ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                           (and
                            (forall ((@x6 Term) (@x7 Term))
                             (! (implies
                               (and
                                (HasType @x6 (FStar.SizeT.t Dummy_value))
                                (HasType @x7 (FStar.SizeT.t Dummy_value)))
                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(240,41-240,43)
                               (forall ((@x8 Term))
                                (! (implies
                                  (and
                                   (HasType @x8 Prims.bool)
                                   ;; def=FStar.SizeT.fsti(164,21-164,38); use=Pulse.Lib.BoundedIntegers.fst(240,41-240,43)
                                   (=
                                    @x8
                                    (Prims.op_GreaterThanOrEqual
                                     (FStar.SizeT.v @x6)
                                     (FStar.SizeT.v @x7)))
                                   ;; def=Pulse.Lib.BoundedIntegers.fst(34,28-240,45); use=Pulse.Lib.BoundedIntegers.fst(240,38-240,45)
                                   (= (FStar.SizeT.gte @x6 @x7) @x8))
                                  ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Pulse.Lib.BoundedIntegers.fst(240,38-240,45)
                                  (or
                                   label_11
                                   ;; def=Pulse.Lib.BoundedIntegers.fst(34,37-34,53); use=Pulse.Lib.BoundedIntegers.fst(240,38-240,45)
                                   (=
                                    (FStar.SizeT.gte @x6 @x7)
                                    (Prims.op_GreaterThanOrEqual
                                     (FStar.SizeT.v @x6)
                                     (FStar.SizeT.v @x7)))))
                                 :qid @query.24)))
                              :qid @query.23))
                            ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                            (forall ((@x6 Term))
                             (! (implies
                               (and
                                (HasType @x6 Tm_arrow_970fb1ec688ca4c284ee8ac6ccdc6d45)
                                ;; def=Pulse.Lib.BoundedIntegers.fst(34,7-240,45); use=Pulse.Lib.BoundedIntegers.fst(34,7-240,45)
                                (= Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16 @x6))
                               ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                               (and
                                (forall ((@x7 Term) (@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType @x7 (FStar.SizeT.t Dummy_value))
                                    (HasType @x8 (FStar.SizeT.t Dummy_value)))
                                   ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                                   (forall ((@x9 Term))
                                    (! (implies
                                      (and
                                       (HasType
                                        @x9
                                        (Prims.pure_post U_zero (FStar.SizeT.t Dummy_value)))
                                       ;; def=Pulse.Lib.BoundedIntegers.fst(35,44-35,74); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
                                       (>
                                        (BoxInt_proj_0 (FStar.SizeT.v @x8))
                                        (BoxInt_proj_0 (BoxInt 0)))
                                       ;; def=Pulse.Lib.BoundedIntegers.fst(232,21-232,27); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
                                       (BoxBool_proj_0
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok
                                            Prims.int)
                                           (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
                                          (Prims.op_Modulus (FStar.SizeT.v @x7) (FStar.SizeT.v @x8)))
                                         (BoxInt 0)))
                                       ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
                                       (Valid
                                        ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
                                        (FStar.SizeT.fits
                                         (Prims.op_Modulus (FStar.SizeT.v @x7) (FStar.SizeT.v @x8))))
                                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (or label_12 (HasType @x10 (FStar.SizeT.t Dummy_value)))
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(35,114-35,130); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
                                           (or
                                            label_13
                                            ;; def=Pulse.Lib.BoundedIntegers.fst(35,114-35,130); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
                                            (=
                                             (FStar.SizeT.v @x10)
                                             (Prims.op_Modulus
                                              (FStar.SizeT.v @x7)
                                              (FStar.SizeT.v @x8)))))
                                          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
                                          (Valid
                                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
                                           (ApplyTT @x9 @x10)))
                                         :pattern
                                          (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
                                           (Valid
                                            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
                                            (ApplyTT @x9 @x10)))
                                         :qid @query.28)))
                                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
                                      (and
                                       ;; def=FStar.SizeT.fsti(142,19-142,27); use=Pulse.Lib.BoundedIntegers.fst(241,42-241,43)
                                       (or
                                        label_14
                                        ;; def=FStar.SizeT.fsti(142,19-142,27); use=Pulse.Lib.BoundedIntegers.fst(241,42-241,43)
                                        (not (= (FStar.SizeT.v @x8) (BoxInt 0))))
                                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (HasType @x10 (FStar.SizeT.t Dummy_value))
                                           ;; def=FStar.SizeT.fsti(142,15-142,16); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
                                           (= @x8 @x10))
                                          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(241,39-241,41)
                                          (forall ((@x11 Term))
                                           (! (implies
                                             (and
                                              (HasType @x11 (FStar.SizeT.t Dummy_value))
                                              ;; def=FStar.SizeT.fsti(144,21-144,47); use=Pulse.Lib.BoundedIntegers.fst(241,39-241,41)
                                              (=
                                               (FStar.SizeT.mod_spec
                                                (FStar.SizeT.v @x7)
                                                (FStar.SizeT.v @x8))
                                               (FStar.SizeT.v @x11))
                                              ;; def=Pulse.Lib.BoundedIntegers.fst(241,37-241,43); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
                                              (= @x11 (FStar.SizeT.rem @x7 @x8)))
                                             ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                             (forall ((@x12 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x12 (FStar.SizeT.t Dummy_value))
                                                 ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                                 (= @x12 @x11))
                                                ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                (Valid
                                                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                 (ApplyTT @x9 @x12)))
                                               :qid @query.31)))
                                            :qid @query.30)))
                                         :qid @query.29))))
                                     :qid @query.27)))
                                  :qid @query.26))
                                ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                (forall ((@x7 Term))
                                 (! (implies
                                   (and
                                    (HasType @x7 Tm_arrow_8f3cf1e0e258ad0d3142fce18e161007)
                                    ;; def=Pulse.Lib.BoundedIntegers.fst(35,6-241,43); use=Pulse.Lib.BoundedIntegers.fst(35,6-241,43)
                                    (= Tm_abs_3729d5ec1db42e214d5915398852302c @x7))
                                   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                                   (and
                                    (forall ((@x8 Term) (@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType @x8 (FStar.SizeT.t Dummy_value))
                                        (HasType @x9 (FStar.SizeT.t Dummy_value)))
                                       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x10
                                            (Prims.pure_post U_zero (FStar.SizeT.t Dummy_value)))
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(36,44-36,52); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
                                           (not (= (FStar.SizeT.v @x9) (BoxInt 0)))
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(232,21-232,27); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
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
                                               (FStar.SizeT.v @x8)
                                               (FStar.SizeT.v @x9)))
                                             (BoxInt 0)))
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
                                           (Valid
                                            ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
                                            (FStar.SizeT.fits
                                             (Prims.op_Division
                                              (FStar.SizeT.v @x8)
                                              (FStar.SizeT.v @x9))))
                                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
                                           (forall ((@x11 Term))
                                            (! (implies
                                              (and
                                               (or
                                                label_15
                                                (HasType @x11 (FStar.SizeT.t Dummy_value)))
                                               ;; def=Pulse.Lib.BoundedIntegers.fst(36,92-36,108); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
                                               (or
                                                label_16
                                                ;; def=Pulse.Lib.BoundedIntegers.fst(36,92-36,108); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
                                                (=
                                                 (FStar.SizeT.v @x11)
                                                 (Prims.op_Division
                                                  (FStar.SizeT.v @x8)
                                                  (FStar.SizeT.v @x9)))))
                                              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
                                              (Valid
                                               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
                                               (ApplyTT @x10 @x11)))
                                             :pattern
                                              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
                                               (Valid
                                                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
                                                (ApplyTT @x10 @x11)))
                                             :qid @query.35)))
                                          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
                                          (and
                                           ;; def=FStar.SizeT.fsti(128,19-128,27); use=Pulse.Lib.BoundedIntegers.fst(242,45-242,46)
                                           (or
                                            label_17
                                            ;; def=FStar.SizeT.fsti(128,19-128,27); use=Pulse.Lib.BoundedIntegers.fst(242,45-242,46)
                                            (not (= (FStar.SizeT.v @x9) (BoxInt 0))))
                                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
                                           (forall ((@x11 Term))
                                            (! (implies
                                              (and
                                               (HasType @x11 (FStar.SizeT.t Dummy_value))
                                               ;; def=FStar.SizeT.fsti(128,15-128,16); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
                                               (= @x9 @x11))
                                              ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.BoundedIntegers.fst(242,40-242,43)
                                              (forall ((@x12 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x12 (FStar.SizeT.t Dummy_value))
                                                  ;; def=FStar.SizeT.fsti(130,21-130,36); use=Pulse.Lib.BoundedIntegers.fst(242,40-242,43)
                                                  (=
                                                   (Prims.op_Division
                                                    (FStar.SizeT.v @x8)
                                                    (FStar.SizeT.v @x9))
                                                   (FStar.SizeT.v @x12))
                                                  ;; def=Pulse.Lib.BoundedIntegers.fst(242,37-242,46); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
                                                  (= @x12 (FStar.SizeT.div @x8 @x9)))
                                                 ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                                 (forall ((@x13 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x13 (FStar.SizeT.t Dummy_value))
                                                     ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                                     (= @x13 @x12))
                                                    ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                    (Valid
                                                     ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                     (ApplyTT @x10 @x13)))
                                                   :qid @query.38)))
                                                :qid @query.37)))
                                             :qid @query.36))))
                                         :qid @query.34)))
                                      :qid @query.33))
                                    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                    (forall ((@x8 Term))
                                     (! (implies
                                       (and
                                        (HasType @x8 Tm_arrow_e823be9ee47e56b68d8593cabec3caad)
                                        ;; def=Pulse.Lib.BoundedIntegers.fst(36,6-242,46); use=Pulse.Lib.BoundedIntegers.fst(36,6-242,46)
                                        (= Tm_abs_a2a448825b0cf15b68bc1778d0732045 @x8))
                                       ;; def=Pulse.Lib.BoundedIntegers.fst(38,23-40,5); use=Pulse.Lib.BoundedIntegers.fst(243,17-243,19)
                                       (forall ((@x9 Term))
                                        (! (implies
                                          (HasType @x9 (FStar.SizeT.t Dummy_value))
                                          ;; def=Pulse.Lib.BoundedIntegers.fst(232,21-232,49); use=Pulse.Lib.BoundedIntegers.fst(243,17-243,19)
                                          (and
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(232,21-232,27); use=Pulse.Lib.BoundedIntegers.fst(243,17-243,19)
                                           (or
                                            label_18
                                            ;; def=Pulse.Lib.BoundedIntegers.fst(232,21-232,27); use=Pulse.Lib.BoundedIntegers.fst(243,17-243,19)
                                            (BoxBool_proj_0
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok
                                                 Prims.int)
                                                (Pulse.Lib.BoundedIntegers.bounded_int_int
                                                 Dummy_value))
                                               (FStar.SizeT.v @x9))
                                              (BoxInt 0))))
                                           ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Pulse.Lib.BoundedIntegers.fst(243,17-243,19)
                                           (or
                                            label_19
                                            ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Pulse.Lib.BoundedIntegers.fst(243,17-243,19)
                                            (Valid
                                             ;; def=Pulse.Lib.BoundedIntegers.fst(232,31-232,49); use=Pulse.Lib.BoundedIntegers.fst(243,17-243,19)
                                             (FStar.SizeT.fits (FStar.SizeT.v @x9))))))
                                         :pattern ((FStar.SizeT.v @x9))
                                         :qid @query.40)))
                                      :qid @query.39))))
                                  :qid @query.32))))
                              :qid @query.25))))
                          :qid @query.22))))
                      :qid @query.19))))
                  :qid @query.16))))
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

; QUERY ID: (Pulse.Lib.BoundedIntegers.bounded_int_size_t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits (Term Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok () Term)
(declare-fun Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals (Term Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.bounded_int_size_t (Dummy_sort) Term)
(declare-fun Pulse.Lib.BoundedIntegers.fits (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.fits@tok () Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Less_Equals (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Less_Equals@tok () Term)
(declare-fun Pulse.Lib.BoundedIntegers.v (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.v@tok () Term)
(declare-fun Tm_abs_24a873797f26156ae9d97fe9aa2a95c1 () Term)
(declare-fun Tm_abs_3729d5ec1db42e214d5915398852302c () Term)
(declare-fun Tm_abs_5daa361d85b984667fcfe2934a74c971 (Term) Term)
(declare-fun Tm_abs_63fb2cefe8a09ad45caa8eb2d2cf7613 () Term)
(declare-fun Tm_abs_78a60ebce236d2dda5a04300895055f9 () Term)
(declare-fun Tm_abs_85aff10bd53fe71f32acdc9ed77bb693 () Term)
(declare-fun Tm_abs_8c23190ba9f2e322babc848d32f6266a (Term) Term)
(declare-fun Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d () Term)
(declare-fun Tm_abs_a2a448825b0cf15b68bc1778d0732045 () Term)
(declare-fun Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4 () Term)
(declare-fun Tm_abs_c8405049f7f52c2539b40cb8f7e09595 () Term)
(declare-fun Tm_abs_c84976b002170d25830a69b1d97ef42f (Term) Term)
(declare-fun Tm_abs_d00c31d72cfac94717a36fe076862bc3 () Term)
(declare-fun Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16 () Term)
; projectee: bounded_int t -> _: int -> prop
(declare-fun Tm_arrow_13d5227236c978c32b10db3c97e976eb () Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> b: bool{b = (projectee.v x <= projectee.v y)}
(declare-fun Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb (Term) Term)
; x: t -> y: t -> b: bool{b = (projectee.v x <= projectee.v y)}
(declare-fun Tm_arrow_421ed44d5cef1378ccfe6887cb389f0d (Term Term) Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> b: bool{b = (projectee.v x <= projectee.v y)}
(declare-fun Tm_arrow_4cc22664b24a0bdea04f18df60ce348c () Term)
; {| projectee: bounded_int t |} -> _: int -> prop
(declare-fun Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d (Term) Term)
; y: t -> b: bool{b = (projectee.v x <= projectee.v y)}
(declare-fun Tm_arrow_900bb2b062a91e576fa30134a2272842 (Term Term Term) Term)
; {| projectee: bounded_int t |} -> _: int -> prop
(declare-fun Tm_arrow_bbc4b32bb5c411897890944c4decf274 () Term)
; {| projectee: bounded_int t |} -> _: t -> Prims.GTot int
(declare-fun Tm_arrow_da6e98a846ee606cb40a989a6e52c23d () Term)
; x: t -> y: t -> b: bool{b = (projectee.v x <= projectee.v y)}
(declare-fun Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982 (Term Term) Term)
; {| projectee: bounded_int t |} -> _: t -> Prims.GTot int
(declare-fun Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75 (Term) Term)
; x: fits_t (fun x -> x >= 0 /\ fits x) -> Prims.GTot t
(declare-fun Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67 () Term)
; x: t -> Prims.GTot int
(declare-fun Tm_ghost_arrow_937ffeb4bbc584dd860302869349ffa1 () Term)
(declare-fun Tm_refine_b307cb6c61c347a04b3f6a6705bcf010 (Term Term Term Term) Term)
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
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_unsigned; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_unsigned; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.v@tok))
  :named @kick_partial_app_b36df96a395fcaf6a3b940703fdc8c64))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_unsigned; Namespace Pulse.Lib.BoundedIntegers; Name Pulse.Lib.BoundedIntegers.Mkbounded_unsigned; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.op_Less_Equals@tok))
  :named @kick_partial_app_ece060e1c458b5017dc7976f616a1676))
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
; interpretation_Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Pulse.Lib.BoundedIntegers.fst(232,4-243,20)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67)
     ;; def=Pulse.Lib.BoundedIntegers.fst(28,8-28,19); use=Pulse.Lib.BoundedIntegers.fst(232,4-243,20)
     (forall ((@x1 Term))
      (! (implies
        (HasType @x1 (Pulse.Lib.BoundedIntegers.fits_t Tm_abs_c8405049f7f52c2539b40cb8f7e09595))
        (HasType (ApplyTT @x0 @x1) (FStar.SizeT.t Dummy_value)))
       :pattern ((ApplyTT @x0 @x1))
       :qid
        Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67.1)))
    :pattern ((HasTypeZ @x0 Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67))
; interpretation_Tm_ghost_arrow_937ffeb4bbc584dd860302869349ffa1
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=FStar.SizeT.fsti(28,10-28,11); use=Pulse.Lib.BoundedIntegers.fst(232,4-243,20)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_ghost_arrow_937ffeb4bbc584dd860302869349ffa1)
     ;; def=FStar.SizeT.fsti(28,10-28,11); use=Pulse.Lib.BoundedIntegers.fst(232,4-243,20)
     (forall ((@x1 Term))
      (! (implies (HasType @x1 (FStar.SizeT.t Dummy_value)) (HasType (ApplyTT @x0 @x1) Prims.int))
       :pattern ((ApplyTT @x0 @x1))
       :qid
        Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_937ffeb4bbc584dd860302869349ffa1.1)))
    :pattern ((HasTypeZ @x0 Tm_ghost_arrow_937ffeb4bbc584dd860302869349ffa1))
    :qid Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_937ffeb4bbc584dd860302869349ffa1))
  :named Pulse.Lib.BoundedIntegers_interpretation_Tm_ghost_arrow_937ffeb4bbc584dd860302869349ffa1))
; Equation for Pulse.Lib.BoundedIntegers.bounded_int_size_t
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(231,9-231,27); use=Pulse.Lib.BoundedIntegers.fst(231,9-231,27)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.BoundedIntegers.fst(231,9-231,27); use=Pulse.Lib.BoundedIntegers.fst(231,9-231,27)
     (Pulse.Lib.BoundedIntegers.bounded_int_size_t @u0)
     (Pulse.Lib.BoundedIntegers.Mkbounded_int
      (FStar.SizeT.t Dummy_value)
      Tm_abs_c8405049f7f52c2539b40cb8f7e09595
      Tm_abs_63fb2cefe8a09ad45caa8eb2d2cf7613
      Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d
      Tm_abs_85aff10bd53fe71f32acdc9ed77bb693
      Tm_abs_d00c31d72cfac94717a36fe076862bc3
      Tm_abs_24a873797f26156ae9d97fe9aa2a95c1
      Tm_abs_78a60ebce236d2dda5a04300895055f9
      Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4
      Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16
      Tm_abs_3729d5ec1db42e214d5915398852302c
      Tm_abs_a2a448825b0cf15b68bc1778d0732045
      Tm_unit))
    :pattern
     (;; def=Pulse.Lib.BoundedIntegers.fst(231,9-231,27); use=Pulse.Lib.BoundedIntegers.fst(231,9-231,27)
      (Pulse.Lib.BoundedIntegers.bounded_int_size_t @u0))
    :qid equation_Pulse.Lib.BoundedIntegers.bounded_int_size_t))
  :named equation_Pulse.Lib.BoundedIntegers.bounded_int_size_t))
; Equation for Pulse.Lib.BoundedIntegers.fits
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(26,4-26,8); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.BoundedIntegers.fits @x0) (Tm_abs_8c23190ba9f2e322babc848d32f6266a @x0))
    :pattern ((Pulse.Lib.BoundedIntegers.fits @x0))
    :qid equation_Pulse.Lib.BoundedIntegers.fits))
  :named equation_Pulse.Lib.BoundedIntegers.fits))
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
; interpretation_Tm_abs_24a873797f26156ae9d97fe9aa2a95c1
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(237,37-237,43); use=Pulse.Lib.BoundedIntegers.fst(237,37-237,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_24a873797f26156ae9d97fe9aa2a95c1 @x0) @x1)
     (FStar.SizeT.lt @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_24a873797f26156ae9d97fe9aa2a95c1 @x0) @x1))
    :qid interpretation_Tm_abs_24a873797f26156ae9d97fe9aa2a95c1))
  :named interpretation_Tm_abs_24a873797f26156ae9d97fe9aa2a95c1))
; interpretation_Tm_abs_3729d5ec1db42e214d5915398852302c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(241,37-241,43); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_3729d5ec1db42e214d5915398852302c @x0) @x1)
     (FStar.SizeT.rem @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_3729d5ec1db42e214d5915398852302c @x0) @x1))
    :qid interpretation_Tm_abs_3729d5ec1db42e214d5915398852302c))
  :named interpretation_Tm_abs_3729d5ec1db42e214d5915398852302c))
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
; interpretation_Tm_abs_63fb2cefe8a09ad45caa8eb2d2cf7613
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(233,18-233,33); use=Pulse.Lib.BoundedIntegers.fst(233,18-233,33)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_63fb2cefe8a09ad45caa8eb2d2cf7613 @x0) (FStar.SizeT.v @x0))
    :pattern ((ApplyTT Tm_abs_63fb2cefe8a09ad45caa8eb2d2cf7613 @x0))
    :qid interpretation_Tm_abs_63fb2cefe8a09ad45caa8eb2d2cf7613))
  :named interpretation_Tm_abs_63fb2cefe8a09ad45caa8eb2d2cf7613))
; interpretation_Tm_abs_78a60ebce236d2dda5a04300895055f9
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(238,38-238,45); use=Pulse.Lib.BoundedIntegers.fst(238,38-238,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_78a60ebce236d2dda5a04300895055f9 @x0) @x1)
     (FStar.SizeT.lte @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_78a60ebce236d2dda5a04300895055f9 @x0) @x1))
    :qid interpretation_Tm_abs_78a60ebce236d2dda5a04300895055f9))
  :named interpretation_Tm_abs_78a60ebce236d2dda5a04300895055f9))
; interpretation_Tm_abs_85aff10bd53fe71f32acdc9ed77bb693
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(235,24-235,43); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_85aff10bd53fe71f32acdc9ed77bb693 @x0) @x1)
     (FStar.SizeT.add @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_85aff10bd53fe71f32acdc9ed77bb693 @x0) @x1))
    :qid interpretation_Tm_abs_85aff10bd53fe71f32acdc9ed77bb693))
  :named interpretation_Tm_abs_85aff10bd53fe71f32acdc9ed77bb693))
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
; interpretation_Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(234,18-234,41); use=Pulse.Lib.BoundedIntegers.fst(234,18-234,41)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d @x0) (FStar.SizeT.uint_to_t @x0))
    :pattern ((ApplyTT Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d @x0))
    :qid interpretation_Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d))
  :named interpretation_Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d))
; interpretation_Tm_abs_a2a448825b0cf15b68bc1778d0732045
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(242,37-242,46); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_a2a448825b0cf15b68bc1778d0732045 @x0) @x1)
     (FStar.SizeT.div @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_a2a448825b0cf15b68bc1778d0732045 @x0) @x1))
    :qid interpretation_Tm_abs_a2a448825b0cf15b68bc1778d0732045))
  :named interpretation_Tm_abs_a2a448825b0cf15b68bc1778d0732045))
; interpretation_Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(239,37-239,43); use=Pulse.Lib.BoundedIntegers.fst(239,37-239,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4 @x0) @x1)
     (FStar.SizeT.gt @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4 @x0) @x1))
    :qid interpretation_Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4))
  :named interpretation_Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4))
; interpretation_Tm_abs_c8405049f7f52c2539b40cb8f7e09595
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(232,21-232,49); use=Pulse.Lib.BoundedIntegers.fst(232,21-232,49)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_c8405049f7f52c2539b40cb8f7e09595 @x0)
     (Prims.l_and
      (Prims.b2t
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
          (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
         @x0)
        (BoxInt 0)))
      (FStar.SizeT.fits @x0)))
    :pattern ((ApplyTT Tm_abs_c8405049f7f52c2539b40cb8f7e09595 @x0))
    :qid interpretation_Tm_abs_c8405049f7f52c2539b40cb8f7e09595))
  :named interpretation_Tm_abs_c8405049f7f52c2539b40cb8f7e09595))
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
; interpretation_Tm_abs_d00c31d72cfac94717a36fe076862bc3
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(236,24-236,43); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_d00c31d72cfac94717a36fe076862bc3 @x0) @x1)
     (FStar.SizeT.sub @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_d00c31d72cfac94717a36fe076862bc3 @x0) @x1))
    :qid interpretation_Tm_abs_d00c31d72cfac94717a36fe076862bc3))
  :named interpretation_Tm_abs_d00c31d72cfac94717a36fe076862bc3))
; interpretation_Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(240,38-240,45); use=Pulse.Lib.BoundedIntegers.fst(240,38-240,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16 @x0) @x1)
     (FStar.SizeT.gte @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16 @x0) @x1))
    :qid interpretation_Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16))
  :named interpretation_Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16))
; kinding_Tm_arrow_13d5227236c978c32b10db3c97e976eb
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_13d5227236c978c32b10db3c97e976eb (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_13d5227236c978c32b10db3c97e976eb))
; kinding_Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,8)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb))
  :named kinding_Tm_arrow_34bef289f5c8c87af2d4bf337ee99bbb))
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
; kinding_Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-26,21); use=Pulse.Lib.BoundedIntegers.fst(26,4-26,8)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d))
  :named kinding_Tm_arrow_5dc30d718cdde67c36ba7fa1630efb7d))
; kinding_Tm_arrow_900bb2b062a91e576fa30134a2272842
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_900bb2b062a91e576fa30134a2272842 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_900bb2b062a91e576fa30134a2272842 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_900bb2b062a91e576fa30134a2272842))
  :named kinding_Tm_arrow_900bb2b062a91e576fa30134a2272842))
; kinding_Tm_arrow_bbc4b32bb5c411897890944c4decf274
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.fits; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_bbc4b32bb5c411897890944c4decf274 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_bbc4b32bb5c411897890944c4decf274))
; kinding_Tm_arrow_da6e98a846ee606cb40a989a6e52c23d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_da6e98a846ee606cb40a989a6e52c23d (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_da6e98a846ee606cb40a989a6e52c23d))
; kinding_Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less_Equals; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-32,54); use=Pulse.Lib.BoundedIntegers.fst(25,19-32,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982))
  :named kinding_Tm_arrow_f2211d48b3f5e1b92bf3bf11fb8a8982))
; kinding_Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-27,21); use=Pulse.Lib.BoundedIntegers.fst(25,19-27,5)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75))
  :named kinding_Tm_arrow_f3eb8237ba1d415ea2a5f916b1e63a75))
; kinding_Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67 (Tm_type U_zero))
  :named kinding_Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67))
; kinding_Tm_ghost_arrow_937ffeb4bbc584dd860302869349ffa1
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_ghost_arrow_937ffeb4bbc584dd860302869349ffa1 (Tm_type U_zero))
  :named kinding_Tm_ghost_arrow_937ffeb4bbc584dd860302869349ffa1))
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
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.v; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(27,4-27,5); use=Pulse.Lib.BoundedIntegers.fst(27,4-27,5)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.BoundedIntegers.v@tok @x0) (Pulse.Lib.BoundedIntegers.v @x0))
    :pattern ((ApplyTT Pulse.Lib.BoundedIntegers.v@tok @x0))
    :qid token_correspondence_Pulse.Lib.BoundedIntegers.v))
  :named token_correspondence_Pulse.Lib.BoundedIntegers.v))
; tot_fun_Tm_abs_3729d5ec1db42e214d5915398852302c
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_3729d5ec1db42e214d5915398852302c)
   ;; def=Pulse.Lib.BoundedIntegers.fst(241,37-241,43); use=Pulse.Lib.BoundedIntegers.fst(241,37-241,43)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_3729d5ec1db42e214d5915398852302c @x0))
     :pattern ((ApplyTT Tm_abs_3729d5ec1db42e214d5915398852302c @x0))
     :qid tot_fun_Tm_abs_3729d5ec1db42e214d5915398852302c)))
  :named tot_fun_Tm_abs_3729d5ec1db42e214d5915398852302c))
; tot_fun_Tm_abs_85aff10bd53fe71f32acdc9ed77bb693
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_85aff10bd53fe71f32acdc9ed77bb693)
   ;; def=Pulse.Lib.BoundedIntegers.fst(235,24-235,43); use=Pulse.Lib.BoundedIntegers.fst(235,24-235,43)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_85aff10bd53fe71f32acdc9ed77bb693 @x0))
     :pattern ((ApplyTT Tm_abs_85aff10bd53fe71f32acdc9ed77bb693 @x0))
     :qid tot_fun_Tm_abs_85aff10bd53fe71f32acdc9ed77bb693)))
  :named tot_fun_Tm_abs_85aff10bd53fe71f32acdc9ed77bb693))
; tot_fun_Tm_abs_a2a448825b0cf15b68bc1778d0732045
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_a2a448825b0cf15b68bc1778d0732045)
   ;; def=Pulse.Lib.BoundedIntegers.fst(242,37-242,46); use=Pulse.Lib.BoundedIntegers.fst(242,37-242,46)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_a2a448825b0cf15b68bc1778d0732045 @x0))
     :pattern ((ApplyTT Tm_abs_a2a448825b0cf15b68bc1778d0732045 @x0))
     :qid tot_fun_Tm_abs_a2a448825b0cf15b68bc1778d0732045)))
  :named tot_fun_Tm_abs_a2a448825b0cf15b68bc1778d0732045))
; tot_fun_Tm_abs_d00c31d72cfac94717a36fe076862bc3
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (and
   (IsTotFun Tm_abs_d00c31d72cfac94717a36fe076862bc3)
   ;; def=Pulse.Lib.BoundedIntegers.fst(236,24-236,43); use=Pulse.Lib.BoundedIntegers.fst(236,24-236,43)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_d00c31d72cfac94717a36fe076862bc3 @x0))
     :pattern ((ApplyTT Tm_abs_d00c31d72cfac94717a36fe076862bc3 @x0))
     :qid tot_fun_Tm_abs_d00c31d72cfac94717a36fe076862bc3)))
  :named tot_fun_Tm_abs_d00c31d72cfac94717a36fe076862bc3))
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
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(231,9-231,27); use=Pulse.Lib.BoundedIntegers.fst(231,9-231,27)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (Pulse.Lib.BoundedIntegers.bounded_int_size_t @u0)
     (Pulse.Lib.BoundedIntegers.bounded_int (FStar.SizeT.t Dummy_value)))
    :pattern ((Pulse.Lib.BoundedIntegers.bounded_int_size_t @u0))
    :qid typing_Pulse.Lib.BoundedIntegers.bounded_int_size_t))
  :named typing_Pulse.Lib.BoundedIntegers.bounded_int_size_t))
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
; typing_Tm_abs_24a873797f26156ae9d97fe9aa2a95c1
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_24a873797f26156ae9d97fe9aa2a95c1 Tm_arrow_3ba06e4c12d431bb8decb21d117369bf)
  :named typing_Tm_abs_24a873797f26156ae9d97fe9aa2a95c1))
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
; typing_Tm_abs_63fb2cefe8a09ad45caa8eb2d2cf7613
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_63fb2cefe8a09ad45caa8eb2d2cf7613 Tm_ghost_arrow_937ffeb4bbc584dd860302869349ffa1)
  :named typing_Tm_abs_63fb2cefe8a09ad45caa8eb2d2cf7613))
; typing_Tm_abs_78a60ebce236d2dda5a04300895055f9
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_78a60ebce236d2dda5a04300895055f9 Tm_arrow_8afa17d239047ff9e126b23943854cd0)
  :named typing_Tm_abs_78a60ebce236d2dda5a04300895055f9))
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
; typing_Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d Tm_ghost_arrow_3ebad8e705e44eedff4e0cc47c19eb67)
  :named typing_Tm_abs_91afa2f7ca4c4198fddd8d4ba85c085d))
; typing_Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4 Tm_arrow_4fb87aa2b11f10fff6bf118c542d6d95)
  :named typing_Tm_abs_b3d8f83b1858524a8ab2d4a4881095e4))
; typing_Tm_abs_c8405049f7f52c2539b40cb8f7e09595
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_c8405049f7f52c2539b40cb8f7e09595 Tm_arrow_3a9c22ddc54716caa0276c05e792d97e)
  :named typing_Tm_abs_c8405049f7f52c2539b40cb8f7e09595))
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
; typing_Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_size_t; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16 Tm_arrow_970fb1ec688ca4c284ee8ac6ccdc6d45)
  :named typing_Tm_abs_d86f7ac8d7c636e0a89c409f040d3b16))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)





; Encoding query formula : (forall (x: FStar.SizeT.t). Pulse.Lib.BoundedIntegers.v x >= 0) /\
; (forall (x: Prims.nat).
;     x <= Pulse.Lib.BoundedIntegers.v (FStar.SizeT.uint_to_t 0xffff <: FStar.SizeT.t) ==>
;     Pulse.Lib.BoundedIntegers.fits x)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bounded_unsigned_size_t’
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
   ;; def=Pulse.Lib.BoundedIntegers.fst(70,21-73,3); use=Pulse.Lib.BoundedIntegers.fst(251,15-251,17)
   (and
    ;; def=Pulse.Lib.BoundedIntegers.fst(71,4-71,73); use=Pulse.Lib.BoundedIntegers.fst(251,15-251,17)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 (FStar.SizeT.t Dummy_value))
       ;; def=Pulse.Lib.BoundedIntegers.fst(71,19-71,27); use=Pulse.Lib.BoundedIntegers.fst(251,15-251,17)
       (or
        label_1
        ;; def=Pulse.Lib.BoundedIntegers.fst(71,19-71,27); use=Pulse.Lib.BoundedIntegers.fst(251,15-251,17)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.Lib.BoundedIntegers.op_Greater_Equals@tok Prims.int)
            (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.Lib.BoundedIntegers.v@tok (FStar.SizeT.t Dummy_value))
             (Pulse.Lib.BoundedIntegers.bounded_int_size_t Dummy_value))
            @x0))
          (BoxInt 0)))))
      :qid @query))
    ;; def=Pulse.Lib.BoundedIntegers.fst(72,4-72,52); use=Pulse.Lib.BoundedIntegers.fst(251,15-251,17)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.nat)
        ;; def=Pulse.Lib.BoundedIntegers.fst(72,21-72,37); use=Pulse.Lib.BoundedIntegers.fst(251,15-251,17)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.Lib.BoundedIntegers.op_Less_Equals@tok Prims.int)
            (Pulse.Lib.BoundedIntegers.bounded_int_int Dummy_value))
           @x0)
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.Lib.BoundedIntegers.v@tok (FStar.SizeT.t Dummy_value))
            (Pulse.Lib.BoundedIntegers.bounded_int_size_t Dummy_value))
           (FStar.SizeT.uint_to_t (BoxInt 65535))))))
       ;; def=Pulse.Lib.BoundedIntegers.fst(72,42-72,51); use=Pulse.Lib.BoundedIntegers.fst(251,15-251,17)
       (or
        label_2
        ;; def=Pulse.Lib.BoundedIntegers.fst(72,42-72,51); use=Pulse.Lib.BoundedIntegers.fst(251,15-251,17)
        (Valid
         ;; def=Pulse.Lib.BoundedIntegers.fst(72,42-72,51); use=Pulse.Lib.BoundedIntegers.fst(251,15-251,17)
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.Lib.BoundedIntegers.fits@tok (FStar.SizeT.t Dummy_value))
           (Pulse.Lib.BoundedIntegers.bounded_int_size_t Dummy_value))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.BoundedIntegers.bounded_unsigned_size_t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__op_Less (Term Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Less (Term) Term)
(declare-fun Pulse.Lib.BoundedIntegers.op_Less@tok () Term)
(declare-fun Tm_abs_769403ada3dfd67c4aa2a4406ca5ba07 (Term) Term)
; y: t -> b: bool{b = (projectee.v x < projectee.v y)}
(declare-fun Tm_arrow_1630ce7c82c7e964616be7791c7347f0 (Term Term Term) Term)
; x: t -> y: t -> b: bool{b = (projectee.v x < projectee.v y)}
(declare-fun Tm_arrow_272cf3458a2ecaea7b8637d2039de954 (Term Term) Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> b: bool{b = (projectee.v x < projectee.v y)}
(declare-fun Tm_arrow_38c54e6d1829eebcff3dfa878a4a2533 () Term)
; {| projectee: bounded_int t |} -> x: t -> y: t -> b: bool{b = (projectee.v x < projectee.v y)}
(declare-fun Tm_arrow_3e10e4ddef9971d2aa4251c487982982 (Term) Term)
; x: t -> y: t -> b: bool{b = (projectee.v x < projectee.v y)}
(declare-fun Tm_arrow_875308b5e332f4386a9c40d647298f62 (Term Term) Term)
(declare-fun Tm_refine_f86bdd4d456110fdcf6781fb51c8fc5c (Term Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.bounded_int_u32; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.BoundedIntegers.op_Less@tok))
  :named @kick_partial_app_c0d101d9becf3a852a419ea2b84ace5d))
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
; Equation for Pulse.Lib.BoundedIntegers.op_Less
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,6-31,7); use=Pulse.Lib.BoundedIntegers.fst(31,6-31,7)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.BoundedIntegers.op_Less @x0) (Tm_abs_769403ada3dfd67c4aa2a4406ca5ba07 @x0))
    :pattern ((Pulse.Lib.BoundedIntegers.op_Less @x0))
    :qid equation_Pulse.Lib.BoundedIntegers.op_Less))
  :named equation_Pulse.Lib.BoundedIntegers.op_Less))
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
; kinding_Tm_arrow_38c54e6d1829eebcff3dfa878a4a2533
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! (HasType Tm_arrow_38c54e6d1829eebcff3dfa878a4a2533 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_38c54e6d1829eebcff3dfa878a4a2533))
; kinding_Tm_arrow_3e10e4ddef9971d2aa4251c487982982
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,6-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,7)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_3e10e4ddef9971d2aa4251c487982982 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_3e10e4ddef9971d2aa4251c487982982 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_3e10e4ddef9971d2aa4251c487982982))
  :named kinding_Tm_arrow_3e10e4ddef9971d2aa4251c487982982))
; kinding_Tm_arrow_875308b5e332f4386a9c40d647298f62
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(25,19-31,52); use=Pulse.Lib.BoundedIntegers.fst(25,19-31,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_875308b5e332f4386a9c40d647298f62 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_875308b5e332f4386a9c40d647298f62 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_875308b5e332f4386a9c40d647298f62))
  :named kinding_Tm_arrow_875308b5e332f4386a9c40d647298f62))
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
;;; Fact-ids: Name Pulse.Lib.BoundedIntegers.op_Less; Namespace Pulse.Lib.BoundedIntegers
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(31,6-31,7); use=Pulse.Lib.BoundedIntegers.fst(31,6-31,7)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.BoundedIntegers.op_Less@tok @x0) (Pulse.Lib.BoundedIntegers.op_Less @x0))
    :pattern ((ApplyTT Pulse.Lib.BoundedIntegers.op_Less@tok @x0))
    :qid token_correspondence_Pulse.Lib.BoundedIntegers.op_Less))
  :named token_correspondence_Pulse.Lib.BoundedIntegers.op_Less))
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
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_691433702d4831358d3311cfb7260f3a () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_691433702d4831358d3311cfb7260f3a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_691433702d4831358d3311cfb7260f3a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.BoundedIntegers.fst(255,20-255,52); use=Pulse.Lib.BoundedIntegers.fst(255,20-255,52)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_691433702d4831358d3311cfb7260f3a)
     (and
      (HasTypeFuel @u0 @x1 (FStar.SizeT.t Dummy_value))
      ;; def=Pulse.Lib.BoundedIntegers.fst(255,39-255,49); use=Pulse.Lib.BoundedIntegers.fst(255,39-255,49)
      (BoxBool_proj_0
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.Lib.BoundedIntegers.op_Less@tok (FStar.SizeT.t Dummy_value))
          (Pulse.Lib.BoundedIntegers.bounded_int_size_t Dummy_value))
         @x1)
        (FStar.SizeT.uint_to_t (BoxInt 1024))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_691433702d4831358d3311cfb7260f3a))
    :qid refinement_interpretation_Tm_refine_691433702d4831358d3311cfb7260f3a))
  :named refinement_interpretation_Tm_refine_691433702d4831358d3311cfb7260f3a))
; haseq for Tm_refine_691433702d4831358d3311cfb7260f3a
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_691433702d4831358d3311cfb7260f3a))
   (Valid (Prims.hasEq U_zero (FStar.SizeT.t Dummy_value))))
  :named haseqTm_refine_691433702d4831358d3311cfb7260f3a))



; Encoding query formula : forall (x: FStar.SizeT.t{x < (FStar.SizeT.uint_to_t 1024 <: FStar.SizeT.t)}).
;   (* - Could not prove post-condition *)
;   Pulse.Lib.BoundedIntegers.bounded_int_size_t.fits (Pulse.Lib.BoundedIntegers.bounded_int_size_t.v x
;        +
;       Pulse.Lib.BoundedIntegers.bounded_int_size_t.v (FStar.SizeT.uint_to_t 1 <: FStar.SizeT.t))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let size_t_plus_one’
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
      (HasType @x0 Tm_refine_691433702d4831358d3311cfb7260f3a)
      ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(255,57-255,58)
      (or
       label_1
       ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(255,57-255,58)
       (Valid
        ;; def=Pulse.Lib.BoundedIntegers.fst(29,44-29,60); use=Pulse.Lib.BoundedIntegers.fst(255,57-255,58)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__fits@tok
           (FStar.SizeT.t Dummy_value))
          (Pulse.Lib.BoundedIntegers.bounded_int_size_t Dummy_value))
         (Prims.op_Addition
          (ApplyTT
           (ApplyTT
            (ApplyTT
             Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok
             (FStar.SizeT.t Dummy_value))
            (Pulse.Lib.BoundedIntegers.bounded_int_size_t Dummy_value))
           @x0)
          (ApplyTT
           (ApplyTT
            (ApplyTT
             Pulse.Lib.BoundedIntegers.__proj__Mkbounded_int__item__v@tok
             (FStar.SizeT.t Dummy_value))
            (Pulse.Lib.BoundedIntegers.bounded_int_size_t Dummy_value))
           (FStar.SizeT.uint_to_t (BoxInt 1))))))))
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

; QUERY ID: (Pulse.Lib.BoundedIntegers.size_t_plus_one, 1)
; STATUS: unsat
