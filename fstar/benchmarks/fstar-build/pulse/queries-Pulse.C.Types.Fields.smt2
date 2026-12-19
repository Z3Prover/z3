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
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.string () Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.C.Types.Base.typedef (Term) Term)
; Constructor
(declare-fun Pulse.C.Types.Fields.Mkfield_description_t (Term Term Term Term Term) Term)
; Projector
(declare-fun Pulse.C.Types.Fields.Mkfield_description_t_@fd_def (Term) Term)
; Projector
(declare-fun Pulse.C.Types.Fields.Mkfield_description_t_@fd_empty (Term) Term)
; Projector
(declare-fun Pulse.C.Types.Fields.Mkfield_description_t_@fd_type (Term) Term)
; Projector
(declare-fun Pulse.C.Types.Fields.Mkfield_description_t_@fd_typedef (Term) Term)
; Projector
(declare-fun Pulse.C.Types.Fields.Mkfield_description_t_@t (Term) Term)
(declare-fun Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def (Term Term) Term)
(declare-fun Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok () Term)
(declare-fun Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty (Term Term) Term)
(declare-fun Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type (Term Term) Term)
(declare-fun Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok () Term)
(declare-fun Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef (Term Term) Term)
(declare-fun Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok () Term)
; Constructor
(declare-fun Pulse.C.Types.Fields.field_description_t (Term) Term)
; token
(declare-fun Pulse.C.Types.Fields.field_description_t@tok () Term)
(declare-fun Pulse.C.Types.Fields.field_t_cons (Term Term Term) Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
; projectee: field_description_t t -> _: string -> Prims.GTot bool
(declare-fun Tm_arrow_118b3edc17bb976f3e83db00f17debeb () Term)
; s: string -> Pure (typedef (projectee.fd_type s))
(declare-fun Tm_arrow_141f7b96f219e49c6f942f924fc69088 (Term Term) Term)
; s: Prims.string -> Type0
(declare-fun Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; projectee: field_description_t t -> s: string -> Pure (typedef (projectee.fd_type s))
(declare-fun Tm_arrow_b569f78d969b941a20b001e2c3a2241f () Term)
; s: string -> Pure (typedef (fd_type s))
(declare-fun Tm_arrow_cc77cf6f347bd6e4b731dbf0455ca094 (Term Term) Term)
; projectee: field_description_t t -> _: string -> Type0
(declare-fun Tm_arrow_d7483bd81a8bcb3dc9a338cab2482f45 () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; _: string -> Prims.GTot bool
(declare-fun Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3 () Term)
(declare-fun Tm_refine_036b72f03422dc4aa19e5049f03e791a (Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_4bf7b7074f7973c969c3671e7e41fecf (Term Term) Term)
(declare-fun Tm_refine_6e5dac50981975167bb3e621090e727d (Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_e9ce25a58df773553be635a34a264039 (Term Term) Term)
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
(define-fun is-Pulse.C.Types.Fields.Mkfield_description_t ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 121)
  (=
   __@x0
   (Pulse.C.Types.Fields.Mkfield_description_t
    (Pulse.C.Types.Fields.Mkfield_description_t_@t __@x0)
    (Pulse.C.Types.Fields.Mkfield_description_t_@fd_def __@x0)
    (Pulse.C.Types.Fields.Mkfield_description_t_@fd_empty __@x0)
    (Pulse.C.Types.Fields.Mkfield_description_t_@fd_type __@x0)
    (Pulse.C.Types.Fields.Mkfield_description_t_@fd_typedef __@x0)))))
; kick_partial_app
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef; Namespace Pulse.C.Types.Fields
(assert
 (! (Valid
   (ApplyTT __uu__PartialApp Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok))
  :named @kick_partial_app_e53bf3736dac7d746553884028df30c5))
; kick_partial_app
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty; Namespace Pulse.C.Types.Fields
(assert
 (! (Valid
   (ApplyTT __uu__PartialApp Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok))
  :named @kick_partial_app_ef56c60995f0baeac2941dc8a3f59b2e))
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
; interpretation_Tm_arrow_118b3edc17bb976f3e83db00f17debeb
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(20,5-21,30); use=Pulse.C.Types.Fields.fsti(20,5-21,30)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_118b3edc17bb976f3e83db00f17debeb)
     (and
      ;; def=Pulse.C.Types.Fields.fsti(20,5-21,30); use=Pulse.C.Types.Fields.fsti(20,5-21,30)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Pulse.C.Types.Fields.field_description_t @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.C.Types.Fields_interpretation_Tm_arrow_118b3edc17bb976f3e83db00f17debeb.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.Fields.fsti(20,5-21,30); use=Pulse.C.Types.Fields.fsti(20,5-21,30)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.C.Types.Fields_interpretation_Tm_arrow_118b3edc17bb976f3e83db00f17debeb.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_118b3edc17bb976f3e83db00f17debeb))
    :qid Pulse.C.Types.Fields_interpretation_Tm_arrow_118b3edc17bb976f3e83db00f17debeb))
  :named Pulse.C.Types.Fields_interpretation_Tm_arrow_118b3edc17bb976f3e83db00f17debeb))
; interpretation_Tm_arrow_141f7b96f219e49c6f942f924fc69088
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,19-24,56); use=Pulse.C.Types.Fields.fsti(24,19-24,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_141f7b96f219e49c6f942f924fc69088 @x1 @x2))
     (and
      ;; def=Pulse.C.Types.Fields.fsti(24,19-24,56); use=Pulse.C.Types.Fields.fsti(24,19-24,56)
      (forall ((@x3 Term))
       (! (implies
         (and
          ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Fields.fsti(24,67-24,77)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
             @x2)
            @x3))
          (HasType @x3 Prims.string))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_6e5dac50981975167bb3e621090e727d @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.C.Types.Fields_interpretation_Tm_arrow_141f7b96f219e49c6f942f924fc69088.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_141f7b96f219e49c6f942f924fc69088 @x1 @x2)))
    :qid Pulse.C.Types.Fields_interpretation_Tm_arrow_141f7b96f219e49c6f942f924fc69088))
  :named Pulse.C.Types.Fields_interpretation_Tm_arrow_141f7b96f219e49c6f942f924fc69088))
; interpretation_Tm_arrow_b569f78d969b941a20b001e2c3a2241f
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(20,5-24,56); use=Pulse.C.Types.Fields.fsti(20,5-24,56)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_b569f78d969b941a20b001e2c3a2241f)
     (and
      ;; def=Pulse.C.Types.Fields.fsti(20,5-24,56); use=Pulse.C.Types.Fields.fsti(20,5-24,56)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Pulse.C.Types.Fields.field_description_t @x1)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_arrow_141f7b96f219e49c6f942f924fc69088 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.C.Types.Fields_interpretation_Tm_arrow_b569f78d969b941a20b001e2c3a2241f.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.Fields.fsti(20,5-24,56); use=Pulse.C.Types.Fields.fsti(20,5-24,56)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.C.Types.Fields_interpretation_Tm_arrow_b569f78d969b941a20b001e2c3a2241f.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_b569f78d969b941a20b001e2c3a2241f))
    :qid Pulse.C.Types.Fields_interpretation_Tm_arrow_b569f78d969b941a20b001e2c3a2241f))
  :named Pulse.C.Types.Fields_interpretation_Tm_arrow_b569f78d969b941a20b001e2c3a2241f))
; interpretation_Tm_arrow_cc77cf6f347bd6e4b731dbf0455ca094
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,19-24,56); use=Pulse.C.Types.Fields.fsti(24,19-24,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cc77cf6f347bd6e4b731dbf0455ca094 @x1 @x2))
     (and
      ;; def=Pulse.C.Types.Fields.fsti(24,19-24,56); use=Pulse.C.Types.Fields.fsti(24,19-24,56)
      (forall ((@x3 Term))
       (! (implies
         (and
          ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Fields.fsti(24,67-24,77)
          (BoxBool_proj_0 (ApplyTT @x1 @x3))
          (HasType @x3 Prims.string))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_e9ce25a58df773553be635a34a264039 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.C.Types.Fields_interpretation_Tm_arrow_cc77cf6f347bd6e4b731dbf0455ca094.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cc77cf6f347bd6e4b731dbf0455ca094 @x1 @x2)))
    :qid Pulse.C.Types.Fields_interpretation_Tm_arrow_cc77cf6f347bd6e4b731dbf0455ca094))
  :named Pulse.C.Types.Fields_interpretation_Tm_arrow_cc77cf6f347bd6e4b731dbf0455ca094))
; interpretation_Tm_arrow_d7483bd81a8bcb3dc9a338cab2482f45
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(20,5-23,27); use=Pulse.C.Types.Fields.fsti(20,5-23,27)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_d7483bd81a8bcb3dc9a338cab2482f45)
     (and
      ;; def=Pulse.C.Types.Fields.fsti(20,5-23,27); use=Pulse.C.Types.Fields.fsti(20,5-23,27)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Pulse.C.Types.Fields.field_description_t @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.C.Types.Fields_interpretation_Tm_arrow_d7483bd81a8bcb3dc9a338cab2482f45.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.Fields.fsti(20,5-23,27); use=Pulse.C.Types.Fields.fsti(20,5-23,27)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.C.Types.Fields_interpretation_Tm_arrow_d7483bd81a8bcb3dc9a338cab2482f45.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_d7483bd81a8bcb3dc9a338cab2482f45))
    :qid Pulse.C.Types.Fields_interpretation_Tm_arrow_d7483bd81a8bcb3dc9a338cab2482f45))
  :named Pulse.C.Types.Fields_interpretation_Tm_arrow_d7483bd81a8bcb3dc9a338cab2482f45))
; interpretation_Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(21,11-21,30); use=Pulse.C.Types.Fields.fsti(21,11-21,30)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3)
     ;; def=Pulse.C.Types.Fields.fsti(21,11-21,30); use=Pulse.C.Types.Fields.fsti(21,11-21,30)
     (forall ((@x1 Term))
      (! (implies (HasType @x1 Prims.string) (HasType (ApplyTT @x0 @x1) Prims.bool))
       :pattern ((ApplyTT @x0 @x1))
       :qid Pulse.C.Types.Fields_interpretation_Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3.1)))
    :pattern ((HasTypeZ @x0 Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3))
    :qid Pulse.C.Types.Fields_interpretation_Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3))
  :named Pulse.C.Types.Fields_interpretation_Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3))
; interpretation_Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca
;;; Fact-ids: Name Pulse.C.Typestring.mk_string_t; Namespace Pulse.C.Typestring
(assert
 (! ;; def=FStar.String.fsti(40,21-40,27); use=Pulse.C.Typestring.fsti(152,16-152,24)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca)
     (and
      ;; def=FStar.String.fsti(40,21-40,27); use=Pulse.C.Typestring.fsti(152,16-152,24)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.string) (HasType (ApplyTT @x0 @x1) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.C.Typestring_interpretation_Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca))
    :qid Pulse.C.Typestring_interpretation_Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca))
  :named Pulse.C.Typestring_interpretation_Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (= 203 (Term_constr_id Prims.string)) :named constructor_distinct_Prims.string))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Constructor distinct
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(20,5-20,24); use=Pulse.C.Types.Fields.fsti(20,5-20,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 121 (Term_constr_id (Pulse.C.Types.Fields.Mkfield_description_t @x0 @x1 @x2 @x3 @x4)))
    :pattern ((Pulse.C.Types.Fields.Mkfield_description_t @x0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_Pulse.C.Types.Fields.Mkfield_description_t))
  :named constructor_distinct_Pulse.C.Types.Fields.Mkfield_description_t))
; Constructor distinct
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(20,5-20,24); use=Pulse.C.Types.Fields.fsti(20,5-20,24)
  (forall ((@x0 Term))
   (! (= 106 (Term_constr_id (Pulse.C.Types.Fields.field_description_t @x0)))
    :pattern ((Pulse.C.Types.Fields.field_description_t @x0))
    :qid constructor_distinct_Pulse.C.Types.Fields.field_description_t))
  :named constructor_distinct_Pulse.C.Types.Fields.field_description_t))
; data constructor typing elim
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(20,5-20,24); use=Pulse.C.Types.Fields.fsti(20,5-20,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.C.Types.Fields.Mkfield_description_t @x1 @x2 @x3 @x4 @x5)
      (Pulse.C.Types.Fields.field_description_t @x6))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type U_zero))
      (HasTypeFuel @u0 @x2 Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3)
      (HasTypeFuel @u0 @x3 (Tm_refine_036b72f03422dc4aa19e5049f03e791a @x2))
      (HasTypeFuel @u0 @x4 Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca)
      (HasTypeFuel @u0 @x5 (Tm_arrow_cc77cf6f347bd6e4b731dbf0455ca094 @x2 @x4))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.C.Types.Fields.Mkfield_description_t @x1 @x2 @x3 @x4 @x5)
       (Pulse.C.Types.Fields.field_description_t @x6)))
    :qid data_elim_Pulse.C.Types.Fields.Mkfield_description_t))
  :named data_elim_Pulse.C.Types.Fields.Mkfield_description_t))
; data constructor typing intro
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(20,5-20,24); use=Pulse.C.Types.Fields.fsti(20,5-20,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      (HasTypeFuel @u0 @x2 Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3)
      (HasTypeFuel @u0 @x3 (Tm_refine_036b72f03422dc4aa19e5049f03e791a @x2))
      (HasTypeFuel @u0 @x4 Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca)
      (HasTypeFuel @u0 @x5 (Tm_arrow_cc77cf6f347bd6e4b731dbf0455ca094 @x2 @x4)))
     (HasTypeFuel
      @u0
      (Pulse.C.Types.Fields.Mkfield_description_t @x1 @x2 @x3 @x4 @x5)
      (Pulse.C.Types.Fields.field_description_t @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.C.Types.Fields.Mkfield_description_t @x1 @x2 @x3 @x4 @x5)
       (Pulse.C.Types.Fields.field_description_t @x1)))
    :qid data_typing_intro_Pulse.C.Types.Fields.Mkfield_description_t@tok))
  :named data_typing_intro_Pulse.C.Types.Fields.Mkfield_description_t@tok))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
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
; fresh token
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! (= 107 (Term_constr_id Pulse.C.Types.Fields.field_description_t@tok))
  :named fresh_token_Pulse.C.Types.Fields.field_description_t@tok))
; inversion axiom
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(20,5-20,24); use=Pulse.C.Types.Fields.fsti(20,5-20,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Pulse.C.Types.Fields.field_description_t @x2))
     (and
      (is-Pulse.C.Types.Fields.Mkfield_description_t @x1)
      (= @x2 (Pulse.C.Types.Fields.Mkfield_description_t_@t @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Pulse.C.Types.Fields.field_description_t @x2)))
    :qid fuel_guarded_inversion_Pulse.C.Types.Fields.field_description_t))
  :named fuel_guarded_inversion_Pulse.C.Types.Fields.field_description_t))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; function token typing
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(21,2-21,8); use=Pulse.C.Types.Fields.fsti(21,2-21,8)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
       Tm_arrow_118b3edc17bb976f3e83db00f17debeb))
     ;; def=Pulse.C.Types.Fields.fsti(21,2-21,8); use=Pulse.C.Types.Fields.fsti(21,2-21,8)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
         @x2)
        (Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def @x1 @x2))
       :pattern ((Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def @x1 @x2))
       :qid function_token_typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def.1)))
    :pattern ((ApplyTT @x0 Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok))
    :qid function_token_typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def))
  :named function_token_typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def))
; function token typing
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(23,2-23,9); use=Pulse.C.Types.Fields.fsti(23,2-23,9)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
       Tm_arrow_d7483bd81a8bcb3dc9a338cab2482f45))
     ;; def=Pulse.C.Types.Fields.fsti(23,2-23,9); use=Pulse.C.Types.Fields.fsti(23,2-23,9)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
         @x2)
        (Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type @x1 @x2))
       :pattern ((Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type @x1 @x2))
       :qid
        function_token_typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type.1)))
    :pattern ((ApplyTT @x0 Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok))
    :qid function_token_typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type))
  :named function_token_typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type))
; function token typing
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,2-24,12); use=Pulse.C.Types.Fields.fsti(24,2-24,12)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
       Tm_arrow_b569f78d969b941a20b001e2c3a2241f))
     ;; def=Pulse.C.Types.Fields.fsti(24,2-24,12); use=Pulse.C.Types.Fields.fsti(24,2-24,12)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
         @x2)
        (Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef @x1 @x2))
       :pattern ((Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef @x1 @x2))
       :qid
        function_token_typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef.1)))
    :pattern
     ((ApplyTT @x0 Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok))
    :qid function_token_typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef))
  :named function_token_typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef))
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
; haseq for Tm_refine_036b72f03422dc4aa19e5049f03e791a
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(22,12-22,85); use=Pulse.C.Types.Fields.fsti(22,12-22,85)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_036b72f03422dc4aa19e5049f03e791a @x0)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_036b72f03422dc4aa19e5049f03e791a @x0))))
    :qid haseqTm_refine_036b72f03422dc4aa19e5049f03e791a))
  :named haseqTm_refine_036b72f03422dc4aa19e5049f03e791a))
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
; haseq for Tm_refine_4bf7b7074f7973c969c3671e7e41fecf
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(22,12-22,85); use=Pulse.C.Types.Fields.fsti(22,12-22,85)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4bf7b7074f7973c969c3671e7e41fecf @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4bf7b7074f7973c969c3671e7e41fecf @x0 @x1))))
    :qid haseqTm_refine_4bf7b7074f7973c969c3671e7e41fecf))
  :named haseqTm_refine_4bf7b7074f7973c969c3671e7e41fecf))
; haseq for Tm_refine_6e5dac50981975167bb3e621090e727d
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,35-24,56); use=Pulse.C.Types.Fields.fsti(24,35-24,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6e5dac50981975167bb3e621090e727d @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       U_zero
       (Pulse.C.Types.Base.typedef
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x0)
          @x1)
         @x2)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6e5dac50981975167bb3e621090e727d @x0 @x1 @x2))))
    :qid haseqTm_refine_6e5dac50981975167bb3e621090e727d))
  :named haseqTm_refine_6e5dac50981975167bb3e621090e727d))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; haseq for Tm_refine_e9ce25a58df773553be635a34a264039
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,35-24,56); use=Pulse.C.Types.Fields.fsti(24,35-24,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e9ce25a58df773553be635a34a264039 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Pulse.C.Types.Base.typedef (ApplyTT @x0 @x1)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e9ce25a58df773553be635a34a264039 @x0 @x1))))
    :qid haseqTm_refine_e9ce25a58df773553be635a34a264039))
  :named haseqTm_refine_e9ce25a58df773553be635a34a264039))
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! (and
   (IsTotFun Pulse.C.Types.Fields.field_description_t@tok)
   ;; def=Pulse.C.Types.Fields.fsti(20,5-20,24); use=Pulse.C.Types.Fields.fsti(20,5-20,24)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      (HasType (Pulse.C.Types.Fields.field_description_t @x0) (Tm_type (U_succ U_zero))))
     :pattern ((Pulse.C.Types.Fields.field_description_t @x0))
     :qid kinding_Pulse.C.Types.Fields.field_description_t@tok)))
  :named kinding_Pulse.C.Types.Fields.field_description_t@tok))
; kinding_Tm_arrow_118b3edc17bb976f3e83db00f17debeb
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def; Namespace Pulse.C.Types.Fields
(assert
 (! (HasType Tm_arrow_118b3edc17bb976f3e83db00f17debeb (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_118b3edc17bb976f3e83db00f17debeb))
; kinding_Tm_arrow_141f7b96f219e49c6f942f924fc69088
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,19-24,56); use=Pulse.C.Types.Fields.fsti(24,19-24,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_141f7b96f219e49c6f942f924fc69088 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_141f7b96f219e49c6f942f924fc69088 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_141f7b96f219e49c6f942f924fc69088))
  :named kinding_Tm_arrow_141f7b96f219e49c6f942f924fc69088))
; kinding_Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca
;;; Fact-ids: Name Pulse.C.Typestring.mk_string_t; Namespace Pulse.C.Typestring
(assert
 (! (HasType Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca))
; kinding_Tm_arrow_b569f78d969b941a20b001e2c3a2241f
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef; Namespace Pulse.C.Types.Fields
(assert
 (! (HasType Tm_arrow_b569f78d969b941a20b001e2c3a2241f (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_b569f78d969b941a20b001e2c3a2241f))
; kinding_Tm_arrow_cc77cf6f347bd6e4b731dbf0455ca094
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,19-24,56); use=Pulse.C.Types.Fields.fsti(24,19-24,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_cc77cf6f347bd6e4b731dbf0455ca094 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_cc77cf6f347bd6e4b731dbf0455ca094 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_cc77cf6f347bd6e4b731dbf0455ca094))
  :named kinding_Tm_arrow_cc77cf6f347bd6e4b731dbf0455ca094))
; kinding_Tm_arrow_d7483bd81a8bcb3dc9a338cab2482f45
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type; Namespace Pulse.C.Types.Fields
(assert
 (! (HasType Tm_arrow_d7483bd81a8bcb3dc9a338cab2482f45 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_d7483bd81a8bcb3dc9a338cab2482f45))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; kinding_Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! (HasType Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3 (Tm_type U_zero))
  :named kinding_Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3))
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
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
; Projector equation
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(21,2-21,8); use=Pulse.C.Types.Fields.fsti(21,2-21,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def @x0 @x1)
     (Pulse.C.Types.Fields.Mkfield_description_t_@fd_def @x1))
    :pattern ((Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def @x0 @x1))
    :qid proj_equation_Pulse.C.Types.Fields.Mkfield_description_t_@fd_def))
  :named proj_equation_Pulse.C.Types.Fields.Mkfield_description_t_@fd_def))
; Projector equation
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(22,2-22,10); use=Pulse.C.Types.Fields.fsti(22,2-22,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty @x0 @x1)
     (Pulse.C.Types.Fields.Mkfield_description_t_@fd_empty @x1))
    :pattern ((Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty @x0 @x1))
    :qid proj_equation_Pulse.C.Types.Fields.Mkfield_description_t_@fd_empty))
  :named proj_equation_Pulse.C.Types.Fields.Mkfield_description_t_@fd_empty))
; Projector equation
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(23,2-23,9); use=Pulse.C.Types.Fields.fsti(23,2-23,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type @x0 @x1)
     (Pulse.C.Types.Fields.Mkfield_description_t_@fd_type @x1))
    :pattern ((Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type @x0 @x1))
    :qid proj_equation_Pulse.C.Types.Fields.Mkfield_description_t_@fd_type))
  :named proj_equation_Pulse.C.Types.Fields.Mkfield_description_t_@fd_type))
; Projector equation
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,2-24,12); use=Pulse.C.Types.Fields.fsti(24,2-24,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef @x0 @x1)
     (Pulse.C.Types.Fields.Mkfield_description_t_@fd_typedef @x1))
    :pattern ((Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef @x0 @x1))
    :qid proj_equation_Pulse.C.Types.Fields.Mkfield_description_t_@fd_typedef))
  :named proj_equation_Pulse.C.Types.Fields.Mkfield_description_t_@fd_typedef))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(20,5-20,24); use=Pulse.C.Types.Fields.fsti(20,5-20,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.C.Types.Fields.Mkfield_description_t_@fd_def
      (Pulse.C.Types.Fields.Mkfield_description_t @x0 @x1 @x2 @x3 @x4))
     @x1)
    :pattern ((Pulse.C.Types.Fields.Mkfield_description_t @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.C.Types.Fields.Mkfield_description_t_@fd_def))
  :named projection_inverse_Pulse.C.Types.Fields.Mkfield_description_t_@fd_def))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(20,5-20,24); use=Pulse.C.Types.Fields.fsti(20,5-20,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.C.Types.Fields.Mkfield_description_t_@fd_empty
      (Pulse.C.Types.Fields.Mkfield_description_t @x0 @x1 @x2 @x3 @x4))
     @x2)
    :pattern ((Pulse.C.Types.Fields.Mkfield_description_t @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.C.Types.Fields.Mkfield_description_t_@fd_empty))
  :named projection_inverse_Pulse.C.Types.Fields.Mkfield_description_t_@fd_empty))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(20,5-20,24); use=Pulse.C.Types.Fields.fsti(20,5-20,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.C.Types.Fields.Mkfield_description_t_@fd_type
      (Pulse.C.Types.Fields.Mkfield_description_t @x0 @x1 @x2 @x3 @x4))
     @x3)
    :pattern ((Pulse.C.Types.Fields.Mkfield_description_t @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.C.Types.Fields.Mkfield_description_t_@fd_type))
  :named projection_inverse_Pulse.C.Types.Fields.Mkfield_description_t_@fd_type))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(20,5-20,24); use=Pulse.C.Types.Fields.fsti(20,5-20,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.C.Types.Fields.Mkfield_description_t_@fd_typedef
      (Pulse.C.Types.Fields.Mkfield_description_t @x0 @x1 @x2 @x3 @x4))
     @x4)
    :pattern ((Pulse.C.Types.Fields.Mkfield_description_t @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.C.Types.Fields.Mkfield_description_t_@fd_typedef))
  :named projection_inverse_Pulse.C.Types.Fields.Mkfield_description_t_@fd_typedef))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(20,5-20,24); use=Pulse.C.Types.Fields.fsti(20,5-20,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.C.Types.Fields.Mkfield_description_t_@t
      (Pulse.C.Types.Fields.Mkfield_description_t @x0 @x1 @x2 @x3 @x4))
     @x0)
    :pattern ((Pulse.C.Types.Fields.Mkfield_description_t @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.C.Types.Fields.Mkfield_description_t_@t))
  :named projection_inverse_Pulse.C.Types.Fields.Mkfield_description_t_@t))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(22,12-22,85); use=Pulse.C.Types.Fields.fsti(22,12-22,85)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_036b72f03422dc4aa19e5049f03e791a @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.C.Types.Fields.fsti(22,30-22,82); use=Pulse.C.Types.Fields.fsti(22,30-22,82)
      (iff
       ;; def=Pulse.C.Types.Fields.fsti(22,30-22,46); use=Pulse.C.Types.Fields.fsti(22,30-22,46)
       (= @x1 (BoxBool true))
       ;; def=Pulse.C.Types.Fields.fsti(22,52-22,82); use=Pulse.C.Types.Fields.fsti(22,52-22,82)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Prims.string)
          ;; def=Pulse.C.Types.Fields.fsti(22,64-22,81); use=Pulse.C.Types.Fields.fsti(22,64-22,81)
          (= (ApplyTT @x2 @x3) (BoxBool false)))
         :qid refinement_interpretation_Tm_refine_036b72f03422dc4aa19e5049f03e791a.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_036b72f03422dc4aa19e5049f03e791a @x2)))
    :qid refinement_interpretation_Tm_refine_036b72f03422dc4aa19e5049f03e791a))
  :named refinement_interpretation_Tm_refine_036b72f03422dc4aa19e5049f03e791a))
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
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(22,12-22,85); use=Pulse.C.Types.Fields.fsti(22,12-22,85)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4bf7b7074f7973c969c3671e7e41fecf @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.C.Types.Fields.fsti(22,30-22,82); use=Pulse.C.Types.Fields.fsti(22,30-22,82)
      (iff
       ;; def=Pulse.C.Types.Fields.fsti(22,30-22,46); use=Pulse.C.Types.Fields.fsti(22,30-22,46)
       (= @x1 (BoxBool true))
       ;; def=Pulse.C.Types.Fields.fsti(22,52-22,82); use=Pulse.C.Types.Fields.fsti(22,52-22,82)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 Prims.string)
          ;; def=Pulse.C.Types.Fields.fsti(22,64-22,81); use=Pulse.C.Types.Fields.fsti(22,64-22,81)
          (=
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x2)
             @x3)
            @x4)
           (BoxBool false)))
         :qid refinement_interpretation_Tm_refine_4bf7b7074f7973c969c3671e7e41fecf.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4bf7b7074f7973c969c3671e7e41fecf @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_4bf7b7074f7973c969c3671e7e41fecf))
  :named refinement_interpretation_Tm_refine_4bf7b7074f7973c969c3671e7e41fecf))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,35-24,56); use=Pulse.C.Types.Fields.fsti(24,35-24,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6e5dac50981975167bb3e621090e727d @x2 @x3 @x4))
     (HasTypeFuel
      @u0
      @x1
      (Pulse.C.Types.Base.typedef
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x2)
         @x3)
        @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6e5dac50981975167bb3e621090e727d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_6e5dac50981975167bb3e621090e727d))
  :named refinement_interpretation_Tm_refine_6e5dac50981975167bb3e621090e727d))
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
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,35-24,56); use=Pulse.C.Types.Fields.fsti(24,35-24,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e9ce25a58df773553be635a34a264039 @x2 @x3))
     (HasTypeFuel @u0 @x1 (Pulse.C.Types.Base.typedef (ApplyTT @x2 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e9ce25a58df773553be635a34a264039 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_e9ce25a58df773553be635a34a264039))
  :named refinement_interpretation_Tm_refine_e9ce25a58df773553be635a34a264039))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(22,12-22,85); use=Pulse.C.Types.Fields.fsti(22,12-22,85)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_036b72f03422dc4aa19e5049f03e791a @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_036b72f03422dc4aa19e5049f03e791a @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_036b72f03422dc4aa19e5049f03e791a))
  :named refinement_kinding_Tm_refine_036b72f03422dc4aa19e5049f03e791a))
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
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(22,12-22,85); use=Pulse.C.Types.Fields.fsti(22,12-22,85)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_4bf7b7074f7973c969c3671e7e41fecf @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4bf7b7074f7973c969c3671e7e41fecf @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4bf7b7074f7973c969c3671e7e41fecf))
  :named refinement_kinding_Tm_refine_4bf7b7074f7973c969c3671e7e41fecf))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,35-24,56); use=Pulse.C.Types.Fields.fsti(24,35-24,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_6e5dac50981975167bb3e621090e727d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6e5dac50981975167bb3e621090e727d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6e5dac50981975167bb3e621090e727d))
  :named refinement_kinding_Tm_refine_6e5dac50981975167bb3e621090e727d))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,35-24,56); use=Pulse.C.Types.Fields.fsti(24,35-24,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e9ce25a58df773553be635a34a264039 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e9ce25a58df773553be635a34a264039 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e9ce25a58df773553be635a34a264039))
  :named refinement_kinding_Tm_refine_e9ce25a58df773553be635a34a264039))
; string inversion
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Prims.string) (is-BoxString @x1))
    :pattern ((HasTypeFuel @u0 @x1 Prims.string))
    :qid string_inversion))
  :named string_inversion))
; string typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (forall ((@u0 FString))
   (! (HasType (BoxString @u0) Prims.string) :pattern ((BoxString @u0)) :qid string_typing))
  :named string_typing))
; subterm ordering
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(20,5-20,24); use=Pulse.C.Types.Fields.fsti(20,5-20,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.C.Types.Fields.Mkfield_description_t @x1 @x2 @x3 @x4 @x5)
      (Pulse.C.Types.Fields.field_description_t @x6))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.C.Types.Fields.Mkfield_description_t @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.C.Types.Fields.Mkfield_description_t @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (Pulse.C.Types.Fields.Mkfield_description_t @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (Pulse.C.Types.Fields.Mkfield_description_t @x1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.C.Types.Fields.Mkfield_description_t @x1 @x2 @x3 @x4 @x5)
       (Pulse.C.Types.Fields.field_description_t @x6)))
    :qid subterm_ordering_Pulse.C.Types.Fields.Mkfield_description_t))
  :named subterm_ordering_Pulse.C.Types.Fields.Mkfield_description_t))
; Name-token correspondence
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(21,2-21,8); use=Pulse.C.Types.Fields.fsti(21,2-21,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x0) @x1)
     (Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def @x0 @x1))
    :pattern
     ((ApplyTT
       (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x0)
       @x1))
    :qid token_correspondence_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def))
  :named token_correspondence_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def))
; Name-token correspondence
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(23,2-23,9); use=Pulse.C.Types.Fields.fsti(23,2-23,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT
      (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x0)
      @x1)
     (Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type @x0 @x1))
    :pattern
     ((ApplyTT
       (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x0)
       @x1))
    :qid token_correspondence_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type))
  :named token_correspondence_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type))
; Name-token correspondence
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,2-24,12); use=Pulse.C.Types.Fields.fsti(24,2-24,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT
      (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x0)
      @x1)
     (Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef @x0 @x1))
    :pattern
     ((ApplyTT
       (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x0)
       @x1))
    :qid token_correspondence_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef))
  :named token_correspondence_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef))
; name-token correspondence
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(20,5-20,24); use=Pulse.C.Types.Fields.fsti(20,5-20,24)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Pulse.C.Types.Fields.field_description_t@tok @x0)
     (Pulse.C.Types.Fields.field_description_t @x0))
    :pattern ((ApplyTT Pulse.C.Types.Fields.field_description_t@tok @x0))
    :pattern ((Pulse.C.Types.Fields.field_description_t @x0))
    :qid token_correspondence_Pulse.C.Types.Fields.field_description_t@tok))
  :named token_correspondence_Pulse.C.Types.Fields.field_description_t@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
     (HasType (Prims.op_BarBar @x0 @x1) Prims.bool))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid typing_Prims.op_BarBar))
  :named typing_Prims.op_BarBar))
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
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.typedef; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(31,4-31,11); use=Pulse.C.Types.Base.fsti(31,4-31,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (Tm_type U_zero))
     (HasType (Pulse.C.Types.Base.typedef @x0) (Tm_type U_zero)))
    :pattern ((Pulse.C.Types.Base.typedef @x0))
    :qid typing_Pulse.C.Types.Base.typedef))
  :named typing_Pulse.C.Types.Base.typedef))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(21,2-21,8); use=Pulse.C.Types.Fields.fsti(21,2-21,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Fields.field_description_t @x0)))
     (HasType
      (Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def @x0 @x1)
      Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3))
    :pattern ((Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def @x0 @x1))
    :qid typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def))
  :named typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(22,2-22,10); use=Pulse.C.Types.Fields.fsti(22,2-22,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Fields.field_description_t @x0)))
     (HasType
      (Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty @x0 @x1)
      (Tm_refine_4bf7b7074f7973c969c3671e7e41fecf @x0 @x1)))
    :pattern ((Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty @x0 @x1))
    :qid typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty))
  :named typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(23,2-23,9); use=Pulse.C.Types.Fields.fsti(23,2-23,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Fields.field_description_t @x0)))
     (HasType
      (Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type @x0 @x1)
      Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca))
    :pattern ((Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type @x0 @x1))
    :qid typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type))
  :named typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,2-24,12); use=Pulse.C.Types.Fields.fsti(24,2-24,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Fields.field_description_t @x0)))
     (HasType
      (Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef @x0 @x1)
      (Tm_arrow_141f7b96f219e49c6f942f924fc69088 @x0 @x1)))
    :pattern ((Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef @x0 @x1))
    :qid typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef))
  :named typing_Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Fields.field_t_cons; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(16,4-16,16); use=Pulse.C.Types.Fields.fsti(16,4-16,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (Tm_type U_zero)))
     (HasType (Pulse.C.Types.Fields.field_t_cons @x0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((Pulse.C.Types.Fields.field_t_cons @x0 @x1 @x2))
    :qid typing_Pulse.C.Types.Fields.field_t_cons))
  :named typing_Pulse.C.Types.Fields.field_t_cons))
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
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)









; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid
   (ApplyTT
    __uu__PartialApp
    Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok))
  :named @kick_partial_app_c9aa3bf41060a365e44cc1c118b2dbb5))







(declare-fun Tm_refine_36975ba55ab981e9e8b65e7a97b226c8 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,35-24,56); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_36975ba55ab981e9e8b65e7a97b226c8 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_36975ba55ab981e9e8b65e7a97b226c8 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_36975ba55ab981e9e8b65e7a97b226c8))
  :named refinement_kinding_Tm_refine_36975ba55ab981e9e8b65e7a97b226c8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,35-24,56); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_36975ba55ab981e9e8b65e7a97b226c8 @x2 @x3 @x4 @x5 @x6))
     (HasTypeFuel
      @u0
      @x1
      (Pulse.C.Types.Base.typedef
       (let ((@lb7 (Prims.op_Equality Prims.string @x6 @x5)))
        (ite
         (= @lb7 (BoxBool true))
         @x2
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
           @x4)
          @x5))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_36975ba55ab981e9e8b65e7a97b226c8 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_36975ba55ab981e9e8b65e7a97b226c8))
  :named refinement_interpretation_Tm_refine_36975ba55ab981e9e8b65e7a97b226c8))
; haseq for Tm_refine_36975ba55ab981e9e8b65e7a97b226c8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,35-24,56); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_36975ba55ab981e9e8b65e7a97b226c8 @x0 @x1 @x2 @x3 @x4)))
     (Valid
      (Prims.hasEq
       U_zero
       (Pulse.C.Types.Base.typedef
        (let ((@lb5 (Prims.op_Equality Prims.string @x4 @x3)))
         (ite
          (= @lb5 (BoxBool true))
          @x0
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
            @x2)
           @x3)))))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_36975ba55ab981e9e8b65e7a97b226c8 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_36975ba55ab981e9e8b65e7a97b226c8))
  :named haseqTm_refine_36975ba55ab981e9e8b65e7a97b226c8))

; s: string   -> Pure     (typedef (match n = s with           | true -> ft           | _ -> fd.fd_type s))
(declare-fun Tm_arrow_e5cf8bf4b15054da24d476713822598c (Term Term Term Term) Term)
; kinding_Tm_arrow_e5cf8bf4b15054da24d476713822598c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,19-24,56); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_e5cf8bf4b15054da24d476713822598c @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_e5cf8bf4b15054da24d476713822598c @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_e5cf8bf4b15054da24d476713822598c))
  :named kinding_Tm_arrow_e5cf8bf4b15054da24d476713822598c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,19-24,56); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e5cf8bf4b15054da24d476713822598c @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e5cf8bf4b15054da24d476713822598c @x2 @x3 @x4 @x5)))
    :qid Pulse.C.Types.Fields_pre_typing_Tm_arrow_e5cf8bf4b15054da24d476713822598c))
  :named Pulse.C.Types.Fields_pre_typing_Tm_arrow_e5cf8bf4b15054da24d476713822598c))
; interpretation_Tm_arrow_e5cf8bf4b15054da24d476713822598c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,19-24,56); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e5cf8bf4b15054da24d476713822598c @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.C.Types.Fields.fsti(24,19-24,56); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
      (forall ((@x5 Term))
       (! (implies
         (and
          ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
          (or
           (BoxBool_proj_0 (Prims.op_Equality Prims.string @x1 @x5))
           (BoxBool_proj_0
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x2)
              @x3)
             @x5)))
          (HasType @x5 Prims.string))
         (HasType (ApplyTT @x0 @x5) (Tm_refine_36975ba55ab981e9e8b65e7a97b226c8 @x4 @x2 @x3 @x5 @x1)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.C.Types.Fields_interpretation_Tm_arrow_e5cf8bf4b15054da24d476713822598c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e5cf8bf4b15054da24d476713822598c @x1 @x2 @x3 @x4)))
    :qid Pulse.C.Types.Fields_interpretation_Tm_arrow_e5cf8bf4b15054da24d476713822598c))
  :named Pulse.C.Types.Fields_interpretation_Tm_arrow_e5cf8bf4b15054da24d476713822598c))


(declare-fun Tm_abs_846d321ad0b12f18f0647327f6233218 (Term Term Term) Term)
; typing_Tm_abs_846d321ad0b12f18f0647327f6233218
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(47,24-47,46); use=Pulse.C.Types.Fields.fsti(47,24-47,46)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_846d321ad0b12f18f0647327f6233218 @x0 @x1 @x2)
     Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3)
    :pattern ((Tm_abs_846d321ad0b12f18f0647327f6233218 @x0 @x1 @x2))
    :qid typing_Tm_abs_846d321ad0b12f18f0647327f6233218))
  :named typing_Tm_abs_846d321ad0b12f18f0647327f6233218))
; interpretation_Tm_abs_846d321ad0b12f18f0647327f6233218
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(47,24-47,46); use=Pulse.C.Types.Fields.fsti(47,24-47,46)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_846d321ad0b12f18f0647327f6233218 @x1 @x2 @x3) @x0)
     (Prims.op_BarBar
      (Prims.op_Equality Prims.string @x1 @x0)
      (ApplyTT
       (ApplyTT
        (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x2)
        @x3)
       @x0)))
    :pattern ((ApplyTT (Tm_abs_846d321ad0b12f18f0647327f6233218 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_846d321ad0b12f18f0647327f6233218))
  :named interpretation_Tm_abs_846d321ad0b12f18f0647327f6233218))


(declare-fun Tm_abs_65c40dc10ce51a030089c8301fce5044 (Term Term Term Term) Term)
; typing_Tm_abs_65c40dc10ce51a030089c8301fce5044
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(49,25-49,61); use=Pulse.C.Types.Fields.fsti(49,25-49,61)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_65c40dc10ce51a030089c8301fce5044 @x0 @x1 @x2 @x3)
     Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca)
    :pattern ((Tm_abs_65c40dc10ce51a030089c8301fce5044 @x0 @x1 @x2 @x3))
    :qid typing_Tm_abs_65c40dc10ce51a030089c8301fce5044))
  :named typing_Tm_abs_65c40dc10ce51a030089c8301fce5044))
; interpretation_Tm_abs_65c40dc10ce51a030089c8301fce5044
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(49,25-49,61); use=Pulse.C.Types.Fields.fsti(49,25-49,61)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_65c40dc10ce51a030089c8301fce5044 @x1 @x2 @x3 @x4) @x0)
     (let ((@lb5 (Prims.op_Equality Prims.string @x4 @x0)))
      (ite
       (= @lb5 (BoxBool true))
       @x1
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x2)
         @x3)
        @x0))))
    :pattern ((ApplyTT (Tm_abs_65c40dc10ce51a030089c8301fce5044 @x1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_65c40dc10ce51a030089c8301fce5044))
  :named interpretation_Tm_abs_65c40dc10ce51a030089c8301fce5044))

(declare-fun Tm_abs_b81bb429c48a94deed4cb505cd5138f8 (Term Term Term Term) Term)
; tot_fun_Tm_abs_b81bb429c48a94deed4cb505cd5138f8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(50,28-50,66); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (IsTotFun (Tm_abs_b81bb429c48a94deed4cb505cd5138f8 @x0 @x1 @x2 @x3))
    :pattern ((Tm_abs_b81bb429c48a94deed4cb505cd5138f8 @x0 @x1 @x2 @x3))
    :qid tot_fun_Tm_abs_b81bb429c48a94deed4cb505cd5138f8))
  :named tot_fun_Tm_abs_b81bb429c48a94deed4cb505cd5138f8))
; interpretation_Tm_abs_b81bb429c48a94deed4cb505cd5138f8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(50,28-50,66); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_b81bb429c48a94deed4cb505cd5138f8 @x1 @x2 @x3 @x4) @x0)
     (let ((@lb5 (Prims.op_Equality Prims.string @x4 @x0)))
      (ite
       (= @lb5 (BoxBool true))
       @x1
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x2)
         @x3)
        @x0))))
    :pattern ((ApplyTT (Tm_abs_b81bb429c48a94deed4cb505cd5138f8 @x1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_b81bb429c48a94deed4cb505cd5138f8))
  :named interpretation_Tm_abs_b81bb429c48a94deed4cb505cd5138f8))










; Encoding query formula : forall (fname: Type0)
;   (ft: Type0)
;   (fc: Type0)
;   (n: Prims.string)
;   (t: Pulse.C.Types.Base.typedef ft)
;   (fd: Pulse.C.Types.Fields.field_description_t fc).
;   (* - Could not prove post-condition *)
;   ~(forall (s: Prims.string). (n = s || fd.fd_def s) == false) /\
;   (forall (any_result: Prims.bool).
;       false == any_result ==>
;       (forall (n': Prims.string).
;           (* - Could not prove post-condition *)
;           forall (p:
;             Prims.pure_post (Pulse.C.Types.Base.typedef (match n = n' with
;                     | true -> ft
;                     | _ -> fd.fd_type n'))).
;             n = n' || fd.fd_def n' /\
;             (forall (pure_result:
;                 Pulse.C.Types.Base.typedef (match n = n' with
;                     | true -> ft
;                     | _ -> fd.fd_type n')).
;                 p pure_result) ==>
;             (forall (k:
;                 Prims.pure_post (Pulse.C.Types.Base.typedef (match n = n' with
;                         | true -> ft
;                         | _ -> fd.fd_type n'))).
;                 (forall (x:
;                     Pulse.C.Types.Base.typedef (match n = n' with
;                         | true -> ft
;                         | _ -> fd.fd_type n')).
;                     {:pattern Prims.guard_free (k x)}
;                     (x ==
;                       (match n = n' with
;                         | true -> t
;                         | _ -> fd.fd_typedef n') ==>
;                       (forall (return_val:
;                           Pulse.C.Types.Base.typedef (match n = n' with
;                               | true -> ft
;                               | _ -> fd.fd_type n')).
;                           return_val == x ==> p return_val)) ==>
;                     k x) ==>
;                 (n = n' == true ==>
;                   ft ==
;                   (match n = n' with
;                     | true -> ft
;                     | _ -> fd.fd_type n') /\
;                   (forall (any_result: Pulse.C.Types.Base.typedef ft). k any_result)) /\
;                 (~(n = n' = true) ==>
;                   (forall (b: Prims.bool).
;                       n = n' == b ==>
;                       fd.fd_def n' /\
;                       (forall (pure_result: Pulse.C.Types.Base.typedef (fd.fd_type n')).
;                           fd.fd_typedef n' == pure_result ==>
;                           fd.fd_type n' ==
;                           (match n = n' with
;                             | true -> ft
;                             | _ -> fd.fd_type n') /\
;                           (forall (return_val:
;                               Pulse.C.Types.Base.typedef (match n = n' with
;                                   | true -> ft
;                                   | _ -> fd.fd_type n')).
;                               return_val == fd.fd_typedef n' ==> k return_val)))))) /\
;       (forall (any_result:
;           (s: Prims.string
;               -> Prims.Pure
;                 (Pulse.C.Types.Base.typedef (match n = s with
;                       | true -> ft
;                       | _ -> fd.fd_type s)))).
;           (fun n' ->
;               (match n = n' with
;                 | true -> t
;                 | _ -> fd.fd_typedef n')
;               <:
;               Pulse.C.Types.Base.typedef (match n = n' with
;                   | true -> ft
;                   | _ -> fd.fd_type n')) ==
;           any_result ==>
;           (forall (any_result:
;               Pulse.C.Types.Fields.field_description_t (Pulse.C.Types.Fields.field_t_cons fname
;                     ft
;                     fc)).
;               Pulse.C.Types.Fields.Mkfield_description_t (fun n' -> n = n' || fd.fd_def n')
;                 false
;                 (fun n' ->
;                     (match n = n' with
;                       | true -> ft
;                       | _ -> fd.fd_type n')
;                     <:
;                     Type0)
;                 (fun n' ->
;                     (match n = n' with
;                       | true -> t
;                       | _ -> fd.fd_typedef n')
;                     <:
;                     Pulse.C.Types.Base.typedef (match n = n' with
;                         | true -> ft
;                         | _ -> fd.fd_type n')) ==
;               any_result ==>
;               (Pulse.C.Types.Fields.Mkfield_description_t (fun n' -> n = n' || fd.fd_def n')
;                   false
;                   (fun n' ->
;                       (match n = n' with
;                         | true -> ft
;                         | _ -> fd.fd_type n')
;                       <:
;                       Type0)
;                   (fun n' ->
;                       (match n = n' with
;                         | true -> t
;                         | _ -> fd.fd_typedef n')
;                       <:
;                       Pulse.C.Types.Base.typedef (match n = n' with
;                           | true -> ft
;                           | _ -> fd.fd_type n')))
;                 .fd_empty ==
;               false)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let field_description_cons0’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_type U_zero))
       (HasType @x3 Prims.string)
       (HasType @x4 (Pulse.C.Types.Base.typedef @x1))
       (HasType @x5 (Pulse.C.Types.Fields.field_description_t @x2)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(22,52-22,82); use=Pulse.C.Types.Fields.fsti(48,15-48,20)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(22,52-22,82); use=Pulse.C.Types.Fields.fsti(48,15-48,20)
        (not
         ;; def=Pulse.C.Types.Fields.fsti(22,52-22,82); use=Pulse.C.Types.Fields.fsti(48,15-48,20)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.string)
            ;; def=Pulse.C.Types.Fields.fsti(22,64-22,81); use=Pulse.C.Types.Fields.fsti(48,15-48,20)
            (=
             (Prims.op_BarBar
              (Prims.op_Equality Prims.string @x3 @x6)
              (ApplyTT
               (ApplyTT
                (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x2)
                @x5)
               @x6))
             (BoxBool false)))
           :qid @query.1))))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.bool)
           ;; def=Pulse.C.Types.Fields.fsti(22,2-48,20); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
           (= (BoxBool false) @x6))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
          (and
           ;; def=Pulse.C.Types.Fields.fsti(47,4-50,68); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
           (forall ((@x7 Term))
            (! (implies
              (HasType @x7 Prims.string)
              ;; def=Prims.fst(373,4-373,44); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType
                   @x8
                   (Prims.pure_post
                    U_zero
                    (Pulse.C.Types.Base.typedef
                     (let ((@lb9 (Prims.op_Equality Prims.string @x3 @x7)))
                      (ite
                       (= @lb9 (BoxBool true))
                       @x1
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                          @x2)
                         @x5)
                        @x7))))))
                  ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                  (or
                   (BoxBool_proj_0 (Prims.op_Equality Prims.string @x3 @x7))
                   (BoxBool_proj_0
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                       @x2)
                      @x5)
                     @x7)))
                  ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                  (forall ((@x9 Term))
                   (! (implies
                     (or
                      label_2
                      (HasType
                       @x9
                       (Pulse.C.Types.Base.typedef
                        (let ((@lb10 (Prims.op_Equality Prims.string @x3 @x7)))
                         (ite
                          (= @lb10 (BoxBool true))
                          @x1
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                             @x2)
                            @x5)
                           @x7))))))
                     ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                      (ApplyTT @x8 @x9)))
                    :pattern
                     (;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                       (ApplyTT @x8 @x9)))
                    :qid @query.5)))
                 ;; def=Prims.fst(368,4-368,99); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                 (forall ((@x9 Term))
                  (! (implies
                    (and
                     (HasType
                      @x9
                      (Prims.pure_post
                       U_zero
                       (Pulse.C.Types.Base.typedef
                        (let ((@lb10 (Prims.op_Equality Prims.string @x3 @x7)))
                         (ite
                          (= @lb10 (BoxBool true))
                          @x1
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                             @x2)
                            @x5)
                           @x7))))))
                     ;; def=Prims.fst(368,4-368,99); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                     (forall ((@x10 Term))
                      (! (implies
                        (implies
                         ;; def=Pulse.C.Types.Fields.fsti(24,35-50,66); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                         (=
                          @x10
                          (let ((@lb11 (Prims.op_Equality Prims.string @x3 @x7)))
                           (ite
                            (= @lb11 (BoxBool true))
                            @x4
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                               @x2)
                              @x5)
                             @x7))))
                         ;; def=Prims.fst(322,2-322,58); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
                         (forall ((@x11 Term))
                          (! (implies
                            (and
                             (HasType
                              @x11
                              (Pulse.C.Types.Base.typedef
                               (let ((@lb12 (Prims.op_Equality Prims.string @x3 @x7)))
                                (ite
                                 (= @lb12 (BoxBool true))
                                 @x1
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                    @x2)
                                   @x5)
                                  @x7)))))
                             ;; def=Prims.fst(322,26-322,41); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
                             (= @x11 @x10))
                            ;; def=Prims.fst(322,46-322,58); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
                            (Valid
                             ;; def=Prims.fst(322,46-322,58); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
                             (ApplyTT @x8 @x11)))
                           :qid @query.8)))
                        ;; def=Prims.fst(368,86-368,89); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                        (Valid
                         ;; def=Prims.fst(368,86-368,89); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                         (ApplyTT @x9 @x10)))
                       :weight 0
                       :pattern ((ApplyTT @x9 @x10))
                       :qid @query.7)))
                    ;; def=Prims.fst(355,2-355,39); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                    (and
                     (implies
                      ;; def=Pulse.C.Types.Fields.fsti(50,31-50,37); use=Pulse.C.Types.Fields.fsti(50,31-50,37)
                      (= (Prims.op_Equality Prims.string @x3 @x7) (BoxBool true))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                      (and
                       ;; def=Pulse.C.Types.Fields.fsti(44,19-49,61); use=Pulse.C.Types.Fields.fsti(50,43-50,44)
                       (or
                        label_3
                        ;; def=Pulse.C.Types.Fields.fsti(44,19-49,61); use=Pulse.C.Types.Fields.fsti(50,43-50,44)
                        (=
                         @x1
                         (let ((@lb10 (Prims.op_Equality Prims.string @x3 @x7)))
                          (ite
                           (= @lb10 (BoxBool true))
                           @x1
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                              @x2)
                             @x5)
                            @x7)))))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                       (forall ((@x10 Term))
                        (! (implies
                          (HasType @x10 (Pulse.C.Types.Base.typedef @x1))
                          ;; def=Prims.fst(419,90-419,102); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                          (Valid
                           ;; def=Prims.fst(419,90-419,102); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                           (ApplyTT @x9 @x10)))
                         :qid @query.9))))
                     (implies
                      ;; def=Prims.fst(355,19-355,21); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                      (not
                       ;; def=Pulse.C.Types.Fields.fsti(50,31-50,37); use=Pulse.C.Types.Fields.fsti(50,31-50,37)
                       (= (Prims.op_Equality Prims.string @x3 @x7) (BoxBool true)))
                      ;; def=Prims.fst(381,28-381,49); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                      (forall ((@x10 Term))
                       (! (implies
                         (and
                          (HasType @x10 Prims.bool)
                          ;; def=Pulse.C.Types.Fields.fsti(50,31-50,66); use=Pulse.C.Types.Fields.fsti(50,31-50,66)
                          (= (Prims.op_Equality Prims.string @x3 @x7) @x10))
                         ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Fields.fsti(50,53-50,63)
                         (and
                          ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Fields.fsti(50,53-50,63)
                          (or
                           label_4
                           ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Fields.fsti(50,53-50,63)
                           (BoxBool_proj_0
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                               @x2)
                              @x5)
                             @x7)))
                          ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Fields.fsti(50,53-50,63)
                          (forall ((@x11 Term))
                           (! (implies
                             (and
                              (HasType
                               @x11
                               (Pulse.C.Types.Base.typedef
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                   @x2)
                                  @x5)
                                 @x7)))
                              ;; def=Pulse.C.Types.Fields.fsti(24,35-50,66); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                              (=
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                  @x2)
                                 @x5)
                                @x7)
                               @x11))
                             ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                             (and
                              ;; def=Pulse.C.Types.Fields.fsti(24,44-49,61); use=Pulse.C.Types.Fields.fsti(50,50-50,66)
                              (or
                               label_5
                               ;; def=Pulse.C.Types.Fields.fsti(24,44-49,61); use=Pulse.C.Types.Fields.fsti(50,50-50,66)
                               (=
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                   @x2)
                                  @x5)
                                 @x7)
                                (let ((@lb12 (Prims.op_Equality Prims.string @x3 @x7)))
                                 (ite
                                  (= @lb12 (BoxBool true))
                                  @x1
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                     @x2)
                                    @x5)
                                   @x7)))))
                              ;; def=Prims.fst(322,2-322,58); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                              (forall ((@x12 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x12
                                   (Pulse.C.Types.Base.typedef
                                    (let ((@lb13 (Prims.op_Equality Prims.string @x3 @x7)))
                                     (ite
                                      (= @lb13 (BoxBool true))
                                      @x1
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                         @x2)
                                        @x5)
                                       @x7)))))
                                  ;; def=Prims.fst(322,26-322,41); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                                  (=
                                   @x12
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                      @x2)
                                     @x5)
                                    @x7)))
                                 ;; def=Prims.fst(322,46-322,58); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                                 (Valid
                                  ;; def=Prims.fst(322,46-322,58); use=Pulse.C.Types.Fields.fsti(50,28-50,66)
                                  (ApplyTT @x9 @x12)))
                                :qid @query.12))))
                            :qid @query.11))))
                        :qid @query.10)))))
                   :qid @query.6)))
                :qid @query.4)))
             :qid @query.3))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 (Tm_arrow_e5cf8bf4b15054da24d476713822598c @x3 @x2 @x5 @x1))
               ;; def=Pulse.C.Types.Fields.fsti(24,2-50,66); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
               (= (Tm_abs_b81bb429c48a94deed4cb505cd5138f8 @x4 @x2 @x5 @x3) @x7))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType
                   @x8
                   (Pulse.C.Types.Fields.field_description_t
                    (Pulse.C.Types.Fields.field_t_cons @x0 @x1 @x2)))
                  ;; def=Pulse.C.Types.Fields.fsti(45,6-50,68); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
                  (=
                   (Pulse.C.Types.Fields.Mkfield_description_t
                    (Pulse.C.Types.Fields.field_t_cons @x0 @x1 @x2)
                    (Tm_abs_846d321ad0b12f18f0647327f6233218 @x3 @x2 @x5)
                    (BoxBool false)
                    (Tm_abs_65c40dc10ce51a030089c8301fce5044 @x1 @x2 @x5 @x3)
                    (Tm_abs_b81bb429c48a94deed4cb505cd5138f8 @x4 @x2 @x5 @x3))
                   @x8))
                 ;; def=Pulse.C.Types.Fields.fsti(29,31-29,51); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
                 (or
                  label_6
                  ;; def=Pulse.C.Types.Fields.fsti(29,31-29,51); use=Pulse.C.Types.Fields.fsti(47,4-50,68)
                  (=
                   (Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty
                    (Pulse.C.Types.Fields.field_t_cons @x0 @x1 @x2)
                    (Pulse.C.Types.Fields.Mkfield_description_t
                     (Pulse.C.Types.Fields.field_t_cons @x0 @x1 @x2)
                     (Tm_abs_846d321ad0b12f18f0647327f6233218 @x3 @x2 @x5)
                     (BoxBool false)
                     (Tm_abs_65c40dc10ce51a030089c8301fce5044 @x1 @x2 @x5 @x3)
                     (Tm_abs_b81bb429c48a94deed4cb505cd5138f8 @x4 @x2 @x5 @x3)))
                   (BoxBool false))))
                :qid @query.14)))
             :qid @query.13))))
         :qid @query.2))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Fields.field_description_cons0, 1)
; STATUS: unsat
