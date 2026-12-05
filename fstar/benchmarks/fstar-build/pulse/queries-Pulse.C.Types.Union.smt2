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
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_not (Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.string () Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.C.Types.Base.fractionable (Term Term Term) Term)
(declare-fun Pulse.C.Types.Base.typedef (Term) Term)
(declare-fun Pulse.C.Types.Base.unknown (Term Term) Term)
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
(declare-fun Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type (Term Term) Term)
(declare-fun Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok () Term)
(declare-fun Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef (Term Term) Term)
(declare-fun Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok () Term)
; Constructor
(declare-fun Pulse.C.Types.Fields.field_description_t (Term) Term)
; token
(declare-fun Pulse.C.Types.Fields.field_description_t@tok () Term)
(declare-fun Pulse.C.Types.Fields.field_t (Term Term) Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
; projectee: field_description_t t -> _: Prims.string -> Prims.GTot Prims.bool
(declare-fun Tm_arrow_118b3edc17bb976f3e83db00f17debeb () Term)
; s: Prims.string -> Prims.Pure (Pulse.C.Types.Base.typedef (projectee.fd_type s))
(declare-fun Tm_arrow_141f7b96f219e49c6f942f924fc69088 (Term Term) Term)
; s: Prims.string -> Type0
(declare-fun Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; projectee: field_description_t t -> s: Prims.string   -> Prims.Pure (Pulse.C.Types.Base.typedef (projectee.fd_type s))
(declare-fun Tm_arrow_b569f78d969b941a20b001e2c3a2241f () Term)
; s: Prims.string -> Prims.Pure (Pulse.C.Types.Base.typedef (fd_type s))
(declare-fun Tm_arrow_cc77cf6f347bd6e4b731dbf0455ca094 (Term Term) Term)
; projectee: field_description_t t -> _: Prims.string -> Type0
(declare-fun Tm_arrow_d7483bd81a8bcb3dc9a338cab2482f45 () Term)
; _: Prims.string -> Prims.GTot Prims.bool
(declare-fun Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3 () Term)
(declare-fun Tm_refine_036b72f03422dc4aa19e5049f03e791a (Term) Term)
(declare-fun Tm_refine_1a60a361e61885d5042d1e902f40252d (Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_6e5dac50981975167bb3e621090e727d (Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_e9ce25a58df773553be635a34a264039 (Term Term) Term)
(declare-fun Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 (Term Term) Term)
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
  (= (Term_constr_id __@x0) 118)
  (=
   __@x0
   (Pulse.C.Types.Fields.Mkfield_description_t
    (Pulse.C.Types.Fields.Mkfield_description_t_@t __@x0)
    (Pulse.C.Types.Fields.Mkfield_description_t_@fd_def __@x0)
    (Pulse.C.Types.Fields.Mkfield_description_t_@fd_empty __@x0)
    (Pulse.C.Types.Fields.Mkfield_description_t_@fd_type __@x0)
    (Pulse.C.Types.Fields.Mkfield_description_t_@fd_typedef __@x0)))))
; kick_partial_app
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_cons0; Namespace Pulse.C.Types.Fields
(assert
 (! (Valid
   (ApplyTT
    __uu__PartialApp
    Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok))
  :named @kick_partial_app_c9aa3bf41060a365e44cc1c118b2dbb5))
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
   (! (= 118 (Term_constr_id (Pulse.C.Types.Fields.Mkfield_description_t @x0 @x1 @x2 @x3 @x4)))
    :pattern ((Pulse.C.Types.Fields.Mkfield_description_t @x0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_Pulse.C.Types.Fields.Mkfield_description_t))
  :named constructor_distinct_Pulse.C.Types.Fields.Mkfield_description_t))
; Constructor distinct
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(20,5-20,24); use=Pulse.C.Types.Fields.fsti(20,5-20,24)
  (forall ((@x0 Term))
   (! (= 103 (Term_constr_id (Pulse.C.Types.Fields.field_description_t @x0)))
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.l_not
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (= (Prims.l_not @x0) (Prims.l_imp @x0 Prims.l_False))
    :pattern ((Prims.l_not @x0))
    :qid equation_Prims.l_not))
  :named equation_Prims.l_not))
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for Pulse.C.Types.Fields.field_t
;;; Fact-ids: Name Pulse.C.Types.Fields.field_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(32,4-32,11); use=Pulse.C.Types.Fields.fsti(32,4-32,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.C.Types.Fields.field_t @x0 @x1) (Tm_refine_1a60a361e61885d5042d1e902f40252d @x0 @x1))
    :pattern ((Pulse.C.Types.Fields.field_t @x0 @x1))
    :qid equation_Pulse.C.Types.Fields.field_t))
  :named equation_Pulse.C.Types.Fields.field_t))
; False interpretation
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (iff false (Valid Prims.l_False)) :named false_interp))
; fresh token
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! (= 104 (Term_constr_id Pulse.C.Types.Fields.field_description_t@tok))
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
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named function_token_typing_Prims.l_False))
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
; haseq for Tm_refine_1a60a361e61885d5042d1e902f40252d
;;; Fact-ids: Name Pulse.C.Types.Fields.field_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(32,67-32,94); use=Pulse.C.Types.Fields.fsti(32,67-32,94)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1a60a361e61885d5042d1e902f40252d @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.string)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1a60a361e61885d5042d1e902f40252d @x0 @x1))))
    :qid haseqTm_refine_1a60a361e61885d5042d1e902f40252d))
  :named haseqTm_refine_1a60a361e61885d5042d1e902f40252d))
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
; haseq for Tm_refine_ffc00121b6541d95c2aa627eb583ffd5
;;; Fact-ids: Name Pulse.C.Types.Base.unknown; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(57,14-57,15); use=Pulse.C.Types.Base.fsti(57,48-57,49)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1)))
     (Valid (Prims.hasEq U_zero @x0)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1))))
    :qid haseqTm_refine_ffc00121b6541d95c2aa627eb583ffd5))
  :named haseqTm_refine_ffc00121b6541d95c2aa627eb583ffd5))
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
; kinding_Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! (HasType Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3 (Tm_type U_zero))
  :named kinding_Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; not interpretation
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! (forall ((@x0 Term))
   (! (iff (not (Valid @x0)) (Valid (Prims.l_not @x0)))
    :pattern ((Prims.l_not @x0))
    :qid l_not-interp))
  :named l_not-interp))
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
;;; Fact-ids: Name Pulse.C.Types.Fields.field_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(32,67-32,94); use=Pulse.C.Types.Fields.fsti(32,67-32,94)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1a60a361e61885d5042d1e902f40252d @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.string)
      ;; def=Pulse.C.Types.Fields.fsti(32,80-32,91); use=Pulse.C.Types.Fields.fsti(32,80-32,91)
      (BoxBool_proj_0
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x2)
         @x3)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1a60a361e61885d5042d1e902f40252d @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_1a60a361e61885d5042d1e902f40252d))
  :named refinement_interpretation_Tm_refine_1a60a361e61885d5042d1e902f40252d))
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
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.Base.unknown; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(57,14-57,15); use=Pulse.C.Types.Base.fsti(57,48-57,49)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Base.fsti(59,21-59,38)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Base.fsti(59,21-59,38)
       (Pulse.C.Types.Base.fractionable @x2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ffc00121b6541d95c2aa627eb583ffd5))
  :named refinement_interpretation_Tm_refine_ffc00121b6541d95c2aa627eb583ffd5))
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
;;; Fact-ids: Name Pulse.C.Types.Fields.field_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(32,67-32,94); use=Pulse.C.Types.Fields.fsti(32,67-32,94)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_1a60a361e61885d5042d1e902f40252d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1a60a361e61885d5042d1e902f40252d @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1a60a361e61885d5042d1e902f40252d))
  :named refinement_kinding_Tm_refine_1a60a361e61885d5042d1e902f40252d))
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
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_t; Namespace Pulse.C.Types.Fields; Name Pulse.C.Types.Fields.Mkfield_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,35-24,56); use=Pulse.C.Types.Fields.fsti(24,35-24,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e9ce25a58df773553be635a34a264039 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e9ce25a58df773553be635a34a264039 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e9ce25a58df773553be635a34a264039))
  :named refinement_kinding_Tm_refine_e9ce25a58df773553be635a34a264039))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Base.unknown; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(57,14-57,15); use=Pulse.C.Types.Base.fsti(57,48-57,49)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ffc00121b6541d95c2aa627eb583ffd5))
  :named refinement_kinding_Tm_refine_ffc00121b6541d95c2aa627eb583ffd5))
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
;;; Fact-ids: Name Prims.hasEq; Namespace Prims
(assert
 (! ;; def=Prims.fst(86,5-86,10); use=Prims.fst(86,5-86,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Prims.hasEq @u0 @x1) Prims.prop))
    :pattern ((Prims.hasEq @u0 @x1))
    :qid typing_Prims.hasEq))
  :named typing_Prims.hasEq))
; free var typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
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
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.l_not @x0) Prims.prop))
    :pattern ((Prims.l_not @x0))
    :qid typing_Prims.l_not))
  :named typing_Prims.l_not))
; free var typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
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
;;; Fact-ids: Name Pulse.C.Types.Base.fractionable; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(36,4-36,16); use=Pulse.C.Types.Base.fsti(36,4-36,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
      (HasType @x2 @x0))
     (HasType (Pulse.C.Types.Base.fractionable @x0 @x1 @x2) Prims.prop))
    :pattern ((Pulse.C.Types.Base.fractionable @x0 @x1 @x2))
    :qid typing_Pulse.C.Types.Base.fractionable))
  :named typing_Pulse.C.Types.Base.fractionable))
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
;;; Fact-ids: Name Pulse.C.Types.Base.unknown; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(57,4-57,11); use=Pulse.C.Types.Base.fsti(57,4-57,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.C.Types.Base.typedef @x0)))
     (HasType
      (Pulse.C.Types.Base.unknown @x0 @x1)
      (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1)))
    :pattern ((Pulse.C.Types.Base.unknown @x0 @x1))
    :qid typing_Pulse.C.Types.Base.unknown))
  :named typing_Pulse.C.Types.Base.unknown))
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
;;; Fact-ids: Name Pulse.C.Types.Fields.field_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(32,4-32,11); use=Pulse.C.Types.Fields.fsti(32,4-32,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Fields.field_description_t @x0)))
     (HasType (Pulse.C.Types.Fields.field_t @x0 @x1) Prims.eqtype))
    :pattern ((Pulse.C.Types.Fields.field_t @x0 @x1))
    :qid typing_Pulse.C.Types.Fields.field_t))
  :named typing_Pulse.C.Types.Fields.field_t))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
















; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (field: Pulse.C.Types.Fields.field_t fields)
;   (v: fields.fd_type field).
;   fields.fd_def field /\
;   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;       fields.fd_typedef field == pure_result ==>
;       (forall (ghost_result: fields.fd_type field).
;           Pulse.C.Types.Base.fractionable (fields.fd_typedef field) ghost_result ==>
;           Pulse.C.Types.Base.unknown (fields.fd_typedef field) == ghost_result ==>
;           (forall (any_result: Prims.prop).
;               v == Pulse.C.Types.Base.unknown (fields.fd_typedef field) == any_result ==>
;               (forall (any_result: Prims.prop).
;                   ~(v == Pulse.C.Types.Base.unknown (fields.fd_typedef field)) == any_result ==>
;                   fields.fd_def field))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Union.union_get_field_same’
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
   ;; def=Pulse.C.Types.Union.fsti(57,0-74,4); use=Pulse.C.Types.Union.fsti(57,0-74,4)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType
        @x5
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
          @x3)
         @x4)))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(65,37-65,47)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(65,37-65,47)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(65,37-65,47)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
           @x3)
          @x4)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(65,37-65,47)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType
            @x6
            (Pulse.C.Types.Base.typedef
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
               @x3)
              @x4)))
           ;; def=Pulse.C.Types.Base.fsti(57,25-57,27); use=Pulse.C.Types.Union.fsti(58,7-74,4)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
              @x3)
             @x4)
            @x6))
          ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Union.fsti(65,21-65,28)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType
               @x7
               (ApplyTT
                (ApplyTT
                 (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                 @x3)
                @x4))
              ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Union.fsti(65,21-65,28)
              (Valid
               ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Union.fsti(65,21-65,28)
               (Pulse.C.Types.Base.fractionable
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                  @x3)
                 @x4)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                   @x1)
                  @x3)
                 @x4)
                @x7))
              ;; def=Prims.fst(160,48-160,49); use=Pulse.C.Types.Union.fsti(58,7-74,4)
              (=
               (Pulse.C.Types.Base.unknown
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                  @x3)
                 @x4)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                   @x1)
                  @x3)
                 @x4))
               @x7))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(58,7-74,4)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (HasType @x8 Prims.prop)
                 ;; def=Prims.fst(194,12-194,13); use=Pulse.C.Types.Union.fsti(58,7-74,4)
                 (=
                  (Prims.eq2
                   U_zero
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                      @x1)
                     @x3)
                    @x4)
                   @x5
                   (Pulse.C.Types.Base.unknown
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                       @x1)
                      @x3)
                     @x4)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                       @x1)
                      @x3)
                     @x4)))
                  @x8))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(58,7-74,4)
                (forall ((@x9 Term))
                 (! (implies
                   (and
                    (HasType @x9 Prims.prop)
                    ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.C.Types.Union.fsti(58,7-74,4)
                    (=
                     (Prims.l_not
                      (Prims.eq2
                       U_zero
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                          @x1)
                         @x3)
                        @x4)
                       @x5
                       (Pulse.C.Types.Base.unknown
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                           @x1)
                          @x3)
                         @x4)
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                           @x1)
                          @x3)
                         @x4))))
                     @x9))
                   ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(66,11-70,3)
                   (or
                    label_2
                    ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(66,11-70,3)
                    (BoxBool_proj_0
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                        @x1)
                       @x3)
                      @x4))))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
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

; QUERY ID: (Pulse.C.Types.Union.union_get_field_same, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.Pervasives.Native.None (Universe Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.None_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.None_@a (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.Some (Universe Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@v (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.option (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.Native.option@tok (Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
(declare-fun Pulse.C.Types.Union.union_get_case (Term Term Term Term Term) Term)
(declare-fun Pulse.C.Types.Union.union_t0 (Term Term Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.None ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 108)
  (=
   __@x0
   (FStar.Pervasives.Native.None
    (FStar.Pervasives.Native.None_@0 __@x0)
    (FStar.Pervasives.Native.None_@a __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Some ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 113)
  (=
   __@x0
   (FStar.Pervasives.Native.Some
    (FStar.Pervasives.Native.Some_@0 __@x0)
    (FStar.Pervasives.Native.Some_@a __@x0)
    (FStar.Pervasives.Native.Some_@v __@x0)))))
; Assumption: FStar.Pervasives.Native.option__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.option__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (Valid (Prims.hasEq @u0 @x1)))
       (Valid (Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1)))
      :qid assumption_FStar.Pervasives.Native.option__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.option__uu___haseq))
  :named assumption_FStar.Pervasives.Native.option__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 108 (Term_constr_id (FStar.Pervasives.Native.None @u0 @x1)))
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid constructor_distinct_FStar.Pervasives.Native.None))
  :named constructor_distinct_FStar.Pervasives.Native.None))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 113 (Term_constr_id (FStar.Pervasives.Native.Some @u0 @x1 @x2)))
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Pervasives.Native.Some))
  :named constructor_distinct_FStar.Pervasives.Native.Some))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 101 (Term_constr_id (FStar.Pervasives.Native.option @u0 @x1)))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid constructor_distinct_FStar.Pervasives.Native.option))
  :named constructor_distinct_FStar.Pervasives.Native.option))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.None @u1 @x2)
      (FStar.Pervasives.Native.option @u1 @x3))
     (HasTypeFuel @u0 @x3 (Tm_type @u1)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.None @u1 @x2)
       (FStar.Pervasives.Native.option @u1 @x3)))
    :qid data_elim_FStar.Pervasives.Native.None))
  :named data_elim_FStar.Pervasives.Native.None))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x4))
     (and (HasTypeFuel @u0 @x4 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x4)))
    :qid data_elim_FStar.Pervasives.Native.Some))
  :named data_elim_FStar.Pervasives.Native.Some))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 (Tm_type @u1))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.None @u1 @x2)
      (FStar.Pervasives.Native.option @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.None @u1 @x2)
       (FStar.Pervasives.Native.option @u1 @x2)))
    :qid data_typing_intro_FStar.Pervasives.Native.None@tok))
  :named data_typing_intro_FStar.Pervasives.Native.None@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x2 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x2))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x2)))
    :qid data_typing_intro_FStar.Pervasives.Native.Some@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Some@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_None; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2)
     (BoxBool (is-FStar.Pervasives.Native.None @x2)))
    :pattern ((FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
    :qid disc_equation_FStar.Pervasives.Native.None))
  :named disc_equation_FStar.Pervasives.Native.None))
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2)
     (BoxBool (is-FStar.Pervasives.Native.Some @x2)))
    :pattern ((FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))
    :qid disc_equation_FStar.Pervasives.Native.Some))
  :named disc_equation_FStar.Pervasives.Native.Some))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.Native.option @u2 @x3))
     (or
      (and
       (is-FStar.Pervasives.Native.None @x1)
       (= @u2 (FStar.Pervasives.Native.None_@0 @x1))
       (= @x3 (FStar.Pervasives.Native.None_@a @x1)))
      (and
       (is-FStar.Pervasives.Native.Some @x1)
       (= @u2 (FStar.Pervasives.Native.Some_@0 @x1))
       (= @x3 (FStar.Pervasives.Native.Some_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.Native.option @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.option))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.option))
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.option@tok @u0))
     :pattern ((FStar.Pervasives.Native.option@tok @u0))
     :qid kinding_FStar.Pervasives.Native.option@tok))
   ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Pervasives.Native.option @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Pervasives.Native.option @u0 @x1))
     :qid kinding_FStar.Pervasives.Native.option@tok.1)))
  :named kinding_FStar.Pervasives.Native.option@tok))
; Lemma: FStar.Pervasives.invertOption
;;; Fact-ids: Name FStar.Pervasives.invertOption; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     ;; def=FStar.Pervasives.fsti(581,37-581,79); use=FStar.Pervasives.fsti(581,37-581,79)
     (forall ((@x2 Term))
      (! (implies
        (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1))
        ;; def=FStar.Pervasives.fsti(581,60-581,78); use=FStar.Pervasives.fsti(581,60-581,78)
        (or
         ;; def=FStar.Pervasives.fsti(581,60-581,67); use=FStar.Pervasives.fsti(581,60-581,67)
         (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
         ;; def=FStar.Pervasives.fsti(581,71-581,78); use=FStar.Pervasives.fsti(581,71-581,78)
         (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))))
       :qid lemma_FStar.Pervasives.invertOption.1)))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid lemma_FStar.Pervasives.invertOption))
  :named lemma_FStar.Pervasives.invertOption))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Pervasives.Native.None_@0 (FStar.Pervasives.Native.None @u0 @x1)) @u0)
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid projection_inverse_FStar.Pervasives.Native.None_@0))
  :named projection_inverse_FStar.Pervasives.Native.None_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Pervasives.Native.None_@a (FStar.Pervasives.Native.None @u0 @x1)) @x1)
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid projection_inverse_FStar.Pervasives.Native.None_@a))
  :named projection_inverse_FStar.Pervasives.Native.None_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@0 (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@0))
  :named projection_inverse_FStar.Pervasives.Native.Some_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@a (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@a))
  :named projection_inverse_FStar.Pervasives.Native.Some_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@v))
  :named projection_inverse_FStar.Pervasives.Native.Some_@v))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x4))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x3
       (FStar.Pervasives.Native.Some @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x4)))
    :qid subterm_ordering_FStar.Pervasives.Native.Some))
  :named subterm_ordering_FStar.Pervasives.Native.Some))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (FStar.Pervasives.Native.option@tok @u0) @x1)
     (FStar.Pervasives.Native.option @u0 @x1))
    :pattern ((ApplyTT (FStar.Pervasives.Native.option@tok @u0) @x1))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid token_correspondence_FStar.Pervasives.Native.option@tok))
  :named token_correspondence_FStar.Pervasives.Native.option@tok))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_None; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1)))
     (HasType (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.uu___is_None))
  :named typing_FStar.Pervasives.Native.uu___is_None))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1)))
     (HasType (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.uu___is_Some))
  :named typing_FStar.Pervasives.Native.uu___is_Some))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Union.union_get_case; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(38,4-38,18); use=Pulse.C.Types.Union.fsti(38,4-38,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
      (HasType @x4 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)))
     (HasType
      (Pulse.C.Types.Union.union_get_case @x0 @x1 @x2 @x3 @x4)
      (FStar.Pervasives.Native.option U_zero (Pulse.C.Types.Fields.field_t @x1 @x3))))
    :pattern ((Pulse.C.Types.Union.union_get_case @x0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.C.Types.Union.union_get_case))
  :named typing_Pulse.C.Types.Union.union_get_case))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Union.union_t0; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(31,4-31,12); use=Pulse.C.Types.Union.fsti(31,4-31,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1)))
     (HasType (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :pattern ((Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
    :qid typing_Pulse.C.Types.Union.union_t0))
  :named typing_Pulse.C.Types.Union.union_t0))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(84,12-84,44); use=Pulse.C.Types.Union.fsti(83,2-83,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3ef92ff4639ce3742c979bc80ef87a07))
  :named refinement_kinding_Tm_refine_3ef92ff4639ce3742c979bc80ef87a07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(84,12-84,44); use=Pulse.C.Types.Union.fsti(83,2-83,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Union.fsti(84,12-84,44); use=Pulse.C.Types.Union.fsti(83,2-83,7)
      (=
       (Pulse.C.Types.Union.union_get_case @x2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x3 @x5) @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_3ef92ff4639ce3742c979bc80ef87a07))
  :named refinement_interpretation_Tm_refine_3ef92ff4639ce3742c979bc80ef87a07))
; haseq for Tm_refine_3ef92ff4639ce3742c979bc80ef87a07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(84,12-84,44); use=Pulse.C.Types.Union.fsti(83,2-83,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_3ef92ff4639ce3742c979bc80ef87a07))
  :named haseqTm_refine_3ef92ff4639ce3742c979bc80ef87a07))
; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (s: Pulse.C.Types.Union.union_t0 tn n fields)
;   (field: Pulse.C.Types.Fields.field_t fields)
;   (_: Prims.squash (Pulse.C.Types.Union.union_get_case s == FStar.Pervasives.Native.Some field)).
;   (* - Could not prove post-condition *)
;   Pulse.C.Types.Union.union_get_case s == FStar.Pervasives.Native.Some field
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Union.union_set_field_same’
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
   ;; def=Pulse.C.Types.Union.fsti(76,0-88,66); use=Pulse.C.Types.Union.fsti(76,0-88,66)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
       (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x6 (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x0 @x1 @x2 @x3 @x4 @x5)))
      ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(86,39-86,54)
      (or
       label_1
       ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(86,39-86,54)
       (=
        (Pulse.C.Types.Union.union_get_case @x0 @x1 @x2 @x3 @x4)
        (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x1 @x3) @x5))))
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

; QUERY ID: (Pulse.C.Types.Union.union_set_field_same, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(142,9-142,13); use=FStar.Tactics.V2.Derived.fst(142,9-142,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (field: Pulse.C.Types.Fields.field_t fields)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) fields.fd_def field
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Union.union_set_field_unknown’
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
   ;; def=Pulse.C.Types.Union.fsti(107,0-115,82); use=Pulse.C.Types.Union.fsti(107,0-115,82)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(114,54-114,64)
      (or
       label_1
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(114,54-114,64)
       (BoxBool_proj_0
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
          @x3)
         @x4))))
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

; QUERY ID: (Pulse.C.Types.Union.union_set_field_unknown, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
(declare-fun Pulse.C.Types.Union.union0 (Term Term Term Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
; Equation for PulseCore.FractionalPermission.perm
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (= PulseCore.FractionalPermission.perm Tm_refine_588475a4f32aab63f8300c00cddd4868)
  :named equation_PulseCore.FractionalPermission.perm))
; function token typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named function_token_typing_FStar.Real.real))
; function token typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named function_token_typing_PulseCore.FractionalPermission.perm))
; haseq for Tm_refine_588475a4f32aab63f8300c00cddd4868
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_588475a4f32aab63f8300c00cddd4868))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_588475a4f32aab63f8300c00cddd4868))
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Valid (FStar.Real.op_Greater_Dot @x0 @x1)) (> (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Greater_Dot))
  :named primitive_FStar.Real.op_Greater_Dot))
; real inversion
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.Real.real) (is-BoxReal @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Real.real))
    :qid real_inversion))
  :named real_inversion))
; real typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (forall ((@u0 Real))
   (! (HasType (BoxReal @u0) FStar.Real.real) :pattern ((BoxReal @u0)) :qid real_typing))
  :named real_typing))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! ;; def=PulseCore.FractionalPermission.fst(34,20-34,40); use=PulseCore.FractionalPermission.fst(34,20-34,40)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_588475a4f32aab63f8300c00cddd4868)
     (and
      (HasTypeFuel @u0 @x1 FStar.Real.real)
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (Valid
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_588475a4f32aab63f8300c00cddd4868))
    :qid refinement_interpretation_Tm_refine_588475a4f32aab63f8300c00cddd4868))
  :named refinement_interpretation_Tm_refine_588475a4f32aab63f8300c00cddd4868))
; refinement kinding
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Greater_Dot @x0 @x1) Prims.prop))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Greater_Dot))
  :named typing_FStar.Real.op_Greater_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named typing_FStar.Real.real))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Union.union0; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(91,4-91,10); use=Pulse.C.Types.Union.fsti(91,4-91,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1)))
     (HasType
      (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
      (Pulse.C.Types.Base.typedef (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))))
    :pattern ((Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3))
    :qid typing_Pulse.C.Types.Union.union0))
  :named typing_Pulse.C.Types.Union.union0))
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (s: Pulse.C.Types.Union.union_t0 tn n fields)
;   (p: PulseCore.FractionalPermission.perm)
;   (_: Prims.squash (Pulse.C.Types.Base.fractionable (Pulse.C.Types.Union.union0 tn n fields) s)).
;   (* - Could not prove post-condition *)
;   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Union.union0 tn n fields) s
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Union.mk_fraction_union_get_case’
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
   ;; def=Pulse.C.Types.Union.fsti(126,0-138,66); use=Pulse.C.Types.Union.fsti(126,0-138,66)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType
        @x6
        (Prims.squash
         (Pulse.C.Types.Base.fractionable
          (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
          (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
          @x4))))
      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Union.fsti(136,20-136,31)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Union.fsti(136,20-136,31)
       (Valid
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Union.fsti(136,20-136,31)
        (Pulse.C.Types.Base.fractionable
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
         @x4))))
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

; QUERY ID: (Pulse.C.Types.Union.mk_fraction_union_get_case, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(148,12-148,44); use=Pulse.C.Types.Union.fsti(147,2-147,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3ef92ff4639ce3742c979bc80ef87a07))
  :named refinement_kinding_Tm_refine_3ef92ff4639ce3742c979bc80ef87a07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(148,12-148,44); use=Pulse.C.Types.Union.fsti(147,2-147,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Union.fsti(148,12-148,44); use=Pulse.C.Types.Union.fsti(147,2-147,7)
      (=
       (Pulse.C.Types.Union.union_get_case @x2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x3 @x5) @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_3ef92ff4639ce3742c979bc80ef87a07))
  :named refinement_interpretation_Tm_refine_3ef92ff4639ce3742c979bc80ef87a07))
; haseq for Tm_refine_3ef92ff4639ce3742c979bc80ef87a07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(148,12-148,44); use=Pulse.C.Types.Union.fsti(147,2-147,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_3ef92ff4639ce3742c979bc80ef87a07))
  :named haseqTm_refine_3ef92ff4639ce3742c979bc80ef87a07))



; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (s: Pulse.C.Types.Union.union_t0 tn n fields)
;   (field: Pulse.C.Types.Fields.field_t fields)
;   (_: Prims.squash (Pulse.C.Types.Union.union_get_case s == FStar.Pervasives.Native.Some field)).
;   (* - Could not prove post-condition *)
;   fields.fd_def field /\
;   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;       fields.fd_typedef field == pure_result ==>
;       Pulse.C.Types.Union.union_get_case s == FStar.Pervasives.Native.Some field)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Union.fractionable_union_get_field’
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
   ;; def=Pulse.C.Types.Union.fsti(140,0-152,82); use=Pulse.C.Types.Union.fsti(140,0-152,82)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
       (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x6 (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x0 @x1 @x2 @x3 @x4 @x5)))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(150,66-150,76)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(150,66-150,76)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(150,66-150,76)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
           @x3)
          @x5)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(150,66-150,76)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType
            @x7
            (Pulse.C.Types.Base.typedef
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
               @x3)
              @x5)))
           ;; def=Pulse.C.Types.Base.fsti(36,30-36,32); use=Pulse.C.Types.Union.fsti(149,11-151,3)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
              @x3)
             @x5)
            @x7))
          ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(150,85-150,100)
          (or
           label_2
           ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(150,85-150,100)
           (=
            (Pulse.C.Types.Union.union_get_case @x0 @x1 @x2 @x3 @x4)
            (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x1 @x3) @x5))))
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

; QUERY ID: (Pulse.C.Types.Union.fractionable_union_get_field, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Less_Equals_Dot (Term Term) Term)
(declare-fun Pulse.C.Types.Base.mk_fraction (Term Term Term Term) Term)
(declare-fun Pulse.C.Types.Union.union_get_field (Term Term Term Term Term Term) Term)
(declare-fun Tm_refine_5ef9cf05b49b1385ac1eebd9c7186dd7 (Term Term Term) Term)
(declare-fun Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf (Term Term Term) Term)
; haseq for Tm_refine_5ef9cf05b49b1385ac1eebd9c7186dd7
;;; Fact-ids: Name Pulse.C.Types.Union.union_get_field; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(53,8-53,30); use=Pulse.C.Types.Union.fsti(53,8-53,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5ef9cf05b49b1385ac1eebd9c7186dd7 @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       U_zero
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x0)
         @x1)
        @x2))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5ef9cf05b49b1385ac1eebd9c7186dd7 @x0 @x1 @x2))))
    :qid haseqTm_refine_5ef9cf05b49b1385ac1eebd9c7186dd7))
  :named haseqTm_refine_5ef9cf05b49b1385ac1eebd9c7186dd7))
; haseq for Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf
;;; Fact-ids: Name Pulse.C.Types.Base.mk_fraction; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,18-38,19); use=Pulse.C.Types.Base.fsti(38,69-38,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero @x1)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf @x0 @x1 @x2))))
    :qid haseqTm_refine_ae9c72d8d33f30409e4fb27ace9bcccf))
  :named haseqTm_refine_ae9c72d8d33f30409e4fb27ace9bcccf))
; Lemma: Pulse.C.Types.Base.mk_fraction_full
;;; Fact-ids: Name Pulse.C.Types.Base.mk_fraction_full; Namespace Pulse.C.Types.Base
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
      (HasType @x2 @x0)
      ;; def=Pulse.C.Types.Base.fsti(43,12-43,31); use=Pulse.C.Types.Base.fsti(43,12-43,31)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(43,12-43,31); use=Pulse.C.Types.Base.fsti(43,12-43,31)
       (Pulse.C.Types.Base.fractionable @x0 @x1 @x2)))
     ;; def=Pulse.C.Types.Base.fsti(44,11-44,39); use=Pulse.C.Types.Base.fsti(44,11-44,39)
     (= (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 (BoxReal 1.0)) @x2))
    :pattern ((Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 (BoxReal 1.0)))
    :qid lemma_Pulse.C.Types.Base.mk_fraction_full))
  :named lemma_Pulse.C.Types.Base.mk_fraction_full))
; Lemma: Pulse.C.Types.Union.fractionable_union_get_field
;;; Fact-ids: Name Pulse.C.Types.Union.fractionable_union_get_field; Namespace Pulse.C.Types.Union
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
      (HasType @x4 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
      (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
      ;; def=Pulse.C.Types.Union.fsti(148,12-148,44); use=Pulse.C.Types.Union.fsti(148,12-148,44)
      (=
       (Pulse.C.Types.Union.union_get_case @x0 @x1 @x2 @x3 @x4)
       (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x1 @x3) @x5)))
     ;; def=Pulse.C.Types.Union.fsti(149,11-151,3); use=Pulse.C.Types.Union.fsti(149,11-151,3)
     (iff
      ;; def=Pulse.C.Types.Union.fsti(150,4-150,39); use=Pulse.C.Types.Union.fsti(150,4-150,39)
      (Valid
       ;; def=Pulse.C.Types.Union.fsti(150,4-150,39); use=Pulse.C.Types.Union.fsti(150,4-150,39)
       (Pulse.C.Types.Base.fractionable
        (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
        (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
        @x4))
      ;; def=Pulse.C.Types.Union.fsti(150,45-150,109); use=Pulse.C.Types.Union.fsti(150,45-150,109)
      (Valid
       ;; def=Pulse.C.Types.Union.fsti(150,45-150,109); use=Pulse.C.Types.Union.fsti(150,45-150,109)
       (Pulse.C.Types.Base.fractionable
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
          @x3)
         @x5)
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
          @x3)
         @x5)
        (Pulse.C.Types.Union.union_get_field @x0 @x1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((Pulse.C.Types.Base.fractionable
       (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
       (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
       @x4)
      (Pulse.C.Types.Union.union_get_field @x0 @x1 @x2 @x3 @x4 @x5))
    :qid lemma_Pulse.C.Types.Union.fractionable_union_get_field))
  :named lemma_Pulse.C.Types.Union.fractionable_union_get_field))
; Lemma: Pulse.C.Types.Union.mk_fraction_union_get_case
;;; Fact-ids: Name Pulse.C.Types.Union.mk_fraction_union_get_case; Namespace Pulse.C.Types.Union
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
      (HasType @x4 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
      (HasType @x5 PulseCore.FractionalPermission.perm)
      ;; def=Pulse.C.Types.Union.fsti(134,12-134,49); use=Pulse.C.Types.Union.fsti(134,12-134,49)
      (Valid
       ;; def=Pulse.C.Types.Union.fsti(134,12-134,49); use=Pulse.C.Types.Union.fsti(134,12-134,49)
       (Pulse.C.Types.Base.fractionable
        (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
        (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
        @x4)))
     ;; def=Pulse.C.Types.Union.fsti(135,11-137,3); use=Pulse.C.Types.Union.fsti(135,11-137,3)
     (=
      (Pulse.C.Types.Union.union_get_case
       @x0
       @x1
       @x2
       @x3
       (Pulse.C.Types.Base.mk_fraction
        (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
        (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
        @x4
        @x5))
      (Pulse.C.Types.Union.union_get_case @x0 @x1 @x2 @x3 @x4)))
    :pattern
     ((Pulse.C.Types.Union.union_get_case
       @x0
       @x1
       @x2
       @x3
       (Pulse.C.Types.Base.mk_fraction
        (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
        (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
        @x4
        @x5)))
    :qid lemma_Pulse.C.Types.Union.mk_fraction_union_get_case))
  :named lemma_Pulse.C.Types.Union.mk_fraction_union_get_case))
;;; Fact-ids: Name FStar.Real.op_Less_Equals_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(45,6-45,9); use=FStar.Real.fsti(45,6-45,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (FStar.Real.op_Less_Equals_Dot @x0 @x1))
     (<= (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Less_Equals_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Less_Equals_Dot))
  :named primitive_FStar.Real.op_Less_Equals_Dot))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.Union.union_get_field; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(53,8-53,30); use=Pulse.C.Types.Union.fsti(53,8-53,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5ef9cf05b49b1385ac1eebd9c7186dd7 @x2 @x3 @x4))
     (HasTypeFuel
      @u0
      @x1
      (ApplyTT
       (ApplyTT
        (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x2)
        @x3)
       @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5ef9cf05b49b1385ac1eebd9c7186dd7 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5ef9cf05b49b1385ac1eebd9c7186dd7))
  :named refinement_interpretation_Tm_refine_5ef9cf05b49b1385ac1eebd9c7186dd7))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.Base.mk_fraction; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,18-38,19); use=Pulse.C.Types.Base.fsti(38,69-38,70)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Base.fsti(40,21-40,53)
      (implies
       ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(40,21-40,31)
       (Valid
        ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(40,21-40,31)
        (FStar.Real.op_Less_Equals_Dot @x2 (BoxReal 1.0)))
       ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(40,36-40,53)
       (Valid
        ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(40,36-40,53)
        (Pulse.C.Types.Base.fractionable @x3 @x4 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf))
  :named refinement_interpretation_Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Union.union_get_field; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(53,8-53,30); use=Pulse.C.Types.Union.fsti(53,8-53,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5ef9cf05b49b1385ac1eebd9c7186dd7 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5ef9cf05b49b1385ac1eebd9c7186dd7 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5ef9cf05b49b1385ac1eebd9c7186dd7))
  :named refinement_kinding_Tm_refine_5ef9cf05b49b1385ac1eebd9c7186dd7))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Base.mk_fraction; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,18-38,19); use=Pulse.C.Types.Base.fsti(38,69-38,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf))
  :named refinement_kinding_Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Less_Equals_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(45,6-45,9); use=FStar.Real.fsti(45,6-45,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Less_Equals_Dot @x0 @x1) Prims.prop))
    :pattern ((FStar.Real.op_Less_Equals_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Less_Equals_Dot))
  :named typing_FStar.Real.op_Less_Equals_Dot))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.mk_fraction; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,4-38,15); use=Pulse.C.Types.Base.fsti(38,4-38,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(39,12-39,31)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(39,12-39,31)
       (Pulse.C.Types.Base.fractionable @x0 @x1 @x2))
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
      (HasType @x2 @x0)
      (HasType @x3 PulseCore.FractionalPermission.perm))
     (HasType
      (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 @x3)
      (Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf @x3 @x0 @x1)))
    :pattern ((Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 @x3))
    :qid typing_Pulse.C.Types.Base.mk_fraction))
  :named typing_Pulse.C.Types.Base.mk_fraction))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Union.union_get_field; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(46,4-46,19); use=Pulse.C.Types.Union.fsti(46,4-46,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(54,14-54,46)
      (=
       (Pulse.C.Types.Union.union_get_case @x0 @x1 @x2 @x3 @x4)
       (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x1 @x3) @x5))
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
      (HasType @x4 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
      (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3)))
     (HasType
      (Pulse.C.Types.Union.union_get_field @x0 @x1 @x2 @x3 @x4 @x5)
      (Tm_refine_5ef9cf05b49b1385ac1eebd9c7186dd7 @x1 @x3 @x5)))
    :pattern ((Pulse.C.Types.Union.union_get_field @x0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.C.Types.Union.union_get_field))
  :named typing_Pulse.C.Types.Union.union_get_field))
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c39f60542fada9fe472839d5ac4db9f3 (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(163,12-163,83); use=Pulse.C.Types.Union.fsti(162,2-162,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_c39f60542fada9fe472839d5ac4db9f3 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c39f60542fada9fe472839d5ac4db9f3 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c39f60542fada9fe472839d5ac4db9f3))
  :named refinement_kinding_Tm_refine_c39f60542fada9fe472839d5ac4db9f3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(163,12-163,83); use=Pulse.C.Types.Union.fsti(162,2-162,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c39f60542fada9fe472839d5ac4db9f3 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Union.fsti(163,13-163,48); use=Pulse.C.Types.Union.fsti(162,2-162,7)
      (Valid
       ;; def=Pulse.C.Types.Union.fsti(163,13-163,48); use=Pulse.C.Types.Union.fsti(162,2-162,7)
       (Pulse.C.Types.Base.fractionable
        (Pulse.C.Types.Union.union_t0 @x2 @x3 @x4 @x5)
        (Pulse.C.Types.Union.union0 @x2 @x3 @x4 @x5)
        @x6))
      ;; def=Pulse.C.Types.Union.fsti(163,52-163,82); use=Pulse.C.Types.Union.fsti(162,2-162,7)
      (=
       (Pulse.C.Types.Union.union_get_case @x2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x3 @x5) @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c39f60542fada9fe472839d5ac4db9f3 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_c39f60542fada9fe472839d5ac4db9f3))
  :named refinement_interpretation_Tm_refine_c39f60542fada9fe472839d5ac4db9f3))
; haseq for Tm_refine_c39f60542fada9fe472839d5ac4db9f3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(163,12-163,83); use=Pulse.C.Types.Union.fsti(162,2-162,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_c39f60542fada9fe472839d5ac4db9f3 @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_c39f60542fada9fe472839d5ac4db9f3 @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_c39f60542fada9fe472839d5ac4db9f3))
  :named haseqTm_refine_c39f60542fada9fe472839d5ac4db9f3))







; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (s: Pulse.C.Types.Union.union_t0 tn n fields)
;   (p: PulseCore.FractionalPermission.perm)
;   (field: Pulse.C.Types.Fields.field_t fields)
;   (_:
;   Prims.squash (Pulse.C.Types.Base.fractionable (Pulse.C.Types.Union.union0 tn n fields) s /\
;       Pulse.C.Types.Union.union_get_case s == FStar.Pervasives.Native.Some field)).
;   (* - Could not prove post-condition *)
;   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Union.union0 tn n fields) s /\
;   (forall (ghost_result: Pulse.C.Types.Union.union_t0 tn n fields).
;       (p <=. 1.0R ==>
;         Pulse.C.Types.Base.fractionable (Pulse.C.Types.Union.union0 tn n fields) ghost_result) ==>
;       Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Union.union0 tn n fields) s p == ghost_result ==>
;       Pulse.C.Types.Union.union_get_case (Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Union.union0
;                 tn
;                 n
;                 fields)
;             s
;             p) ==
;       FStar.Pervasives.Native.Some field /\
;       (forall (ghost_result: fields.fd_type field).
;           Pulse.C.Types.Union.union_get_field (Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Union.union0
;                     tn
;                     n
;                     fields)
;                 s
;                 p)
;             field ==
;           ghost_result ==>
;           fields.fd_def field /\
;           (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;               fields.fd_typedef field == pure_result ==>
;               Pulse.C.Types.Union.union_get_case s == FStar.Pervasives.Native.Some field /\
;               (forall (ghost_result: fields.fd_type field).
;                   Pulse.C.Types.Union.union_get_field s field == ghost_result ==>
;                   Pulse.C.Types.Base.fractionable (fields.fd_typedef field)
;                     (Pulse.C.Types.Union.union_get_field s field)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Union.mk_fraction_union_get_field’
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
   ;; def=Pulse.C.Types.Union.fsti(154,0-165,73); use=Pulse.C.Types.Union.fsti(154,0-165,73)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x7 (Tm_refine_c39f60542fada9fe472839d5ac4db9f3 @x0 @x1 @x2 @x3 @x4 @x6)))
      ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Union.fsti(164,29-164,40)
      (and
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Union.fsti(164,29-164,40)
       (or
        label_1
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Union.fsti(164,29-164,40)
        (Valid
         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Union.fsti(164,29-164,40)
         (Pulse.C.Types.Base.fractionable
          (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
          (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
          @x4)))
       ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Union.fsti(164,29-164,40)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
           ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Union.fsti(164,29-164,40)
           (implies
            ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Union.fsti(164,29-164,40)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Union.fsti(164,29-164,40)
             (FStar.Real.op_Less_Equals_Dot @x5 (BoxReal 1.0)))
            ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Union.fsti(164,29-164,40)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Union.fsti(164,29-164,40)
             (Pulse.C.Types.Base.fractionable
              (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
              (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
              @x8)))
           ;; def=Pulse.C.Types.Union.fsti(51,3-164,66); use=Pulse.C.Types.Union.fsti(164,11-164,142)
           (=
            (Pulse.C.Types.Base.mk_fraction
             (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
             (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
             @x4
             @x5)
            @x8))
          ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Union.fsti(164,12-164,27)
          (and
           ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(164,12-164,27)
           (or
            label_2
            ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(164,12-164,27)
            (=
             (Pulse.C.Types.Union.union_get_case
              @x0
              @x1
              @x2
              @x3
              (Pulse.C.Types.Base.mk_fraction
               (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
               (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
               @x4
               @x5))
             (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x1 @x3) @x6)))
           ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Union.fsti(164,12-164,27)
           (forall ((@x9 Term))
            (! (implies
              (and
               (HasType
                @x9
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                  @x3)
                 @x6))
               ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Union.fsti(164,11-164,142)
               (=
                (Pulse.C.Types.Union.union_get_field
                 @x0
                 @x1
                 @x2
                 @x3
                 (Pulse.C.Types.Base.mk_fraction
                  (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
                  (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
                  @x4
                  @x5)
                 @x6)
                @x9))
              ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(164,96-164,106)
              (and
               ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(164,96-164,106)
               (or
                label_3
                ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(164,96-164,106)
                (BoxBool_proj_0
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
                   @x3)
                  @x6)))
               ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(164,96-164,106)
               (forall ((@x10 Term))
                (! (implies
                  (and
                   (HasType
                    @x10
                    (Pulse.C.Types.Base.typedef
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                        @x1)
                       @x3)
                      @x6)))
                   ;; def=Pulse.C.Types.Base.fsti(38,29-38,31); use=Pulse.C.Types.Union.fsti(164,11-164,142)
                   (=
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                       @x1)
                      @x3)
                     @x6)
                    @x10))
                  ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Union.fsti(164,115-164,130)
                  (and
                   ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(164,115-164,130)
                   (or
                    label_4
                    ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(164,115-164,130)
                    (=
                     (Pulse.C.Types.Union.union_get_case @x0 @x1 @x2 @x3 @x4)
                     (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x1 @x3) @x6)))
                   ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Union.fsti(164,115-164,130)
                   (forall ((@x11 Term))
                    (! (implies
                      (and
                       (HasType
                        @x11
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                           @x1)
                          @x3)
                         @x6))
                       ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Union.fsti(164,11-164,142)
                       (= (Pulse.C.Types.Union.union_get_field @x0 @x1 @x2 @x3 @x4 @x6) @x11))
                      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Union.fsti(164,76-164,87)
                      (or
                       label_5
                       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Union.fsti(164,76-164,87)
                       (Valid
                        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Union.fsti(164,76-164,87)
                        (Pulse.C.Types.Base.fractionable
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                            @x1)
                           @x3)
                          @x6)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                            @x1)
                           @x3)
                          @x6)
                         (Pulse.C.Types.Union.union_get_field @x0 @x1 @x2 @x3 @x4 @x6)))))
                     :qid @query.4))))
                 :qid @query.3))))
             :qid @query.2))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Union.mk_fraction_union_get_field, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.C.Types.Union.union_set_field (Term Term Term Term Term Term) Term)
(declare-fun Pulse.C.Types.Union.union_set_field@tok () Term)
; tn: Type0 -> n: string -> fields: field_description_t tf -> f: field_t fields -> v: fields.fd_type f   -> Prims.GTot (union_t0 tn n fields)
(declare-fun Tm_ghost_arrow_01815c748c4e80d0e36088a781299097 () Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.C.Types.Union.union_set_field_same; Namespace Pulse.C.Types.Union
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.C.Types.Union.union_set_field@tok))
  :named @kick_partial_app_7a662a65896620f9a6d62f521c481cc4))
; interpretation_Tm_ghost_arrow_01815c748c4e80d0e36088a781299097
;;; Fact-ids: Name Pulse.C.Types.Union.union_set_field; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(36,25-36,161); use=Pulse.C.Types.Union.fsti(36,25-36,161)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_ghost_arrow_01815c748c4e80d0e36088a781299097)
     (and
      ;; def=Pulse.C.Types.Union.fsti(36,25-36,161); use=Pulse.C.Types.Union.fsti(36,25-36,161)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 Prims.string)
          (HasType @x4 (Pulse.C.Types.Fields.field_description_t @x2))
          (HasType @x5 (Pulse.C.Types.Fields.field_t @x2 @x4))
          (HasType
           @x6
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x2)
             @x4)
            @x5)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) @x5) @x6)
          (Pulse.C.Types.Union.union_t0 @x1 @x2 @x3 @x4)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) @x5) @x6))
        :qid Pulse.C.Types.Union_interpretation_Tm_ghost_arrow_01815c748c4e80d0e36088a781299097.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.Union.fsti(36,25-36,161); use=Pulse.C.Types.Union.fsti(36,25-36,161)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.C.Types.Union_interpretation_Tm_ghost_arrow_01815c748c4e80d0e36088a781299097.2))
      ;; def=Pulse.C.Types.Union.fsti(36,25-36,161); use=Pulse.C.Types.Union.fsti(36,25-36,161)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (Tm_type U_zero)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.C.Types.Union_interpretation_Tm_ghost_arrow_01815c748c4e80d0e36088a781299097.3))
      ;; def=Pulse.C.Types.Union.fsti(36,25-36,161); use=Pulse.C.Types.Union.fsti(36,25-36,161)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 Prims.string))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid Pulse.C.Types.Union_interpretation_Tm_ghost_arrow_01815c748c4e80d0e36088a781299097.4))
      ;; def=Pulse.C.Types.Union.fsti(36,25-36,161); use=Pulse.C.Types.Union.fsti(36,25-36,161)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 Prims.string)
          (HasType @x4 (Pulse.C.Types.Fields.field_description_t @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid Pulse.C.Types.Union_interpretation_Tm_ghost_arrow_01815c748c4e80d0e36088a781299097.5))))
    :pattern ((HasTypeZ @x0 Tm_ghost_arrow_01815c748c4e80d0e36088a781299097))
    :qid Pulse.C.Types.Union_interpretation_Tm_ghost_arrow_01815c748c4e80d0e36088a781299097))
  :named Pulse.C.Types.Union_interpretation_Tm_ghost_arrow_01815c748c4e80d0e36088a781299097))
; function token typing
;;; Fact-ids: Name Pulse.C.Types.Union.union_set_field; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(36,4-36,19); use=Pulse.C.Types.Union.fsti(36,4-36,19)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       Pulse.C.Types.Union.union_set_field@tok
       Tm_ghost_arrow_01815c748c4e80d0e36088a781299097))
     ;; def=Pulse.C.Types.Union.fsti(36,4-36,19); use=Pulse.C.Types.Union.fsti(36,4-36,19)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
      (! (=
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT Pulse.C.Types.Union.union_set_field@tok @x1) @x2) @x3)
           @x4)
          @x5)
         @x6)
        (Pulse.C.Types.Union.union_set_field @x1 @x2 @x3 @x4 @x5 @x6))
       :pattern ((Pulse.C.Types.Union.union_set_field @x1 @x2 @x3 @x4 @x5 @x6))
       :qid function_token_typing_Pulse.C.Types.Union.union_set_field.1)))
    :pattern ((ApplyTT @x0 Pulse.C.Types.Union.union_set_field@tok))
    :qid function_token_typing_Pulse.C.Types.Union.union_set_field))
  :named function_token_typing_Pulse.C.Types.Union.union_set_field))
; kinding_Tm_ghost_arrow_01815c748c4e80d0e36088a781299097
;;; Fact-ids: Name Pulse.C.Types.Union.union_set_field; Namespace Pulse.C.Types.Union
(assert
 (! (HasType Tm_ghost_arrow_01815c748c4e80d0e36088a781299097 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_ghost_arrow_01815c748c4e80d0e36088a781299097))
; Name-token correspondence
;;; Fact-ids: Name Pulse.C.Types.Union.union_set_field; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(36,4-36,19); use=Pulse.C.Types.Union.fsti(36,4-36,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT Pulse.C.Types.Union.union_set_field@tok @x0) @x1) @x2)
        @x3)
       @x4)
      @x5)
     (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT Pulse.C.Types.Union.union_set_field@tok @x0) @x1) @x2)
         @x3)
        @x4)
       @x5))
    :qid token_correspondence_Pulse.C.Types.Union.union_set_field))
  :named token_correspondence_Pulse.C.Types.Union.union_set_field))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Union.union_set_field; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(36,4-36,19); use=Pulse.C.Types.Union.fsti(36,4-36,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
      (HasType @x4 (Pulse.C.Types.Fields.field_t @x1 @x3))
      (HasType
       @x5
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
         @x3)
        @x4)))
     (HasType
      (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5)
      (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)))
    :pattern ((Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.C.Types.Union.union_set_field))
  :named typing_Pulse.C.Types.Union.union_set_field))
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)














; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (field: Pulse.C.Types.Fields.field_t fields)
;   (v: fields.fd_type field)
;   (p: PulseCore.FractionalPermission.perm).
;   fields.fd_def field /\
;   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;       fields.fd_typedef field == pure_result ==>
;       (forall (any_result: Prims.prop).
;           Pulse.C.Types.Base.fractionable (fields.fd_typedef field) v == any_result ==>
;           fields.fd_def field /\
;           (forall (_: Prims.squash (Pulse.C.Types.Base.fractionable (fields.fd_typedef field) v)).
;               (* - Could not prove post-condition *)
;               Pulse.C.Types.Base.fractionable (Pulse.C.Types.Union.union0 tn n fields)
;                 (Pulse.C.Types.Union.union_set_field tn n fields field v) ==>
;               (forall (any_result: Pulse.C.Types.Union.union_t0 tn n fields).
;                   Pulse.C.Types.Union.union_set_field tn n fields field v == any_result ==>
;                   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Union.union0 tn n fields)
;                     (Pulse.C.Types.Union.union_set_field tn n fields field v) /\
;                   (forall (ghost_result: Pulse.C.Types.Union.union_t0 tn n fields).
;                       (p <=. 1.0R ==>
;                         Pulse.C.Types.Base.fractionable (Pulse.C.Types.Union.union0 tn n fields)
;                           ghost_result) ==>
;                       Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Union.union0 tn n fields)
;                         (Pulse.C.Types.Union.union_set_field tn n fields field v)
;                         p ==
;                       ghost_result ==>
;                       fields.fd_def field /\
;                       (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;                           fields.fd_typedef field == pure_result ==>
;                           Pulse.C.Types.Base.fractionable (fields.fd_typedef field) v))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Union.mk_fraction_union_set_field’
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
   ;; def=Pulse.C.Types.Union.fsti(167,0-180,4); use=Pulse.C.Types.Union.fsti(167,0-180,4)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType
        @x5
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
          @x3)
         @x4))
       (HasType @x6 PulseCore.FractionalPermission.perm))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(176,34-176,44)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(176,34-176,44)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(176,34-176,44)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
           @x3)
          @x4)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(176,34-176,44)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType
            @x7
            (Pulse.C.Types.Base.typedef
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
               @x3)
              @x4)))
           ;; def=Pulse.C.Types.Base.fsti(36,30-36,32); use=Pulse.C.Types.Union.fsti(168,7-180,4)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
              @x3)
             @x4)
            @x7))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(168,7-180,4)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 Prims.prop)
              ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.C.Types.Union.fsti(168,7-180,4)
              (=
               (Pulse.C.Types.Base.fractionable
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                  @x3)
                 @x4)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                   @x1)
                  @x3)
                 @x4)
                @x5)
               @x8))
             ;; def=Pulse.C.Types.Union.fsti(168,7-180,4); use=Pulse.C.Types.Union.fsti(168,7-180,4)
             (and
              ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(177,11-180,3)
              (or
               label_2
               ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(177,11-180,3)
               (BoxBool_proj_0
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
                  @x3)
                 @x4)))
              ;; def=Pulse.C.Types.Union.fsti(168,7-180,4); use=Pulse.C.Types.Union.fsti(168,7-180,4)
              (forall ((@x9 Term))
               (! (implies
                 (and
                  (HasType
                   @x9
                   (Prims.squash
                    (Pulse.C.Types.Base.fractionable
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                        @x1)
                       @x3)
                      @x4)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                        @x1)
                       @x3)
                      @x4)
                     @x5)))
                  ;; def=Pulse.C.Types.Union.fsti(178,4-178,75); use=Pulse.C.Types.Union.fsti(178,4-178,75)
                  (Valid
                   ;; def=Pulse.C.Types.Union.fsti(178,4-178,75); use=Pulse.C.Types.Union.fsti(178,4-178,75)
                   (Pulse.C.Types.Base.fractionable
                    (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
                    (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
                    (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5))))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(177,11-180,3)
                 (forall ((@x10 Term))
                  (! (implies
                    (and
                     (HasType @x10 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
                     ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Union.fsti(177,11-180,3)
                     (= (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5) @x10))
                    ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Union.fsti(179,4-179,15)
                    (and
                     ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Union.fsti(179,4-179,15)
                     (or
                      label_3
                      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Union.fsti(179,4-179,15)
                      (Valid
                       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Union.fsti(179,4-179,15)
                       (Pulse.C.Types.Base.fractionable
                        (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
                        (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
                        (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5))))
                     ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Union.fsti(179,4-179,15)
                     (forall ((@x11 Term))
                      (! (implies
                        (and
                         (HasType @x11 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
                         ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Union.fsti(179,4-179,15)
                         (implies
                          ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Union.fsti(179,4-179,15)
                          (Valid
                           ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Union.fsti(179,4-179,15)
                           (FStar.Real.op_Less_Equals_Dot @x6 (BoxReal 1.0)))
                          ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Union.fsti(179,4-179,15)
                          (Valid
                           ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Union.fsti(179,4-179,15)
                           (Pulse.C.Types.Base.fractionable
                            (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
                            (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
                            @x11)))
                         ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Union.fsti(177,11-180,3)
                         (=
                          (Pulse.C.Types.Base.mk_fraction
                           (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
                           (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
                           (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5)
                           @x6)
                          @x11))
                        ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(179,135-179,145)
                        (and
                         ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(179,135-179,145)
                         (or
                          label_4
                          ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(179,135-179,145)
                          (BoxBool_proj_0
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                              @x1)
                             @x3)
                            @x4)))
                         ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(179,135-179,145)
                         (forall ((@x12 Term))
                          (! (implies
                            (and
                             (HasType
                              @x12
                              (Pulse.C.Types.Base.typedef
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                  @x1)
                                 @x3)
                                @x4)))
                             ;; def=Pulse.C.Types.Base.fsti(38,29-38,31); use=Pulse.C.Types.Union.fsti(177,11-180,3)
                             (=
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                 @x1)
                                @x3)
                               @x4)
                              @x12))
                            ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Union.fsti(179,115-179,126)
                            (or
                             label_5
                             ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Union.fsti(179,115-179,126)
                             (Valid
                              ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Union.fsti(179,115-179,126)
                              (Pulse.C.Types.Base.fractionable
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                  @x1)
                                 @x3)
                                @x4)
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                  @x1)
                                 @x3)
                                @x4)
                               @x5))))
                           :qid @query.6))))
                       :qid @query.5))))
                   :qid @query.4)))
                :qid @query.3))))
            :qid @query.2)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Union.mk_fraction_union_set_field, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(190,12-190,44); use=Pulse.C.Types.Union.fsti(189,2-189,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3ef92ff4639ce3742c979bc80ef87a07))
  :named refinement_kinding_Tm_refine_3ef92ff4639ce3742c979bc80ef87a07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(190,12-190,44); use=Pulse.C.Types.Union.fsti(189,2-189,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Union.fsti(190,12-190,44); use=Pulse.C.Types.Union.fsti(189,2-189,7)
      (=
       (Pulse.C.Types.Union.union_get_case @x2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x3 @x5) @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_3ef92ff4639ce3742c979bc80ef87a07))
  :named refinement_interpretation_Tm_refine_3ef92ff4639ce3742c979bc80ef87a07))
; haseq for Tm_refine_3ef92ff4639ce3742c979bc80ef87a07
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(190,12-190,44); use=Pulse.C.Types.Union.fsti(189,2-189,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_3ef92ff4639ce3742c979bc80ef87a07))
  :named haseqTm_refine_3ef92ff4639ce3742c979bc80ef87a07))



; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (s: Pulse.C.Types.Union.union_t0 tn n fields)
;   (field: Pulse.C.Types.Fields.field_t fields)
;   (_: Prims.squash (Pulse.C.Types.Union.union_get_case s == FStar.Pervasives.Native.Some field)).
;   (* - Could not prove post-condition *)
;   fields.fd_def field /\
;   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;       fields.fd_typedef field == pure_result ==>
;       Pulse.C.Types.Union.union_get_case s == FStar.Pervasives.Native.Some field)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Union.full_union’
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
   ;; def=Pulse.C.Types.Union.fsti(182,0-194,74); use=Pulse.C.Types.Union.fsti(182,0-194,74)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
       (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x6 (Tm_refine_3ef92ff4639ce3742c979bc80ef87a07 @x0 @x1 @x2 @x3 @x4 @x5)))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(192,50-192,60)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(192,50-192,60)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(192,50-192,60)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
           @x3)
          @x5)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(192,50-192,60)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType
            @x7
            (Pulse.C.Types.Base.typedef
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
               @x3)
              @x5)))
           ;; def=Pulse.C.Types.Base.fsti(51,22-51,24); use=Pulse.C.Types.Union.fsti(191,11-193,3)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
              @x3)
             @x5)
            @x7))
          ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(192,69-192,84)
          (or
           label_2
           ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(192,69-192,84)
           (=
            (Pulse.C.Types.Union.union_get_case @x0 @x1 @x2 @x3 @x4)
            (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x1 @x3) @x5))))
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

; QUERY ID: (Pulse.C.Types.Union.full_union, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Pulse.C.Types.Base.full (Term Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; Lemma: Pulse.C.Types.Base.full_not_unknown
;;; Fact-ids: Name Pulse.C.Types.Base.full_not_unknown; Namespace Pulse.C.Types.Base
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
      (HasType @x2 @x0)
      ;; def=Pulse.C.Types.Base.fsti(66,12-66,23); use=Pulse.C.Types.Base.fsti(66,12-66,23)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(66,12-66,23); use=Pulse.C.Types.Base.fsti(66,12-66,23)
       (Pulse.C.Types.Base.full @x0 @x1 @x2)))
     ;; def=Pulse.C.Types.Base.fsti(67,11-67,32); use=Pulse.C.Types.Base.fsti(67,11-67,32)
     (not
      ;; def=Pulse.C.Types.Base.fsti(67,14-67,31); use=Pulse.C.Types.Base.fsti(67,14-67,31)
      (= @x2 (Pulse.C.Types.Base.unknown @x0 @x1))))
    :pattern ((Pulse.C.Types.Base.full @x0 @x1 @x2))
    :qid lemma_Pulse.C.Types.Base.full_not_unknown))
  :named lemma_Pulse.C.Types.Base.full_not_unknown))
; Lemma: Pulse.C.Types.Union.full_union
;;; Fact-ids: Name Pulse.C.Types.Union.full_union; Namespace Pulse.C.Types.Union
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
      (HasType @x4 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
      (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
      ;; def=Pulse.C.Types.Union.fsti(190,12-190,44); use=Pulse.C.Types.Union.fsti(190,12-190,44)
      (=
       (Pulse.C.Types.Union.union_get_case @x0 @x1 @x2 @x3 @x4)
       (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x1 @x3) @x5)))
     ;; def=Pulse.C.Types.Union.fsti(191,11-193,3); use=Pulse.C.Types.Union.fsti(191,11-193,3)
     (iff
      ;; def=Pulse.C.Types.Union.fsti(192,4-192,31); use=Pulse.C.Types.Union.fsti(192,4-192,31)
      (Valid
       ;; def=Pulse.C.Types.Union.fsti(192,4-192,31); use=Pulse.C.Types.Union.fsti(192,4-192,31)
       (Pulse.C.Types.Base.full
        (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
        (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
        @x4))
      ;; def=Pulse.C.Types.Union.fsti(192,37-192,93); use=Pulse.C.Types.Union.fsti(192,37-192,93)
      (Valid
       ;; def=Pulse.C.Types.Union.fsti(192,37-192,93); use=Pulse.C.Types.Union.fsti(192,37-192,93)
       (Pulse.C.Types.Base.full
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
          @x3)
         @x5)
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
          @x3)
         @x5)
        (Pulse.C.Types.Union.union_get_field @x0 @x1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((Pulse.C.Types.Base.full
       (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
       (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
       @x4)
      (Pulse.C.Types.Union.union_get_field @x0 @x1 @x2 @x3 @x4 @x5))
    :qid lemma_Pulse.C.Types.Union.full_union))
  :named lemma_Pulse.C.Types.Union.full_union))
; Lemma: Pulse.C.Types.Union.union_get_case_unknown
;;; Fact-ids: Name Pulse.C.Types.Union.union_get_case_unknown; Namespace Pulse.C.Types.Union
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1)))
     ;; def=Pulse.C.Types.Union.fsti(104,2-104,57); use=Pulse.C.Types.Union.fsti(104,2-104,57)
     (=
      (Pulse.C.Types.Union.union_get_case
       @x0
       @x1
       @x2
       @x3
       (Pulse.C.Types.Base.unknown
        (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
        (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)))
      (FStar.Pervasives.Native.None U_zero (Pulse.C.Types.Fields.field_t @x1 @x3))))
    :pattern
     ((Pulse.C.Types.Base.unknown
       (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
       (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)))
    :qid lemma_Pulse.C.Types.Union.union_get_case_unknown))
  :named lemma_Pulse.C.Types.Union.union_get_case_unknown))
; Lemma: Pulse.C.Types.Union.union_get_field_same
;;; Fact-ids: Name Pulse.C.Types.Union.union_get_field_same; Namespace Pulse.C.Types.Union
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
      (HasType @x4 (Pulse.C.Types.Fields.field_t @x1 @x3))
      (HasType
       @x5
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
         @x3)
        @x4))
      ;; def=Pulse.C.Types.Union.fsti(65,12-65,56); use=Pulse.C.Types.Union.fsti(65,12-65,56)
      (not
       ;; def=Pulse.C.Types.Union.fsti(65,15-65,55); use=Pulse.C.Types.Union.fsti(65,15-65,55)
       (=
        @x5
        (Pulse.C.Types.Base.unknown
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x4)
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
           @x3)
          @x4)))))
     ;; def=Pulse.C.Types.Union.fsti(68,4-69,32); use=Pulse.C.Types.Union.fsti(68,4-69,32)
     (and
      ;; def=Pulse.C.Types.Union.fsti(68,4-68,34); use=Pulse.C.Types.Union.fsti(68,4-68,34)
      (=
       (Pulse.C.Types.Union.union_get_case
        @x0
        @x1
        @x2
        @x3
        (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5))
       (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x1 @x3) @x4))
      ;; def=Pulse.C.Types.Union.fsti(69,4-69,32); use=Pulse.C.Types.Union.fsti(69,4-69,32)
      (=
       (Pulse.C.Types.Union.union_get_field
        @x0
        @x1
        @x2
        @x3
        (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5)
        @x4)
       @x5)))
    :pattern
     ((Pulse.C.Types.Union.union_get_case
       @x0
       @x1
       @x2
       @x3
       (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5)))
    :pattern
     ((Pulse.C.Types.Union.union_get_field
       @x0
       @x1
       @x2
       @x3
       (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5)
       @x4))
    :qid lemma_Pulse.C.Types.Union.union_get_field_same))
  :named lemma_Pulse.C.Types.Union.union_get_field_same))
; Lemma: Pulse.C.Types.Union.union_set_field_same
;;; Fact-ids: Name Pulse.C.Types.Union.union_set_field_same; Namespace Pulse.C.Types.Union
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
      (HasType @x4 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
      (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
      ;; def=Pulse.C.Types.Union.fsti(84,12-84,44); use=Pulse.C.Types.Union.fsti(84,12-84,44)
      (=
       (Pulse.C.Types.Union.union_get_case @x0 @x1 @x2 @x3 @x4)
       (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x1 @x3) @x5)))
     ;; def=Pulse.C.Types.Union.fsti(85,11-87,3); use=Pulse.C.Types.Union.fsti(85,11-87,3)
     (=
      (Pulse.C.Types.Union.union_set_field
       @x0
       @x1
       @x2
       @x3
       @x5
       (Pulse.C.Types.Union.union_get_field @x0 @x1 @x2 @x3 @x4 @x5))
      @x4))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT Pulse.C.Types.Union.union_set_field@tok @x0) @x1) @x2)
        @x3)
       (Pulse.C.Types.Union.union_get_field @x0 @x1 @x2 @x3 @x4 @x5)))
    :qid lemma_Pulse.C.Types.Union.union_set_field_same))
  :named lemma_Pulse.C.Types.Union.union_set_field_same))
; Lemma: Pulse.C.Types.Union.union_set_field_unknown
;;; Fact-ids: Name Pulse.C.Types.Union.union_set_field_unknown; Namespace Pulse.C.Types.Union
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
      (HasType @x4 (Pulse.C.Types.Fields.field_t @x1 @x3)))
     ;; def=Pulse.C.Types.Union.fsti(114,2-114,105); use=Pulse.C.Types.Union.fsti(114,2-114,105)
     (=
      (Pulse.C.Types.Union.union_set_field
       @x0
       @x1
       @x2
       @x3
       @x4
       (Pulse.C.Types.Base.unknown
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
          @x3)
         @x4)
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
          @x3)
         @x4)))
      (Pulse.C.Types.Base.unknown
       (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
       (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3))))
    :pattern
     ((Pulse.C.Types.Union.union_set_field
       @x0
       @x1
       @x2
       @x3
       @x4
       (Pulse.C.Types.Base.unknown
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
          @x3)
         @x4)
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
          @x3)
         @x4))))
    :qid lemma_Pulse.C.Types.Union.union_set_field_unknown))
  :named lemma_Pulse.C.Types.Union.union_set_field_unknown))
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
; refinement kinding
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
;;; Fact-ids: Name Pulse.C.Types.Base.full; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(51,4-51,8); use=Pulse.C.Types.Base.fsti(51,4-51,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
      (HasType @x2 @x0))
     (HasType (Pulse.C.Types.Base.full @x0 @x1 @x2) Prims.prop))
    :pattern ((Pulse.C.Types.Base.full @x0 @x1 @x2))
    :qid typing_Pulse.C.Types.Base.full))
  :named typing_Pulse.C.Types.Base.full))
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)











; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (field: Pulse.C.Types.Fields.field_t fields)
;   (v: fields.fd_type field).
;   fields.fd_def field /\
;   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;       fields.fd_typedef field == pure_result ==>
;       (forall (any_result: Prims.prop).
;           Pulse.C.Types.Base.full (fields.fd_typedef field) v == any_result ==> fields.fd_def field)
;   ) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.C.Types.Base.full (fields.fd_typedef field) v /\
;       (forall (pure_result: Prims.unit).
;           Pulse.C.Types.Base.full (Pulse.C.Types.Union.union0 tn n fields)
;             (Pulse.C.Types.Union.union_set_field tn n fields field v) ==>
;           p pure_result) ==>
;       (forall (any_result: Pulse.C.Types.Union.union_t0 tn n fields).
;           Pulse.C.Types.Union.union_set_field tn n fields field v == any_result ==>
;           Pulse.C.Types.Union.union_get_case (Pulse.C.Types.Union.union_set_field tn
;                 n
;                 fields
;                 field
;                 v) ==
;           FStar.Pervasives.Native.Some field /\
;           (forall (pure_result: Prims.unit).
;               (Pulse.C.Types.Base.full (Pulse.C.Types.Union.union0 tn n fields)
;                   (Pulse.C.Types.Union.union_set_field tn n fields field v) <==>
;                 Pulse.C.Types.Base.full (fields.fd_typedef field)
;                   (Pulse.C.Types.Union.union_get_field (Pulse.C.Types.Union.union_set_field tn
;                           n
;                           fields
;                           field
;                           v)
;                       field)) ==>
;               p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let full_union_set_field_intro’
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
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType
        @x5
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
          @x3)
         @x4)))
      ;; def=Prims.fst(373,4-409,97); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(208,2-208,56)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(208,2-208,56)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
           @x3)
          @x4)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(208,2-208,56)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType
            @x6
            (Pulse.C.Types.Base.typedef
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
               @x3)
              @x4)))
           ;; def=Pulse.C.Types.Base.fsti(51,22-51,24); use=Pulse.C.Types.Union.fsti(208,2-208,56)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
              @x3)
             @x4)
            @x6))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(208,2-208,56)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 Prims.prop)
              ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.C.Types.Union.fsti(208,2-208,56)
              (=
               (Pulse.C.Types.Base.full
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                  @x3)
                 @x4)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                   @x1)
                  @x3)
                 @x4)
                @x5)
               @x7))
             ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(208,2-208,56)
             (or
              label_2
              ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(208,2-208,56)
              (BoxBool_proj_0
               (ApplyTT
                (ApplyTT
                 (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
                 @x3)
                @x4))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.C.Types.Union.fsti(204,12-204,46); use=Pulse.C.Types.Union.fsti(208,2-208,56)
           (Valid
            ;; def=Pulse.C.Types.Union.fsti(204,12-204,46); use=Pulse.C.Types.Union.fsti(208,2-208,56)
            (Pulse.C.Types.Base.full
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
               @x3)
              @x4)
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
               @x3)
              @x4)
             @x5))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(208,2-208,56)
           (forall ((@x7 Term))
            (! (implies
              (and
               (or label_3 (HasType @x7 Prims.unit))
               ;; def=Pulse.C.Types.Union.fsti(205,11-207,3); use=Pulse.C.Types.Union.fsti(208,2-208,56)
               (or
                label_4
                ;; def=Pulse.C.Types.Union.fsti(205,11-207,3); use=Pulse.C.Types.Union.fsti(208,2-208,56)
                (Valid
                 ;; def=Pulse.C.Types.Union.fsti(205,11-207,3); use=Pulse.C.Types.Union.fsti(208,2-208,56)
                 (Pulse.C.Types.Base.full
                  (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
                  (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
                  (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5)))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(208,2-208,56)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(208,2-208,56)
               (ApplyTT @x6 @x7)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(208,2-208,56)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(208,2-208,56)
                (ApplyTT @x6 @x7)))
             :qid @query.4)))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(208,2-208,56)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
              ;; def=Pulse.C.Types.Union.fsti(187,3-208,50); use=Pulse.C.Types.Union.fsti(208,2-208,56)
              (= (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5) @x7))
             ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(208,2-208,12)
             (and
              ;; def=Pulse.C.Types.Union.fsti(190,12-190,44); use=Pulse.C.Types.Union.fsti(208,2-208,12)
              (or
               label_5
               ;; def=Pulse.C.Types.Union.fsti(190,12-190,44); use=Pulse.C.Types.Union.fsti(208,2-208,12)
               (=
                (Pulse.C.Types.Union.union_get_case
                 @x0
                 @x1
                 @x2
                 @x3
                 (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5))
                (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x1 @x3) @x4)))
              ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(208,2-208,12)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.unit)
                  ;; def=Pulse.C.Types.Union.fsti(191,11-193,3); use=Pulse.C.Types.Union.fsti(208,2-208,12)
                  (iff
                   ;; def=Pulse.C.Types.Union.fsti(192,4-192,31); use=Pulse.C.Types.Union.fsti(208,2-208,12)
                   (Valid
                    ;; def=Pulse.C.Types.Union.fsti(192,4-192,31); use=Pulse.C.Types.Union.fsti(208,2-208,12)
                    (Pulse.C.Types.Base.full
                     (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
                     (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
                     (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5)))
                   ;; def=Pulse.C.Types.Union.fsti(192,37-192,93); use=Pulse.C.Types.Union.fsti(208,2-208,12)
                   (Valid
                    ;; def=Pulse.C.Types.Union.fsti(192,37-192,93); use=Pulse.C.Types.Union.fsti(208,2-208,12)
                    (Pulse.C.Types.Base.full
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                        @x1)
                       @x3)
                      @x4)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                        @x1)
                       @x3)
                      @x4)
                     (Pulse.C.Types.Union.union_get_field
                      @x0
                      @x1
                      @x2
                      @x3
                      (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5)
                      @x4)))))
                 ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(208,2-208,12)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(208,2-208,12)
                  (ApplyTT @x6 @x8)))
                :qid @query.6))))
            :qid @query.5)))
         :qid @query.3))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Union.full_union_set_field_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)






; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (field: Pulse.C.Types.Fields.field_t fields)
;   (v: fields.fd_type field).
;   (forall (_:
;       Prims.squash (Pulse.C.Types.Base.full (Pulse.C.Types.Union.union0 tn n fields)
;             (Pulse.C.Types.Union.union_set_field tn n fields field v))).
;       (* - Could not prove post-condition *) fields.fd_def field) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.C.Types.Base.full (Pulse.C.Types.Union.union0 tn n fields)
;         (Pulse.C.Types.Union.union_set_field tn n fields field v) /\
;       (forall (pure_result: Prims.unit).
;           Pulse.C.Types.Base.full (fields.fd_typedef field) v ==> p pure_result) ==>
;       (forall (any_result: Pulse.C.Types.Union.union_t0 tn n fields).
;           Pulse.C.Types.Union.union_set_field tn n fields field v == any_result ==>
;           Pulse.C.Types.Union.union_get_case (Pulse.C.Types.Union.union_set_field tn
;                 n
;                 fields
;                 field
;                 v) ==
;           FStar.Pervasives.Native.Some field /\
;           (forall (pure_result: Prims.unit).
;               (Pulse.C.Types.Base.full (Pulse.C.Types.Union.union0 tn n fields)
;                   (Pulse.C.Types.Union.union_set_field tn n fields field v) <==>
;                 Pulse.C.Types.Base.full (fields.fd_typedef field)
;                   (Pulse.C.Types.Union.union_get_field (Pulse.C.Types.Union.union_set_field tn
;                           n
;                           fields
;                           field
;                           v)
;                       field)) ==>
;               p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let full_union_set_field_elim’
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
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType
        @x5
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
          @x3)
         @x4)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.C.Types.Union.fsti(224,2-224,56); use=Pulse.C.Types.Union.fsti(224,2-224,56)
       (forall ((@x6 Term))
        (! (implies
          (HasType
           @x6
           (Prims.squash
            (Pulse.C.Types.Base.full
             (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
             (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
             (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5))))
          ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(221,11-223,3)
          (or
           label_1
           ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(224,2-224,56)
           (BoxBool_proj_0
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
              @x3)
             @x4))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.C.Types.Union.fsti(218,12-220,3); use=Pulse.C.Types.Union.fsti(224,2-224,56)
           (Valid
            ;; def=Pulse.C.Types.Union.fsti(218,12-220,3); use=Pulse.C.Types.Union.fsti(224,2-224,56)
            (Pulse.C.Types.Base.full
             (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
             (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
             (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(224,2-224,56)
           (forall ((@x7 Term))
            (! (implies
              (and
               (or label_2 (HasType @x7 Prims.unit))
               ;; def=Pulse.C.Types.Union.fsti(221,11-223,3); use=Pulse.C.Types.Union.fsti(224,2-224,56)
               (or
                label_3
                ;; def=Pulse.C.Types.Union.fsti(221,11-223,3); use=Pulse.C.Types.Union.fsti(224,2-224,56)
                (Valid
                 ;; def=Pulse.C.Types.Union.fsti(221,11-223,3); use=Pulse.C.Types.Union.fsti(224,2-224,56)
                 (Pulse.C.Types.Base.full
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                     @x1)
                    @x3)
                   @x4)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                     @x1)
                    @x3)
                   @x4)
                  @x5))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(224,2-224,56)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(224,2-224,56)
               (ApplyTT @x6 @x7)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(224,2-224,56)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(224,2-224,56)
                (ApplyTT @x6 @x7)))
             :qid @query.3)))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(224,2-224,56)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
              ;; def=Pulse.C.Types.Union.fsti(187,3-224,50); use=Pulse.C.Types.Union.fsti(224,2-224,56)
              (= (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5) @x7))
             ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(224,2-224,12)
             (and
              ;; def=Pulse.C.Types.Union.fsti(190,12-190,44); use=Pulse.C.Types.Union.fsti(224,2-224,12)
              (or
               label_4
               ;; def=Pulse.C.Types.Union.fsti(190,12-190,44); use=Pulse.C.Types.Union.fsti(224,2-224,12)
               (=
                (Pulse.C.Types.Union.union_get_case
                 @x0
                 @x1
                 @x2
                 @x3
                 (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5))
                (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x1 @x3) @x4)))
              ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(224,2-224,12)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.unit)
                  ;; def=Pulse.C.Types.Union.fsti(191,11-193,3); use=Pulse.C.Types.Union.fsti(224,2-224,12)
                  (iff
                   ;; def=Pulse.C.Types.Union.fsti(192,4-192,31); use=Pulse.C.Types.Union.fsti(224,2-224,12)
                   (Valid
                    ;; def=Pulse.C.Types.Union.fsti(192,4-192,31); use=Pulse.C.Types.Union.fsti(224,2-224,12)
                    (Pulse.C.Types.Base.full
                     (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
                     (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
                     (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5)))
                   ;; def=Pulse.C.Types.Union.fsti(192,37-192,93); use=Pulse.C.Types.Union.fsti(224,2-224,12)
                   (Valid
                    ;; def=Pulse.C.Types.Union.fsti(192,37-192,93); use=Pulse.C.Types.Union.fsti(224,2-224,12)
                    (Pulse.C.Types.Base.full
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                        @x1)
                       @x3)
                      @x4)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                        @x1)
                       @x3)
                      @x4)
                     (Pulse.C.Types.Union.union_get_field
                      @x0
                      @x1
                      @x2
                      @x3
                      (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5)
                      @x4)))))
                 ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(224,2-224,12)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(224,2-224,12)
                  (ApplyTT @x6 @x8)))
                :qid @query.5))))
            :qid @query.4)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Union.full_union_set_field_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.C.Types.Base.full@tok () Term)
; td: typedef t -> x: t -> Prims.prop
(declare-fun Tm_arrow_5c5ad7f2ec6cde092f42eacbe0bc9225 () Term)
; interpretation_Tm_arrow_5c5ad7f2ec6cde092f42eacbe0bc9225
;;; Fact-ids: Name Pulse.C.Types.Base.fractionable; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(36,19-36,58); use=Pulse.C.Types.Base.fsti(36,22-36,58)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_5c5ad7f2ec6cde092f42eacbe0bc9225)
     (and
      ;; def=Pulse.C.Types.Base.fsti(36,19-36,58); use=Pulse.C.Types.Base.fsti(36,22-36,58)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Pulse.C.Types.Base.typedef @x1))
          (HasType @x3 @x1))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid Pulse.C.Types.Base_interpretation_Tm_arrow_5c5ad7f2ec6cde092f42eacbe0bc9225.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.Base.fsti(36,19-36,58); use=Pulse.C.Types.Base.fsti(36,22-36,58)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.C.Types.Base_interpretation_Tm_arrow_5c5ad7f2ec6cde092f42eacbe0bc9225.2))
      ;; def=Pulse.C.Types.Base.fsti(36,19-36,58); use=Pulse.C.Types.Base.fsti(36,22-36,58)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (Pulse.C.Types.Base.typedef @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.C.Types.Base_interpretation_Tm_arrow_5c5ad7f2ec6cde092f42eacbe0bc9225.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_5c5ad7f2ec6cde092f42eacbe0bc9225))
    :qid Pulse.C.Types.Base_interpretation_Tm_arrow_5c5ad7f2ec6cde092f42eacbe0bc9225))
  :named Pulse.C.Types.Base_interpretation_Tm_arrow_5c5ad7f2ec6cde092f42eacbe0bc9225))
; function token typing
;;; Fact-ids: Name Pulse.C.Types.Base.full; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(51,4-51,8); use=Pulse.C.Types.Base.fsti(51,4-51,8)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Pulse.C.Types.Base.full@tok Tm_arrow_5c5ad7f2ec6cde092f42eacbe0bc9225))
     ;; def=Pulse.C.Types.Base.fsti(51,4-51,8); use=Pulse.C.Types.Base.fsti(51,4-51,8)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT Pulse.C.Types.Base.full@tok @x1) @x2) @x3)
        (Pulse.C.Types.Base.full @x1 @x2 @x3))
       :pattern ((Pulse.C.Types.Base.full @x1 @x2 @x3))
       :qid function_token_typing_Pulse.C.Types.Base.full.1)))
    :pattern ((ApplyTT @x0 Pulse.C.Types.Base.full@tok))
    :qid function_token_typing_Pulse.C.Types.Base.full))
  :named function_token_typing_Pulse.C.Types.Base.full))
; kinding_Tm_arrow_5c5ad7f2ec6cde092f42eacbe0bc9225
;;; Fact-ids: Name Pulse.C.Types.Base.fractionable; Namespace Pulse.C.Types.Base
(assert
 (! (HasType Tm_arrow_5c5ad7f2ec6cde092f42eacbe0bc9225 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_5c5ad7f2ec6cde092f42eacbe0bc9225))
; Name-token correspondence
;;; Fact-ids: Name Pulse.C.Types.Base.full; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(51,4-51,8); use=Pulse.C.Types.Base.fsti(51,4-51,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT Pulse.C.Types.Base.full@tok @x0) @x1) @x2)
     (Pulse.C.Types.Base.full @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT Pulse.C.Types.Base.full@tok @x0) @x1) @x2))
    :qid token_correspondence_Pulse.C.Types.Base.full))
  :named token_correspondence_Pulse.C.Types.Base.full))
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)






; v: fields.fd_type field -> prop
(declare-fun Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b (Term Term Term) Term)
; kinding_Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,44-24,55); use=Pulse.C.Types.Union.fsti(239,2-240,80)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b))
  :named kinding_Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,44-24,55); use=Pulse.C.Types.Union.fsti(239,2-240,80)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b @x2 @x3 @x4)))
    :qid Pulse.C.Types.Union_pre_typing_Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b))
  :named Pulse.C.Types.Union_pre_typing_Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b))
; interpretation_Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,44-24,55); use=Pulse.C.Types.Union.fsti(239,2-240,80)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b @x1 @x2 @x3))
     (and
      ;; def=Pulse.C.Types.Fields.fsti(24,44-24,55); use=Pulse.C.Types.Union.fsti(239,2-240,80)
      (forall ((@x4 Term))
       (! (implies
         (HasType
          @x4
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
            @x2)
           @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.C.Types.Union_interpretation_Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b @x1 @x2 @x3)))
    :qid Pulse.C.Types.Union_interpretation_Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b))
  :named Pulse.C.Types.Union_interpretation_Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b))








; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.C.Types.Base.full@tok))
  :named @kick_partial_app_69c1c500e3800a2c123bf93af24bf97f))









; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (field: Pulse.C.Types.Fields.field_t fields)
;   (v: fields.fd_type field).
;   (forall (_: Prims.squash Prims.l_True). (* - Could not prove post-condition *) fields.fd_def field
;   ) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (Pulse.C.Types.Base.full (Pulse.C.Types.Union.union0 tn n fields)
;               (Pulse.C.Types.Union.union_set_field tn n fields field v) <==>
;             Pulse.C.Types.Base.full (fields.fd_typedef field) v) ==>
;           p pure_result) ==>
;       fields.fd_def field /\
;       (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;           fields.fd_typedef field == pure_result ==>
;           (forall (any_result: (v: fields.fd_type field -> Prims.prop)).
;               Pulse.C.Types.Base.full (fields.fd_typedef field) == any_result ==>
;               (forall (pure_result: Prims.unit).
;                   (Pulse.C.Types.Base.full (fields.fd_typedef field) v ==>
;                     Pulse.C.Types.Base.full (Pulse.C.Types.Union.union0 tn n fields)
;                       (Pulse.C.Types.Union.union_set_field tn n fields field v)) ==>
;                   fields.fd_def field /\
;                   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;                       fields.fd_typedef field == pure_result ==>
;                       (forall (any_result: (v: fields.fd_type field -> Prims.prop)).
;                           Pulse.C.Types.Base.full (fields.fd_typedef field) == any_result ==>
;                           (forall (pure_result: Prims.unit).
;                               (Pulse.C.Types.Base.full (Pulse.C.Types.Union.union0 tn n fields)
;                                   (Pulse.C.Types.Union.union_set_field tn n fields field v) ==>
;                                 Pulse.C.Types.Base.full (fields.fd_typedef field) v) ==>
;                               p pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let full_union_set_field’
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
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType
        @x5
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
          @x3)
         @x4)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.C.Types.Union.fsti(239,2-240,80); use=Pulse.C.Types.Union.fsti(239,2-240,80)
       (forall ((@x6 Term))
        (! (implies
          (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(235,11-237,3)
          (or
           label_1
           ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(239,2-240,80)
           (BoxBool_proj_0
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
              @x3)
             @x4))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(239,2-240,80)
           (forall ((@x7 Term))
            (! (implies
              (and
               (or label_2 (HasType @x7 Prims.unit))
               ;; def=Pulse.C.Types.Union.fsti(235,11-237,3); use=Pulse.C.Types.Union.fsti(239,2-240,80)
               (or
                label_3
                ;; def=Pulse.C.Types.Union.fsti(235,11-237,3); use=Pulse.C.Types.Union.fsti(239,2-240,80)
                (iff
                 ;; def=Pulse.C.Types.Union.fsti(236,4-236,67); use=Pulse.C.Types.Union.fsti(239,2-240,80)
                 (Valid
                  ;; def=Pulse.C.Types.Union.fsti(236,4-236,67); use=Pulse.C.Types.Union.fsti(239,2-240,80)
                  (Pulse.C.Types.Base.full
                   (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
                   (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
                   (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5)))
                 ;; def=Pulse.C.Types.Union.fsti(236,73-236,105); use=Pulse.C.Types.Union.fsti(239,2-240,80)
                 (Valid
                  ;; def=Pulse.C.Types.Union.fsti(236,73-236,105); use=Pulse.C.Types.Union.fsti(239,2-240,80)
                  (Pulse.C.Types.Base.full
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                      @x1)
                     @x3)
                    @x4)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                      @x1)
                     @x3)
                    @x4)
                   @x5)))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(239,2-240,80)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(239,2-240,80)
               (ApplyTT @x6 @x7)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(239,2-240,80)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(239,2-240,80)
                (ApplyTT @x6 @x7)))
             :qid @query.3)))
          ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(239,27-239,53)
          (and
           ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(239,27-239,53)
           (or
            label_4
            ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(239,27-239,53)
            (BoxBool_proj_0
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
               @x3)
              @x4)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(239,27-239,53)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType
                @x7
                (Pulse.C.Types.Base.typedef
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                    @x1)
                   @x3)
                  @x4)))
               ;; def=Pulse.C.Types.Base.fsti(51,22-51,24); use=Pulse.C.Types.Union.fsti(239,2-240,80)
               (=
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                   @x1)
                  @x3)
                 @x4)
                @x7))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(239,2-240,80)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 (Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b @x1 @x3 @x4))
                  ;; def=FStar.Classical.fsti(49,8-49,9); use=Pulse.C.Types.Union.fsti(239,2-240,80)
                  (=
                   (ApplyTT
                    (ApplyTT
                     Pulse.C.Types.Base.full@tok
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                        @x1)
                       @x3)
                      @x4))
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                       @x1)
                      @x3)
                     @x4))
                   @x8))
                 ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(239,12-239,25)
                 (forall ((@x9 Term))
                  (! (implies
                    (and
                     (HasType @x9 Prims.unit)
                     ;; def=FStar.Classical.fsti(52,12-52,25); use=Pulse.C.Types.Union.fsti(239,12-239,25)
                     (implies
                      ;; def=FStar.Classical.fsti(52,13-52,16); use=Pulse.C.Types.Union.fsti(239,12-239,25)
                      (Valid
                       ;; def=FStar.Classical.fsti(52,13-52,16); use=Pulse.C.Types.Union.fsti(239,12-239,25)
                       (Pulse.C.Types.Base.full
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                           @x1)
                          @x3)
                         @x4)
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                           @x1)
                          @x3)
                         @x4)
                        @x5))
                      ;; def=Pulse.C.Types.Union.fsti(205,11-207,3); use=Pulse.C.Types.Union.fsti(239,12-239,25)
                      (Valid
                       ;; def=Pulse.C.Types.Union.fsti(205,11-207,3); use=Pulse.C.Types.Union.fsti(239,12-239,25)
                       (Pulse.C.Types.Base.full
                        (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
                        (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
                        (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5)))))
                    ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(240,27-240,52)
                    (and
                     ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(240,27-240,52)
                     (or
                      label_5
                      ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(240,27-240,52)
                      (BoxBool_proj_0
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                          @x1)
                         @x3)
                        @x4)))
                     ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(240,27-240,52)
                     (forall ((@x10 Term))
                      (! (implies
                        (and
                         (HasType
                          @x10
                          (Pulse.C.Types.Base.typedef
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                              @x1)
                             @x3)
                            @x4)))
                         ;; def=Pulse.C.Types.Base.fsti(51,22-51,24); use=Pulse.C.Types.Union.fsti(239,2-240,80)
                         (=
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                             @x1)
                            @x3)
                           @x4)
                          @x10))
                        ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(239,2-240,80)
                        (forall ((@x11 Term))
                         (! (implies
                           (and
                            (HasType @x11 (Tm_arrow_f9bf00dc83f8cb2644a7ed0a8906f41b @x1 @x3 @x4))
                            ;; def=FStar.Classical.fsti(49,11-49,12); use=Pulse.C.Types.Union.fsti(239,2-240,80)
                            (=
                             (ApplyTT
                              (ApplyTT
                               Pulse.C.Types.Base.full@tok
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                  @x1)
                                 @x3)
                                @x4))
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                 @x1)
                                @x3)
                               @x4))
                             @x11))
                           ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(240,12-240,25)
                           (forall ((@x12 Term))
                            (! (implies
                              (and
                               (HasType @x12 Prims.unit)
                               ;; def=FStar.Classical.fsti(52,12-52,25); use=Pulse.C.Types.Union.fsti(240,12-240,25)
                               (implies
                                ;; def=Pulse.C.Types.Union.fsti(218,12-220,3); use=Pulse.C.Types.Union.fsti(240,12-240,25)
                                (Valid
                                 ;; def=Pulse.C.Types.Union.fsti(218,12-220,3); use=Pulse.C.Types.Union.fsti(240,12-240,25)
                                 (Pulse.C.Types.Base.full
                                  (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
                                  (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)
                                  (Pulse.C.Types.Union.union_set_field @x0 @x1 @x2 @x3 @x4 @x5)))
                                ;; def=FStar.Classical.fsti(52,21-52,24); use=Pulse.C.Types.Union.fsti(240,12-240,25)
                                (Valid
                                 ;; def=FStar.Classical.fsti(52,21-52,24); use=Pulse.C.Types.Union.fsti(240,12-240,25)
                                 (Pulse.C.Types.Base.full
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                     @x1)
                                    @x3)
                                   @x4)
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                     @x1)
                                    @x3)
                                   @x4)
                                  @x5))))
                              ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(240,12-240,25)
                              (Valid
                               ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Union.fsti(240,12-240,25)
                               (ApplyTT @x6 @x12)))
                             :qid @query.9)))
                          :qid @query.8)))
                       :qid @query.7))))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Union.full_union_set_field, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.C.Types.Base.null (Term Term) Term)
(declare-fun Pulse.C.Types.Base.null_gen (Universe Term) Term)
(declare-fun Pulse.C.Types.Base.ptr (Term Term) Term)
(declare-fun Pulse.C.Types.Base.ptr_gen (Universe Term) Term)
(declare-fun Pulse.C.Types.Base.ref (Term Term) Term)
(declare-fun Tm_refine_f507d7736cb5cac1eb16032a71f8287a (Term Term) Term)
; Equation for Pulse.C.Types.Base.null
;;; Fact-ids: Name Pulse.C.Types.Base.null; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(113,4-113,8); use=Pulse.C.Types.Base.fsti(113,4-113,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.C.Types.Base.null @x0 @x1) (Pulse.C.Types.Base.null_gen U_zero @x0))
    :pattern ((Pulse.C.Types.Base.null @x0 @x1))
    :qid equation_Pulse.C.Types.Base.null))
  :named equation_Pulse.C.Types.Base.null))
; Equation for Pulse.C.Types.Base.ptr
;;; Fact-ids: Name Pulse.C.Types.Base.ptr; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(111,4-111,7); use=Pulse.C.Types.Base.fsti(111,4-111,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.C.Types.Base.ptr @x0 @x1) (Pulse.C.Types.Base.ptr_gen U_zero @x0))
    :pattern ((Pulse.C.Types.Base.ptr @x0 @x1))
    :qid equation_Pulse.C.Types.Base.ptr))
  :named equation_Pulse.C.Types.Base.ptr))
; Equation for Pulse.C.Types.Base.ref
;;; Fact-ids: Name Pulse.C.Types.Base.ref; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(116,4-116,7); use=Pulse.C.Types.Base.fsti(116,4-116,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.C.Types.Base.ref @x0 @x1) (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x0 @x1))
    :pattern ((Pulse.C.Types.Base.ref @x0 @x1))
    :qid equation_Pulse.C.Types.Base.ref))
  :named equation_Pulse.C.Types.Base.ref))
; haseq for Tm_refine_f507d7736cb5cac1eb16032a71f8287a
;;; Fact-ids: Name Pulse.C.Types.Base.ref; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(116,49-116,81); use=Pulse.C.Types.Base.fsti(116,49-116,81)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Pulse.C.Types.Base.ptr @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x0 @x1))))
    :qid haseqTm_refine_f507d7736cb5cac1eb16032a71f8287a))
  :named haseqTm_refine_f507d7736cb5cac1eb16032a71f8287a))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.Base.ref; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(116,49-116,81); use=Pulse.C.Types.Base.fsti(116,49-116,81)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.C.Types.Base.ptr @x2 @x3))
      ;; def=Pulse.C.Types.Base.fsti(116,62-116,78); use=Pulse.C.Types.Base.fsti(116,62-116,78)
      (not
       ;; def=Pulse.C.Types.Base.fsti(116,64-116,78); use=Pulse.C.Types.Base.fsti(116,64-116,78)
       (= @x1 (Pulse.C.Types.Base.null @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f507d7736cb5cac1eb16032a71f8287a))
  :named refinement_interpretation_Tm_refine_f507d7736cb5cac1eb16032a71f8287a))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Base.ref; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(116,49-116,81); use=Pulse.C.Types.Base.fsti(116,49-116,81)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f507d7736cb5cac1eb16032a71f8287a))
  :named refinement_kinding_Tm_refine_f507d7736cb5cac1eb16032a71f8287a))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.null; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(113,4-113,8); use=Pulse.C.Types.Base.fsti(113,4-113,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.C.Types.Base.typedef @x0)))
     (HasType (Pulse.C.Types.Base.null @x0 @x1) (Pulse.C.Types.Base.ptr @x0 @x1)))
    :pattern ((Pulse.C.Types.Base.null @x0 @x1))
    :qid typing_Pulse.C.Types.Base.null))
  :named typing_Pulse.C.Types.Base.null))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.null_gen; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(91,4-91,12); use=Pulse.C.Types.Base.fsti(91,4-91,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.C.Types.Base.null_gen @u0 @x1) (Pulse.C.Types.Base.ptr_gen @u0 @x1)))
    :pattern ((Pulse.C.Types.Base.null_gen @u0 @x1))
    :qid typing_Pulse.C.Types.Base.null_gen))
  :named typing_Pulse.C.Types.Base.null_gen))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.ptr; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(111,4-111,7); use=Pulse.C.Types.Base.fsti(111,4-111,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.C.Types.Base.typedef @x0)))
     (HasType (Pulse.C.Types.Base.ptr @x0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.C.Types.Base.ptr @x0 @x1))
    :qid typing_Pulse.C.Types.Base.ptr))
  :named typing_Pulse.C.Types.Base.ptr))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.ptr_gen; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,4-89,11); use=Pulse.C.Types.Base.fsti(89,4-89,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.C.Types.Base.ptr_gen @u0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.C.Types.Base.ptr_gen @u0 @x1))
    :qid typing_Pulse.C.Types.Base.ptr_gen))
  :named typing_Pulse.C.Types.Base.ptr_gen))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.ref; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(116,4-116,7); use=Pulse.C.Types.Base.fsti(116,4-116,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.C.Types.Base.typedef @x0)))
     (HasType (Pulse.C.Types.Base.ref @x0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.C.Types.Base.ref @x0 @x1))
    :qid typing_Pulse.C.Types.Base.ref))
  :named typing_Pulse.C.Types.Base.ref))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)





; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (r': Pulse.C.Types.Base.ref td') (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   t' == fields.fd_type field ==>
;   fields.fd_def field /\
;   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;       fields.fd_typedef field == pure_result ==> fields.fd_type field == t')
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Union.has_union_field_prop’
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
   ;; def=Pulse.C.Types.Union.fsti(254,0-270,6); use=Pulse.C.Types.Union.fsti(254,0-270,6)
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
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType
        @x4
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)))
       (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x6 (Tm_type U_zero))
       (HasType @x7 (Pulse.C.Types.Base.typedef @x6))
       (HasType @x8 (Pulse.C.Types.Base.ref @x6 @x7))
       (HasType @x9 Prims.unit)
       ;; def=Pulse.C.Types.Union.fsti(268,6-268,32); use=Pulse.C.Types.Union.fsti(268,6-268,32)
       (=
        @x6
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
          @x3)
         @x5)))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(269,20-269,30)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(269,20-269,30)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(269,20-269,30)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
           @x3)
          @x5)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(269,20-269,30)
       (forall ((@x10 Term))
        (! (implies
          (and
           (HasType
            @x10
            (Pulse.C.Types.Base.typedef
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
               @x3)
              @x5)))
           ;; def=Pulse.C.Types.Union.fsti(262,9-269,36); use=Pulse.C.Types.Union.fsti(269,6-269,36)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
              @x3)
             @x5)
            @x10))
          ;; def=Pulse.C.Types.Union.fsti(261,4-261,6); use=Pulse.C.Types.Union.fsti(269,13-269,36)
          (or
           label_2
           ;; def=Pulse.C.Types.Union.fsti(261,4-261,6); use=Pulse.C.Types.Union.fsti(269,13-269,36)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
              @x3)
             @x5)
            @x6)))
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

; QUERY ID: (Pulse.C.Types.Union.has_union_field_prop, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty (Term Term) Term)
(declare-fun Pulse.C.Types.Fields.nonempty_field_description_t (Term) Term)
(declare-fun Tm_refine_4bf7b7074f7973c969c3671e7e41fecf (Term Term) Term)
(declare-fun Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca (Term) Term)
; Equation for Pulse.C.Types.Fields.nonempty_field_description_t
;;; Fact-ids: Name Pulse.C.Types.Fields.nonempty_field_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(28,4-28,32); use=Pulse.C.Types.Fields.fsti(28,4-28,32)
  (forall ((@x0 Term))
   (! (=
     (Pulse.C.Types.Fields.nonempty_field_description_t @x0)
     (Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca @x0))
    :pattern ((Pulse.C.Types.Fields.nonempty_field_description_t @x0))
    :qid equation_Pulse.C.Types.Fields.nonempty_field_description_t))
  :named equation_Pulse.C.Types.Fields.nonempty_field_description_t))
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
; haseq for Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca
;;; Fact-ids: Name Pulse.C.Types.Fields.nonempty_field_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(29,2-29,54); use=Pulse.C.Types.Fields.fsti(29,2-29,54)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca @x0)))
     (Valid (Prims.hasEq (U_succ U_zero) (Pulse.C.Types.Fields.field_description_t @x0))))
    :pattern
     ((Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca @x0))))
    :qid haseqTm_refine_f0ed65da7f373e78901df8b6e1dec4ca))
  :named haseqTm_refine_f0ed65da7f373e78901df8b6e1dec4ca))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
;;; Fact-ids: Name Pulse.C.Types.Fields.nonempty_field_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(29,2-29,54); use=Pulse.C.Types.Fields.fsti(29,2-29,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca @x2))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.C.Types.Fields.field_description_t @x2))
      ;; def=Pulse.C.Types.Fields.fsti(29,31-29,51); use=Pulse.C.Types.Fields.fsti(29,31-29,51)
      (=
       (Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty @x2 @x1)
       (BoxBool false))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca @x2)))
    :qid refinement_interpretation_Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca))
  :named refinement_interpretation_Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca))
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
;;; Fact-ids: Name Pulse.C.Types.Fields.nonempty_field_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(29,2-29,54); use=Pulse.C.Types.Fields.fsti(29,2-29,54)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca @x0) (Tm_type (U_succ U_zero)))
    :pattern ((HasType (Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca @x0) (Tm_type (U_succ U_zero))))
    :qid refinement_kinding_Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca))
  :named refinement_kinding_Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca))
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
;;; Fact-ids: Name Pulse.C.Types.Fields.nonempty_field_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(28,4-28,32); use=Pulse.C.Types.Fields.fsti(28,4-28,32)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (Tm_type U_zero))
     (HasType (Pulse.C.Types.Fields.nonempty_field_description_t @x0) (Tm_type (U_succ U_zero))))
    :pattern ((Pulse.C.Types.Fields.nonempty_field_description_t @x0))
    :qid typing_Pulse.C.Types.Fields.nonempty_field_description_t))
  :named typing_Pulse.C.Types.Fields.nonempty_field_description_t))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_e558333ac4ede30df92b871b032f02dd (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(300,20-300,44); use=Pulse.C.Types.Union.fsti(300,2-300,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e558333ac4ede30df92b871b032f02dd @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e558333ac4ede30df92b871b032f02dd @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e558333ac4ede30df92b871b032f02dd))
  :named refinement_kinding_Tm_refine_e558333ac4ede30df92b871b032f02dd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(300,20-300,44); use=Pulse.C.Types.Union.fsti(300,2-300,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e558333ac4ede30df92b871b032f02dd @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Union.fsti(300,21-300,29); use=Pulse.C.Types.Union.fsti(300,2-300,11)
      (= @x2 @x3)
      ;; def=Pulse.C.Types.Union.fsti(300,33-300,43); use=Pulse.C.Types.Union.fsti(300,2-300,11)
      (= @x4 @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e558333ac4ede30df92b871b032f02dd @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e558333ac4ede30df92b871b032f02dd))
  :named refinement_interpretation_Tm_refine_e558333ac4ede30df92b871b032f02dd))
; haseq for Tm_refine_e558333ac4ede30df92b871b032f02dd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(300,20-300,44); use=Pulse.C.Types.Union.fsti(300,2-300,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e558333ac4ede30df92b871b032f02dd @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e558333ac4ede30df92b871b032f02dd @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e558333ac4ede30df92b871b032f02dd))
  :named haseqTm_refine_e558333ac4ede30df92b871b032f02dd))

; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t1: Type0) (td1: Pulse.C.Types.Base.typedef t1)
;   (r1: Pulse.C.Types.Base.ref td1) (t2: Type0) (td2: Pulse.C.Types.Base.typedef t2)
;   (r2: Pulse.C.Types.Base.ref td2).
;   (t1 == t2 ==> t2 == t1) /\
;   (forall (any_result: Prims.prop).
;       (t1 == t2) /\ (td1 == td2) == any_result ==>
;       (forall (any_result: Type0).
;           Prims.squash (t1 == t2 /\ td1 == td2) == any_result ==>
;           (t1 == t2 ==> t2 == t1) /\
;           (forall (_: Prims.squash (t1 == t2 /\ td1 == td2)).
;               (* - Could not prove post-condition *)
;               Pulse.C.Types.Base.ref td2 == Pulse.C.Types.Base.ref td1)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Union.has_union_field_inj’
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
   ;; def=Pulse.C.Types.Union.fsti(287,0-303,105); use=Pulse.C.Types.Union.fsti(287,0-303,105)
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
      (@x11 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType
        @x4
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)))
       (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x6 (Tm_type U_zero))
       (HasType @x7 (Pulse.C.Types.Base.typedef @x6))
       (HasType @x8 (Pulse.C.Types.Base.ref @x6 @x7))
       (HasType @x9 (Tm_type U_zero))
       (HasType @x10 (Pulse.C.Types.Base.typedef @x9))
       (HasType @x11 (Pulse.C.Types.Base.ref @x9 @x10)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Union.fsti(288,8-303,105)
      (and
       (implies
        ;; def=Pulse.C.Types.Union.fsti(300,21-300,29); use=Pulse.C.Types.Union.fsti(300,21-300,29)
        (= @x6 @x9)
        ;; def=Pulse.C.Types.Union.fsti(294,4-297,6); use=Pulse.C.Types.Union.fsti(300,40-300,43)
        (or
         label_1
         ;; def=Pulse.C.Types.Union.fsti(294,4-297,6); use=Pulse.C.Types.Union.fsti(300,40-300,43)
         (= @x9 @x6)))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(288,8-303,105)
       (forall ((@x12 Term))
        (! (implies
          (and
           (HasType @x12 Prims.prop)
           ;; def=Prims.fst(134,13-134,14); use=Pulse.C.Types.Union.fsti(288,8-303,105)
           (=
            (Prims.l_and
             (Prims.eq2 (U_succ U_zero) (Tm_type U_zero) @x6 @x9)
             (Prims.eq2 U_zero (Pulse.C.Types.Base.typedef @x6) @x7 @x10))
            @x12))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(288,8-303,105)
          (forall ((@x13 Term))
           (! (implies
             (and
              (HasType @x13 (Tm_type U_zero))
              ;; def=Pulse.Lib.Core.fsti(457,5-457,6); use=Pulse.C.Types.Union.fsti(288,8-303,105)
              (= (Tm_refine_e558333ac4ede30df92b871b032f02dd @x6 @x9 @x7 @x10) @x13))
             ;; def=Pulse.C.Types.Union.fsti(288,8-303,105); use=Pulse.C.Types.Union.fsti(288,8-303,105)
             (and
              (implies
               ;; def=Pulse.C.Types.Union.fsti(300,21-300,29); use=Pulse.C.Types.Union.fsti(303,14-303,104)
               (= @x6 @x9)
               ;; def=Pulse.C.Types.Union.fsti(294,4-297,6); use=Pulse.C.Types.Union.fsti(300,40-300,43)
               (or
                label_2
                ;; def=Pulse.C.Types.Union.fsti(294,4-297,6); use=Pulse.C.Types.Union.fsti(303,14-303,104)
                (= @x9 @x6)))
              ;; def=Pulse.C.Types.Union.fsti(288,8-303,105); use=Pulse.C.Types.Union.fsti(288,8-303,105)
              (forall ((@x14 Term))
               (! (implies
                 (HasType @x14 (Tm_refine_e558333ac4ede30df92b871b032f02dd @x6 @x9 @x7 @x10))
                 ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Union.fsti(303,98-303,100)
                 (or
                  label_3
                  ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Union.fsti(303,98-303,100)
                  (= (Pulse.C.Types.Base.ref @x9 @x10) (Pulse.C.Types.Base.ref @x6 @x7))))
                :qid @query.3))))
            :qid @query.2)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Union.has_union_field_inj, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Lemma: FStar.Ghost.hide_reveal
;;; Fact-ids: Name FStar.Ghost.hide_reveal; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     ;; def=FStar.Ghost.fsti(58,21-58,43); use=FStar.Ghost.fsti(58,21-58,43)
     (= (FStar.Ghost.hide @u0 @x1 (FStar.Ghost.reveal @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid lemma_FStar.Ghost.hide_reveal))
  :named lemma_FStar.Ghost.hide_reveal))
; Lemma: FStar.Ghost.reveal_hide
;;; Fact-ids: Name FStar.Ghost.reveal_hide; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     ;; def=FStar.Ghost.fsti(60,51-60,73); use=FStar.Ghost.fsti(60,51-60,73)
     (= (FStar.Ghost.reveal @u0 @x1 (FStar.Ghost.hide @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid lemma_FStar.Ghost.reveal_hide))
  :named lemma_FStar.Ghost.reveal_hide))
; free var typing
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Ghost.erased @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid typing_FStar.Ghost.erased))
  :named typing_FStar.Ghost.erased))
; free var typing
;;; Fact-ids: Name FStar.Ghost.hide; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(55,4-55,8); use=FStar.Ghost.fsti(55,4-55,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Ghost.hide @u0 @x1 @x2) (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid typing_FStar.Ghost.hide))
  :named typing_FStar.Ghost.hide))
; free var typing
;;; Fact-ids: Name FStar.Ghost.reveal; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(53,4-53,10); use=FStar.Ghost.fsti(53,4-53,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     (HasType (FStar.Ghost.reveal @u0 @x1 @x2) @x1))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid typing_FStar.Ghost.reveal))
  :named typing_FStar.Ghost.reveal))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_e1aedaf73e6e0ca67fe729074497af8d (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(342,2-342,58); use=Pulse.C.Types.Union.fsti(342,2-342,58)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e1aedaf73e6e0ca67fe729074497af8d))
  :named refinement_kinding_Tm_refine_e1aedaf73e6e0ca67fe729074497af8d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(342,2-342,58); use=Pulse.C.Types.Union.fsti(342,2-342,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.C.Types.Fields.field_t @x3 @x5))
      ;; def=Pulse.C.Types.Union.fsti(342,26-342,56); use=Pulse.C.Types.Union.fsti(342,26-342,56)
      (=
       (Pulse.C.Types.Union.union_get_case
        @x2
        @x3
        @x4
        @x5
        (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x2 @x3 @x4 @x5) @x6))
       (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x3 @x5) @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e1aedaf73e6e0ca67fe729074497af8d))
  :named refinement_interpretation_Tm_refine_e1aedaf73e6e0ca67fe729074497af8d))
; haseq for Tm_refine_e1aedaf73e6e0ca67fe729074497af8d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(342,2-342,58); use=Pulse.C.Types.Union.fsti(342,2-342,58)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero (Pulse.C.Types.Fields.field_t @x1 @x3))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e1aedaf73e6e0ca67fe729074497af8d))
  :named haseqTm_refine_e1aedaf73e6e0ca67fe729074497af8d))












(declare-fun Tm_refine_f4f648aab129e55df8b2d3f907c92428 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(346,20-349,3); use=Pulse.C.Types.Union.fsti(346,2-346,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_f4f648aab129e55df8b2d3f907c92428 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f4f648aab129e55df8b2d3f907c92428 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f4f648aab129e55df8b2d3f907c92428))
  :named refinement_kinding_Tm_refine_f4f648aab129e55df8b2d3f907c92428))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(346,20-349,3); use=Pulse.C.Types.Union.fsti(346,2-346,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f4f648aab129e55df8b2d3f907c92428 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Union.fsti(347,6-347,32); use=Pulse.C.Types.Union.fsti(346,2-346,11)
      (=
       @x2
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
         @x4)
        @x5))
      ;; def=Pulse.C.Types.Union.fsti(348,6-348,36); use=Pulse.C.Types.Union.fsti(346,2-346,11)
      (=
       @x6
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
         @x4)
        @x5))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_f4f648aab129e55df8b2d3f907c92428 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_f4f648aab129e55df8b2d3f907c92428))
  :named refinement_interpretation_Tm_refine_f4f648aab129e55df8b2d3f907c92428))
; haseq for Tm_refine_f4f648aab129e55df8b2d3f907c92428
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(346,20-349,3); use=Pulse.C.Types.Union.fsti(346,2-346,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f4f648aab129e55df8b2d3f907c92428 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f4f648aab129e55df8b2d3f907c92428 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_f4f648aab129e55df8b2d3f907c92428))
  :named haseqTm_refine_f4f648aab129e55df8b2d3f907c92428))






; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field:
;   Pulse.C.Types.Fields.field_t fields
;     {Pulse.C.Types.Union.union_get_case v == FStar.Pervasives.Native.Some field}) (t': Type0)
;   (td': Pulse.C.Types.Base.typedef t') (r': Pulse.C.Types.Base.ref td').
;   (t' == fields.fd_type field ==>
;     fields.fd_def field /\
;     (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;         fields.fd_typedef field == pure_result ==> fields.fd_type field == t')) /\
;   (forall (any_result: Prims.prop).
;       (t' == fields.fd_type field) /\ (td' == fields.fd_typedef field) == any_result ==>
;       (forall (any_result: Type0).
;           Prims.squash (t' == fields.fd_type field /\ td' == fields.fd_typedef field) == any_result ==>
;           (t' == fields.fd_type field ==>
;             fields.fd_def field /\
;             (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;                 fields.fd_typedef field == pure_result ==> fields.fd_type field == t')) /\
;           (forall (_: Prims.squash (t' == fields.fd_type field /\ td' == fields.fd_typedef field)).
;               (* - Could not prove post-condition *)
;               fields.fd_type field == t' /\
;               (forall (any_result: Prims.unit)
;                   (any_result: Pulse.C.Types.Union.union_t0 tn n fields).
;                   v == any_result ==>
;                   Pulse.C.Types.Union.union_get_case v == FStar.Pervasives.Native.Some field))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Union.ghost_union_field_focus’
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
   ;; def=Pulse.C.Types.Union.fsti(335,0-352,108); use=Pulse.C.Types.Union.fsti(335,0-352,108)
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
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x0 @x1 @x2 @x3 @x4))
       (HasType @x7 (Tm_type U_zero))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x7))
       (HasType @x9 (Pulse.C.Types.Base.ref @x7 @x8)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Union.fsti(336,8-352,108)
      (and
       (implies
        ;; def=Pulse.C.Types.Union.fsti(347,6-347,32); use=Pulse.C.Types.Union.fsti(347,6-347,32)
        (=
         @x7
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x6))
        ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(348,20-348,30)
        (and
         ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(348,20-348,30)
         (or
          label_1
          ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(348,20-348,30)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
             @x3)
            @x6)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(348,20-348,30)
         (forall ((@x10 Term))
          (! (implies
            (and
             (HasType
              @x10
              (Pulse.C.Types.Base.typedef
               (ApplyTT
                (ApplyTT
                 (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                 @x3)
                @x6)))
             ;; def=Pulse.C.Types.Union.fsti(344,9-348,36); use=Pulse.C.Types.Union.fsti(348,6-348,36)
             (=
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                 @x1)
                @x3)
               @x6)
              @x10))
            ;; def=Pulse.C.Types.Union.fsti(343,4-343,6); use=Pulse.C.Types.Union.fsti(348,13-348,36)
            (or
             label_2
             ;; def=Pulse.C.Types.Union.fsti(343,4-343,6); use=Pulse.C.Types.Union.fsti(348,13-348,36)
             (=
              (ApplyTT
               (ApplyTT
                (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                @x3)
               @x6)
              @x7)))
           :qid @query.1))))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(336,8-352,108)
       (forall ((@x10 Term))
        (! (implies
          (and
           (HasType @x10 Prims.prop)
           ;; def=Prims.fst(134,13-134,14); use=Pulse.C.Types.Union.fsti(336,8-352,108)
           (=
            (Prims.l_and
             (Prims.eq2
              (U_succ U_zero)
              (Tm_type U_zero)
              @x7
              (ApplyTT
               (ApplyTT
                (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                @x3)
               @x6))
             (Prims.eq2
              U_zero
              (Pulse.C.Types.Base.typedef @x7)
              @x8
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                 @x1)
                @x3)
               @x6)))
            @x10))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(336,8-352,108)
          (forall ((@x11 Term))
           (! (implies
             (and
              (HasType @x11 (Tm_type U_zero))
              ;; def=Pulse.Lib.Core.fsti(457,5-457,6); use=Pulse.C.Types.Union.fsti(336,8-352,108)
              (= (Tm_refine_f4f648aab129e55df8b2d3f907c92428 @x7 @x1 @x3 @x6 @x8) @x11))
             ;; def=Pulse.C.Types.Union.fsti(336,8-352,108); use=Pulse.C.Types.Union.fsti(336,8-352,108)
             (and
              (implies
               ;; def=Pulse.C.Types.Union.fsti(347,6-347,32); use=Pulse.C.Types.Union.fsti(352,14-352,107)
               (=
                @x7
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                  @x3)
                 @x6))
               ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(352,14-352,107)
               (and
                ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(352,14-352,107)
                (or
                 label_3
                 ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(352,14-352,107)
                 (BoxBool_proj_0
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                     @x1)
                    @x3)
                   @x6)))
                ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(352,14-352,107)
                (forall ((@x12 Term))
                 (! (implies
                   (and
                    (HasType
                     @x12
                     (Pulse.C.Types.Base.typedef
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                         @x1)
                        @x3)
                       @x6)))
                    ;; def=Pulse.C.Types.Union.fsti(344,9-348,36); use=Pulse.C.Types.Union.fsti(352,14-352,107)
                    (=
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                        @x1)
                       @x3)
                      @x6)
                     @x12))
                   ;; def=Pulse.C.Types.Union.fsti(343,4-343,6); use=Pulse.C.Types.Union.fsti(346,2-346,11)
                   (or
                    label_4
                    ;; def=Pulse.C.Types.Union.fsti(343,4-343,6); use=Pulse.C.Types.Union.fsti(352,14-352,107)
                    (=
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                        @x1)
                       @x3)
                      @x6)
                     @x7)))
                  :qid @query.4))))
              ;; def=Pulse.C.Types.Union.fsti(336,8-352,108); use=Pulse.C.Types.Union.fsti(336,8-352,108)
              (forall ((@x12 Term))
               (! (implies
                 (HasType @x12 (Tm_refine_f4f648aab129e55df8b2d3f907c92428 @x7 @x1 @x3 @x6 @x8))
                 ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Union.fsti(352,14-352,107)
                 (and
                  ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Union.fsti(352,77-352,79)
                  (or
                   label_5
                   ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Union.fsti(352,77-352,79)
                   (=
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                       @x1)
                      @x3)
                     @x6)
                    @x7))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(352,14-352,107)
                  (forall ((@x13 Term))
                   (! (implies
                     (HasType @x13 Prims.unit)
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(352,14-352,107)
                     (forall ((@x14 Term))
                      (! (implies
                        (and
                         (HasType @x14 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
                         ;; def=Pulse.C.Types.Union.fsti(51,3-340,5); use=Pulse.C.Types.Union.fsti(352,14-352,107)
                         (=
                          (FStar.Ghost.reveal
                           U_zero
                           (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
                           @x4)
                          @x14))
                        ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(352,81-352,96)
                        (or
                         label_6
                         ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(352,81-352,96)
                         (=
                          (Pulse.C.Types.Union.union_get_case
                           @x0
                           @x1
                           @x2
                           @x3
                           (FStar.Ghost.reveal
                            U_zero
                            (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
                            @x4))
                          (FStar.Pervasives.Native.Some
                           U_zero
                           (Pulse.C.Types.Fields.field_t @x1 @x3)
                           @x6))))
                       :qid @query.7)))
                    :qid @query.6))))
                :qid @query.5))))
            :qid @query.3)))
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

; QUERY ID: (Pulse.C.Types.Union.ghost_union_field_focus, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.C.Types.Union.has_union_field (Term Term Term Term Term Term Term Term Term) Term)
(declare-fun Tm_refine_e1aedaf73e6e0ca67fe729074497af8d (Term Term Term Term Term) Term)
; haseq for Tm_refine_e1aedaf73e6e0ca67fe729074497af8d
;;; Fact-ids: Name Pulse.C.Types.Union.ghost_union_field_focus; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(342,2-342,58); use=Pulse.C.Types.Union.fsti(342,2-342,58)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero (Pulse.C.Types.Fields.field_t @x1 @x3))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e1aedaf73e6e0ca67fe729074497af8d))
  :named haseqTm_refine_e1aedaf73e6e0ca67fe729074497af8d))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.Union.ghost_union_field_focus; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(342,2-342,58); use=Pulse.C.Types.Union.fsti(342,2-342,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.C.Types.Fields.field_t @x3 @x5))
      ;; def=Pulse.C.Types.Union.fsti(342,26-342,56); use=Pulse.C.Types.Union.fsti(342,26-342,56)
      (=
       (Pulse.C.Types.Union.union_get_case
        @x2
        @x3
        @x4
        @x5
        (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x2 @x3 @x4 @x5) @x6))
       (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x3 @x5) @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e1aedaf73e6e0ca67fe729074497af8d))
  :named refinement_interpretation_Tm_refine_e1aedaf73e6e0ca67fe729074497af8d))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Union.ghost_union_field_focus; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(342,2-342,58); use=Pulse.C.Types.Union.fsti(342,2-342,58)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e1aedaf73e6e0ca67fe729074497af8d))
  :named refinement_kinding_Tm_refine_e1aedaf73e6e0ca67fe729074497af8d))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Union.has_union_field; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(242,4-242,19); use=Pulse.C.Types.Union.fsti(242,4-242,19)
  (forall
    ((@x0 Term)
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
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
      (HasType
       @x4
       (Pulse.C.Types.Base.ref
        (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
        (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)))
      (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
      (HasType @x6 (Tm_type U_zero))
      (HasType @x7 (Pulse.C.Types.Base.typedef @x6))
      (HasType @x8 (Pulse.C.Types.Base.ref @x6 @x7)))
     (HasType
      (Pulse.C.Types.Union.has_union_field @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      Pulse.Lib.Core.slprop))
    :pattern ((Pulse.C.Types.Union.has_union_field @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_Pulse.C.Types.Union.has_union_field))
  :named typing_Pulse.C.Types.Union.has_union_field))
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)







































; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field:
;   Pulse.C.Types.Fields.field_t fields
;     {Pulse.C.Types.Union.union_get_case v == FStar.Pervasives.Native.Some field}).
;   fields.fd_def field /\
;   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;       fields.fd_typedef field == pure_result ==>
;       (forall (any_result: Type0).
;           Pulse.C.Types.Base.ref (fields.fd_typedef field) == any_result ==>
;           (forall (any_result: Type0).
;               FStar.Ghost.erased (Pulse.C.Types.Base.ref (fields.fd_typedef field)) == any_result ==>
;               fields.fd_def field /\
;               (forall (r': FStar.Ghost.erased (Pulse.C.Types.Base.ref (fields.fd_typedef field))).
;                   (* - Could not prove post-condition *)
;                   fields.fd_def field /\
;                   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;                       fields.fd_typedef field == pure_result ==>
;                       fields.fd_def field /\
;                       (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;                           fields.fd_typedef field == pure_result ==>
;                           (forall (any_result: Type0).
;                               Pulse.C.Types.Base.ref (fields.fd_typedef field) == any_result ==>
;                               (forall (any_result: Pulse.C.Types.Base.ref (fields.fd_typedef field))
;                                 .
;                                   r' == any_result ==>
;                                   (forall (any_result: Pulse.Lib.Core.slprop).
;                                       Pulse.C.Types.Union.has_union_field r field r' == any_result ==>
;                                       fields.fd_def field /\
;                                       (forall (pure_result:
;                                           Pulse.C.Types.Base.typedef (fields.fd_type field)).
;                                           fields.fd_typedef field == pure_result ==>
;                                           fields.fd_def field /\
;                                           (forall (pure_result:
;                                               Pulse.C.Types.Base.typedef (fields.fd_type field)).
;                                               fields.fd_typedef field == pure_result ==>
;                                               (forall (any_result: Type0).
;                                                   Pulse.C.Types.Base.ref (fields.fd_typedef field) ==
;                                                   any_result ==>
;                                                   (forall (any_result:
;                                                       Pulse.C.Types.Base.ref (fields.fd_typedef field
;                                                           )).
;                                                       r' == any_result ==>
;                                                       (forall (any_result:
;                                                           Pulse.C.Types.Union.union_t0 tn n fields).
;                                                           v == any_result ==>
;                                                           Pulse.C.Types.Union.union_get_case v ==
;                                                           FStar.Pervasives.Native.Some field))))))))
;                       ))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Union.ghost_union_field’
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
   ;; def=Pulse.C.Types.Union.fsti(354,0-365,81); use=Pulse.C.Types.Union.fsti(354,0-365,81)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x0 @x1 @x2 @x3 @x4)))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(362,39-362,49)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(362,39-362,49)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(362,39-362,49)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
           @x3)
          @x6)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(362,39-362,49)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType
            @x7
            (Pulse.C.Types.Base.typedef
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
               @x3)
              @x6)))
           ;; def=Pulse.C.Types.Base.fsti(116,20-116,22); use=Pulse.C.Types.Union.fsti(355,8-365,81)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
              @x3)
             @x6)
            @x7))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(355,8-365,81)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 (Tm_type U_zero))
              ;; def=FStar.Ghost.fsti(49,35-49,36); use=Pulse.C.Types.Union.fsti(355,8-365,81)
              (=
               (Pulse.C.Types.Base.ref
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                  @x3)
                 @x6)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                   @x1)
                  @x3)
                 @x6))
               @x8))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(355,8-365,81)
             (forall ((@x9 Term))
              (! (implies
                (and
                 (HasType @x9 (Tm_type U_zero))
                 ;; def=Pulse.Lib.Core.fsti(457,5-457,6); use=Pulse.C.Types.Union.fsti(355,8-365,81)
                 (=
                  (FStar.Ghost.erased
                   U_zero
                   (Pulse.C.Types.Base.ref
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                       @x1)
                      @x3)
                     @x6)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                       @x1)
                      @x3)
                     @x6)))
                  @x9))
                ;; def=Pulse.C.Types.Union.fsti(355,8-365,81); use=Pulse.C.Types.Union.fsti(355,8-365,81)
                (and
                 ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                 (or
                  label_2
                  ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                  (BoxBool_proj_0
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                      @x1)
                     @x3)
                    @x6)))
                 ;; def=Pulse.C.Types.Union.fsti(355,8-365,81); use=Pulse.C.Types.Union.fsti(355,8-365,81)
                 (forall ((@x10 Term))
                  (! (implies
                    (HasType
                     @x10
                     (FStar.Ghost.erased
                      U_zero
                      (Pulse.C.Types.Base.ref
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                          @x1)
                         @x3)
                        @x6)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                          @x1)
                         @x3)
                        @x6))))
                    ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(365,39-365,41)
                    (and
                     ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(365,39-365,41)
                     (or
                      label_3
                      ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(365,39-365,41)
                      (BoxBool_proj_0
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                          @x1)
                         @x3)
                        @x6)))
                     ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(365,39-365,41)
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
                              @x1)
                             @x3)
                            @x6)))
                         ;; def=Pulse.C.Types.Union.fsti(250,4-362,56); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                         (=
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                             @x1)
                            @x3)
                           @x6)
                          @x11))
                        ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(365,39-365,41)
                        (and
                         ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(365,39-365,41)
                         (or
                          label_4
                          ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(365,39-365,41)
                          (BoxBool_proj_0
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                              @x1)
                             @x3)
                            @x6)))
                         ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(365,39-365,41)
                         (forall ((@x12 Term))
                          (! (implies
                            (and
                             (HasType
                              @x12
                              (Pulse.C.Types.Base.typedef
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                  @x1)
                                 @x3)
                                @x6)))
                             ;; def=Pulse.C.Types.Base.fsti(116,20-116,22); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                             (=
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                 @x1)
                                @x3)
                               @x6)
                              @x12))
                            ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                            (forall ((@x13 Term))
                             (! (implies
                               (and
                                (HasType @x13 (Tm_type U_zero))
                                ;; def=FStar.Ghost.fsti(53,13-53,14); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                                (=
                                 (Pulse.C.Types.Base.ref
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                     @x1)
                                    @x3)
                                   @x6)
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                     @x1)
                                    @x3)
                                   @x6))
                                 @x13))
                               ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                               (forall ((@x14 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x14
                                    (Pulse.C.Types.Base.ref
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT
                                        Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                        @x1)
                                       @x3)
                                      @x6)
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT
                                        Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                        @x1)
                                       @x3)
                                      @x6)))
                                   ;; def=Pulse.C.Types.Union.fsti(251,3-365,11); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                                   (=
                                    (FStar.Ghost.reveal
                                     U_zero
                                     (Pulse.C.Types.Base.ref
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                         @x1)
                                        @x3)
                                       @x6)
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                         @x1)
                                        @x3)
                                       @x6))
                                     @x10)
                                    @x14))
                                  ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                                  (forall ((@x15 Term))
                                   (! (implies
                                     (and
                                      (HasType @x15 Pulse.Lib.Core.slprop)
                                      ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                                      (=
                                       (Pulse.C.Types.Union.has_union_field
                                        @x0
                                        @x1
                                        @x2
                                        @x3
                                        @x5
                                        @x6
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                           @x1)
                                          @x3)
                                         @x6)
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                           @x1)
                                          @x3)
                                         @x6)
                                        (FStar.Ghost.reveal
                                         U_zero
                                         (Pulse.C.Types.Base.ref
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                             @x1)
                                            @x3)
                                           @x6)
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                             @x1)
                                            @x3)
                                           @x6))
                                         @x10))
                                       @x15))
                                     ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(365,52-365,54)
                                     (and
                                      ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(365,52-365,54)
                                      (or
                                       label_5
                                       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(365,52-365,54)
                                       (BoxBool_proj_0
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                                           @x1)
                                          @x3)
                                         @x6)))
                                      ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(365,52-365,54)
                                      (forall ((@x16 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x16
                                           (Pulse.C.Types.Base.typedef
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                               @x1)
                                              @x3)
                                             @x6)))
                                          ;; def=Pulse.C.Types.Base.fsti(118,24-118,26); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                                          (=
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                              @x1)
                                             @x3)
                                            @x6)
                                           @x16))
                                         ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(365,52-365,54)
                                         (and
                                          ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(365,52-365,54)
                                          (or
                                           label_6
                                           ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(365,52-365,54)
                                           (BoxBool_proj_0
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                                               @x1)
                                              @x3)
                                             @x6)))
                                          ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(365,52-365,54)
                                          (forall ((@x17 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x17
                                               (Pulse.C.Types.Base.typedef
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                                   @x1)
                                                  @x3)
                                                 @x6)))
                                              ;; def=Pulse.C.Types.Base.fsti(116,20-116,22); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                                              (=
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                                  @x1)
                                                 @x3)
                                                @x6)
                                               @x17))
                                             ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                                             (forall ((@x18 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x18 (Tm_type U_zero))
                                                 ;; def=FStar.Ghost.fsti(53,13-53,14); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                                                 (=
                                                  (Pulse.C.Types.Base.ref
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                                      @x1)
                                                     @x3)
                                                    @x6)
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                                      @x1)
                                                     @x3)
                                                    @x6))
                                                  @x18))
                                                ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                                                (forall ((@x19 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType
                                                     @x19
                                                     (Pulse.C.Types.Base.ref
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (ApplyTT
                                                         Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                                         @x1)
                                                        @x3)
                                                       @x6)
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (ApplyTT
                                                         Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                                         @x1)
                                                        @x3)
                                                       @x6)))
                                                    ;; def=Pulse.C.Types.Base.fsti(118,49-118,50); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                                                    (=
                                                     (FStar.Ghost.reveal
                                                      U_zero
                                                      (Pulse.C.Types.Base.ref
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (ApplyTT
                                                          Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                                          @x1)
                                                         @x3)
                                                        @x6)
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (ApplyTT
                                                          Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                                          @x1)
                                                         @x3)
                                                        @x6))
                                                      @x10)
                                                     @x19))
                                                   ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                                                   (forall ((@x20 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType
                                                        @x20
                                                        (Pulse.C.Types.Union.union_t0
                                                         @x0
                                                         @x1
                                                         @x2
                                                         @x3))
                                                       ;; def=Pulse.C.Types.Union.fsti(51,3-359,5); use=Pulse.C.Types.Union.fsti(365,15-365,80)
                                                       (=
                                                        (FStar.Ghost.reveal
                                                         U_zero
                                                         (Pulse.C.Types.Union.union_t0
                                                          @x0
                                                          @x1
                                                          @x2
                                                          @x3)
                                                         @x4)
                                                        @x20))
                                                      ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(365,56-365,71)
                                                      (or
                                                       label_7
                                                       ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(365,56-365,71)
                                                       (=
                                                        (Pulse.C.Types.Union.union_get_case
                                                         @x0
                                                         @x1
                                                         @x2
                                                         @x3
                                                         (FStar.Ghost.reveal
                                                          U_zero
                                                          (Pulse.C.Types.Union.union_t0
                                                           @x0
                                                           @x1
                                                           @x2
                                                           @x3)
                                                          @x4))
                                                        (FStar.Pervasives.Native.Some
                                                         U_zero
                                                         (Pulse.C.Types.Fields.field_t @x1 @x3)
                                                         @x6))))
                                                     :qid @query.14)))
                                                  :qid @query.13)))
                                               :qid @query.12)))
                                            :qid @query.11))))
                                        :qid @query.10))))
                                    :qid @query.9)))
                                 :qid @query.8)))
                              :qid @query.7)))
                           :qid @query.6))))
                       :qid @query.5))))
                   :qid @query.4))))
               :qid @query.3)))
            :qid @query.2)))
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

; QUERY ID: (Pulse.C.Types.Union.ghost_union_field, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)









(declare-fun Tm_refine_63ec35b948c1ee0e33db3fce70b04213 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(377,2-380,4); use=Pulse.C.Types.Union.fsti(377,2-380,4)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_63ec35b948c1ee0e33db3fce70b04213 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_63ec35b948c1ee0e33db3fce70b04213 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_63ec35b948c1ee0e33db3fce70b04213))
  :named refinement_kinding_Tm_refine_63ec35b948c1ee0e33db3fce70b04213))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(377,2-380,4); use=Pulse.C.Types.Union.fsti(377,2-380,4)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_63ec35b948c1ee0e33db3fce70b04213 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.C.Types.Base.typedef @x2))
      ;; def=Pulse.C.Types.Union.fsti(378,4-378,31); use=Pulse.C.Types.Union.fsti(378,4-378,31)
      (=
       @x2
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
         @x4)
        @x5))
      ;; def=Pulse.C.Types.Union.fsti(379,4-379,34); use=Pulse.C.Types.Union.fsti(379,4-379,34)
      (=
       @x1
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
         @x4)
        @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_63ec35b948c1ee0e33db3fce70b04213 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_63ec35b948c1ee0e33db3fce70b04213))
  :named refinement_interpretation_Tm_refine_63ec35b948c1ee0e33db3fce70b04213))
; haseq for Tm_refine_63ec35b948c1ee0e33db3fce70b04213
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(377,2-380,4); use=Pulse.C.Types.Union.fsti(377,2-380,4)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_63ec35b948c1ee0e33db3fce70b04213 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (Pulse.C.Types.Base.typedef @x0))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_63ec35b948c1ee0e33db3fce70b04213 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_63ec35b948c1ee0e33db3fce70b04213))
  :named haseqTm_refine_63ec35b948c1ee0e33db3fce70b04213))

; Encoding query formula : (forall (tn: Type0)
;     (tf: Type0)
;     (t': Type0)
;     (n: Prims.string)
;     (fields: Pulse.C.Types.Fields.field_description_t tf)
;     (v: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;     (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;     (field:
;     Pulse.C.Types.Fields.field_t fields
;       {Pulse.C.Types.Union.union_get_case v == FStar.Pervasives.Native.Some field}).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (td': Pulse.C.Types.Base.typedef t').
;       t' == fields.fd_type field ==>
;       fields.fd_def field /\
;       (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;           fields.fd_typedef field == pure_result ==> fields.fd_type field == t')) /\
; (forall (tn: Type0) (tf: Type0) (t': Type0) (n: Prims.string)
;     (fields: Pulse.C.Types.Fields.field_description_t tf)
;     (v: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;     (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;     (field:
;     Pulse.C.Types.Fields.field_t fields
;       {Pulse.C.Types.Union.union_get_case v == FStar.Pervasives.Native.Some field})
;     (td':
;     Pulse.C.Types.Base.typedef t' {t' == fields.fd_type field /\ td' == fields.fd_typedef field})
;     (r': Pulse.C.Types.Base.ref td').
;     (* - Could not prove post-condition *)
;     fields.fd_type field == t' /\
;     (forall (any_result: Prims.unit) (any_result: Pulse.C.Types.Union.union_t0 tn n fields).
;         v == any_result ==>
;         Pulse.C.Types.Union.union_get_case v == FStar.Pervasives.Native.Some field))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Union.union_field0’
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
   ;; def=Pulse.C.Types.Union.fsti(368,0-383,109); use=Pulse.C.Types.Union.fsti(368,0-383,109)
   (and
    ;; def=Pulse.C.Types.Union.fsti(368,0-383,109); use=Pulse.C.Types.Union.fsti(368,0-383,109)
    (forall
      ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type U_zero))
        (HasType @x1 (Tm_type U_zero))
        (HasType @x2 (Tm_type U_zero))
        (HasType @x3 Prims.string)
        (HasType @x4 (Pulse.C.Types.Fields.field_description_t @x1))
        (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4)))
        (HasType
         @x6
         (Pulse.C.Types.Base.ref
          (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4)
          (Pulse.C.Types.Union.union0 @x0 @x1 @x3 @x4)))
        (HasType @x7 (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x0 @x1 @x3 @x4 @x5)))
       ;; def=Pulse.C.Types.Union.fsti(369,8-383,109); use=Pulse.C.Types.Union.fsti(369,8-383,109)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 (Pulse.C.Types.Base.typedef @x2))
           ;; def=Pulse.C.Types.Union.fsti(378,4-378,31); use=Pulse.C.Types.Union.fsti(378,4-378,31)
           (=
            @x2
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
              @x4)
             @x7)))
          ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(379,18-379,28)
          (and
           ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(379,18-379,28)
           (or
            label_1
            ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(379,18-379,28)
            (BoxBool_proj_0
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
               @x4)
              @x7)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(379,18-379,28)
           (forall ((@x9 Term))
            (! (implies
              (and
               (HasType
                @x9
                (Pulse.C.Types.Base.typedef
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                    @x1)
                   @x4)
                  @x7)))
               ;; def=Pulse.C.Types.Union.fsti(377,8-379,34); use=Pulse.C.Types.Union.fsti(379,4-379,34)
               (=
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                   @x1)
                  @x4)
                 @x7)
                @x9))
              ;; def=Pulse.C.Types.Union.fsti(371,3-371,5); use=Pulse.C.Types.Union.fsti(379,11-379,34)
              (or
               label_2
               ;; def=Pulse.C.Types.Union.fsti(371,3-371,5); use=Pulse.C.Types.Union.fsti(379,11-379,34)
               (=
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                  @x4)
                 @x7)
                @x2)))
             :qid @query.2))))
         :qid @query.1)))
      :qid @query))
    ;; def=Pulse.C.Types.Union.fsti(368,0-383,109); use=Pulse.C.Types.Union.fsti(368,0-383,109)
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
       (@x9 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type U_zero))
        (HasType @x1 (Tm_type U_zero))
        (HasType @x2 (Tm_type U_zero))
        (HasType @x3 Prims.string)
        (HasType @x4 (Pulse.C.Types.Fields.field_description_t @x1))
        (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4)))
        (HasType
         @x6
         (Pulse.C.Types.Base.ref
          (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4)
          (Pulse.C.Types.Union.union0 @x0 @x1 @x3 @x4)))
        (HasType @x7 (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x0 @x1 @x3 @x4 @x5))
        (HasType @x8 (Tm_refine_63ec35b948c1ee0e33db3fce70b04213 @x2 @x1 @x4 @x7))
        (HasType @x9 (Pulse.C.Types.Base.ref @x2 @x8)))
       ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Union.fsti(383,15-383,108)
       (and
        ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Union.fsti(383,78-383,80)
        (or
         label_3
         ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Union.fsti(383,78-383,80)
         (=
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
            @x4)
           @x7)
          @x2))
        ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(383,15-383,108)
        (forall ((@x10 Term))
         (! (implies
           (HasType @x10 Prims.unit)
           ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(383,15-383,108)
           (forall ((@x11 Term))
            (! (implies
              (and
               (HasType @x11 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4))
               ;; def=Pulse.C.Types.Union.fsti(51,3-374,5); use=Pulse.C.Types.Union.fsti(383,15-383,108)
               (=
                (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4) @x5)
                @x11))
              ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(383,82-383,97)
              (or
               label_4
               ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(383,82-383,97)
               (=
                (Pulse.C.Types.Union.union_get_case
                 @x0
                 @x1
                 @x3
                 @x4
                 (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4) @x5))
                (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x1 @x4) @x7))))
             :qid @query.5)))
          :qid @query.4))))
      :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Union.union_field0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_d3c249c7ab6c5903135cd5f730399d47 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(396,17-396,46); use=Pulse.C.Types.Union.fsti(396,17-396,46)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d3c249c7ab6c5903135cd5f730399d47))
  :named refinement_kinding_Tm_refine_d3c249c7ab6c5903135cd5f730399d47))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(396,17-396,46); use=Pulse.C.Types.Union.fsti(396,17-396,46)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Union.fsti(396,17-396,46); use=Pulse.C.Types.Union.fsti(396,17-396,46)
      (=
       @x2
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
         @x4)
        @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_d3c249c7ab6c5903135cd5f730399d47))
  :named refinement_interpretation_Tm_refine_d3c249c7ab6c5903135cd5f730399d47))
; haseq for Tm_refine_d3c249c7ab6c5903135cd5f730399d47
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(396,17-396,46); use=Pulse.C.Types.Union.fsti(396,17-396,46)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_d3c249c7ab6c5903135cd5f730399d47))
  :named haseqTm_refine_d3c249c7ab6c5903135cd5f730399d47))

(declare-fun Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(397,18-397,50); use=Pulse.C.Types.Union.fsti(397,18-397,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
  :named refinement_kinding_Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(397,18-397,50); use=Pulse.C.Types.Union.fsti(397,18-397,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Union.fsti(397,18-397,50); use=Pulse.C.Types.Union.fsti(397,18-397,50)
      (=
       @x2
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
         @x4)
        @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
  :named refinement_interpretation_Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
; haseq for Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(397,18-397,50); use=Pulse.C.Types.Union.fsti(397,18-397,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
  :named haseqTm_refine_a0d76d420b85dd17967a1c3fb37ae02a))



; Encoding query formula : forall (tn: Type0) (tf: Type0) (t': Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field:
;   Pulse.C.Types.Fields.field_t fields
;     {Pulse.C.Types.Union.union_get_case v == FStar.Pervasives.Native.Some field})
;   (td': Pulse.C.Types.Base.typedef t') (sq_t': Prims.squash (t' == fields.fd_type field))
;   (sq_td': Prims.squash (td' == fields.fd_typedef field)).
;   (forall (r': Pulse.C.Types.Base.ref td').
;       (* - Could not prove post-condition *)
;       forall (any_result: Pulse.C.Types.Union.union_t0 tn n fields).
;         v == any_result ==>
;         Pulse.C.Types.Union.union_get_case v == FStar.Pervasives.Native.Some field /\
;         (forall (ghost_result: fields.fd_type field).
;             Pulse.C.Types.Union.union_get_field v field == ghost_result ==>
;             Prims.has_type (Pulse.C.Types.Union.union_get_field v field) t')) /\
;   (t' == fields.fd_type field) /\ (td' == fields.fd_typedef field)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let union_field1’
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
      (@x10 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_type U_zero))
       (HasType @x3 Prims.string)
       (HasType @x4 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4)))
       (HasType
        @x6
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x3 @x4)))
       (HasType @x7 (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x0 @x1 @x3 @x4 @x5))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x2))
       (HasType @x9 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x2 @x1 @x4 @x7))
       (HasType @x10 (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x8 @x1 @x4 @x7)))
      ;; def=Pulse.C.Types.Union.fsti(395,3-401,29); use=Pulse.C.Types.Union.fsti(401,2-401,29)
      (and
       ;; def=Pulse.C.Types.Union.fsti(401,2-401,29); use=Pulse.C.Types.Union.fsti(401,2-401,29)
       (forall ((@x11 Term))
        (! (implies
          (HasType @x11 (Pulse.C.Types.Base.ref @x2 @x8))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(401,2-401,29)
          (forall ((@x12 Term))
           (! (implies
             (and
              (HasType @x12 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4))
              ;; def=Pulse.C.Types.Union.fsti(51,3-392,5); use=Pulse.C.Types.Union.fsti(401,2-401,29)
              (= (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4) @x5) @x12))
             ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Union.fsti(401,2-401,29)
             (and
              ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(400,15-400,80)
              (or
               label_1
               ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(401,2-401,29)
               (=
                (Pulse.C.Types.Union.union_get_case
                 @x0
                 @x1
                 @x3
                 @x4
                 (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4) @x5))
                (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x1 @x4) @x7)))
              ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Union.fsti(401,2-401,29)
              (forall ((@x13 Term))
               (! (implies
                 (and
                  (HasType
                   @x13
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                      @x1)
                     @x4)
                    @x7))
                  ;; def=Pulse.C.Types.Union.fsti(389,3-400,80); use=Pulse.C.Types.Union.fsti(401,2-401,29)
                  (=
                   (Pulse.C.Types.Union.union_get_field
                    @x0
                    @x1
                    @x3
                    @x4
                    (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4) @x5)
                    @x7)
                   @x13))
                 ;; def=Pulse.C.Types.Union.fsti(400,55-400,80); use=Pulse.C.Types.Union.fsti(400,55-400,80)
                 (or
                  label_2
                  (HasType
                   (Pulse.C.Types.Union.union_get_field
                    @x0
                    @x1
                    @x3
                    @x4
                    (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4) @x5)
                    @x7)
                   @x2)))
                :qid @query.3))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Pulse.C.Types.Union.fsti(378,4-378,31); use=Pulse.C.Types.Union.fsti(401,26-401,29)
       (or
        label_3
        ;; def=Pulse.C.Types.Union.fsti(378,4-378,31); use=Pulse.C.Types.Union.fsti(401,26-401,29)
        (=
         @x2
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x4)
          @x7)))
       ;; def=Pulse.C.Types.Union.fsti(379,4-379,34); use=Pulse.C.Types.Union.fsti(401,26-401,29)
       (or
        label_4
        ;; def=Pulse.C.Types.Union.fsti(379,4-379,34); use=Pulse.C.Types.Union.fsti(401,26-401,29)
        (=
         @x8
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
           @x4)
          @x7)))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Union.union_field1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_d3c249c7ab6c5903135cd5f730399d47 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(396,17-396,46); use=Pulse.C.Types.Union.fsti(396,17-396,46)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d3c249c7ab6c5903135cd5f730399d47))
  :named refinement_kinding_Tm_refine_d3c249c7ab6c5903135cd5f730399d47))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(396,17-396,46); use=Pulse.C.Types.Union.fsti(396,17-396,46)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Union.fsti(396,17-396,46); use=Pulse.C.Types.Union.fsti(396,17-396,46)
      (=
       @x2
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
         @x4)
        @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_d3c249c7ab6c5903135cd5f730399d47))
  :named refinement_interpretation_Tm_refine_d3c249c7ab6c5903135cd5f730399d47))
; haseq for Tm_refine_d3c249c7ab6c5903135cd5f730399d47
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(396,17-396,46); use=Pulse.C.Types.Union.fsti(396,17-396,46)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_d3c249c7ab6c5903135cd5f730399d47))
  :named haseqTm_refine_d3c249c7ab6c5903135cd5f730399d47))




; Encoding query formula : forall (tn: Type0) (tf: Type0) (t': Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field:
;   Pulse.C.Types.Fields.field_t fields
;     {Pulse.C.Types.Union.union_get_case v == FStar.Pervasives.Native.Some field})
;   (td': Pulse.C.Types.Base.typedef t') (sq_t': Prims.squash (t' == fields.fd_type field)).
;   fields.fd_def field /\
;   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;       fields.fd_typedef field == pure_result ==> fields.fd_type field == t')
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let union_field1’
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
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_type U_zero))
       (HasType @x3 Prims.string)
       (HasType @x4 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4)))
       (HasType
        @x6
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x3 @x4)))
       (HasType @x7 (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x0 @x1 @x3 @x4 @x5))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x2))
       (HasType @x9 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x2 @x1 @x4 @x7)))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(401,2-401,29)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(401,2-401,29)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(401,2-401,29)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
           @x4)
          @x7)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(401,2-401,29)
       (forall ((@x10 Term))
        (! (implies
          (and
           (HasType
            @x10
            (Pulse.C.Types.Base.typedef
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
               @x4)
              @x7)))
           ;; def=Pulse.C.Types.Union.fsti(395,8-397,49); use=Pulse.C.Types.Union.fsti(401,2-401,29)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
              @x4)
             @x7)
            @x10))
          ;; def=Pulse.C.Types.Union.fsti(389,3-389,5); use=Pulse.C.Types.Union.fsti(397,26-397,49)
          (or
           label_2
           ;; def=Pulse.C.Types.Union.fsti(389,3-389,5); use=Pulse.C.Types.Union.fsti(401,2-401,29)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
              @x4)
             @x7)
            @x2)))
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

; QUERY ID: (Pulse.C.Types.Union.union_field1, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a (Term Term Term Term) Term)
(declare-fun Tm_refine_d3c249c7ab6c5903135cd5f730399d47 (Term Term Term Term) Term)
; haseq for Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a
;;; Fact-ids: Name Pulse.C.Types.Union.union_field1; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(397,18-397,50); use=Pulse.C.Types.Union.fsti(397,18-397,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
  :named haseqTm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
; haseq for Tm_refine_d3c249c7ab6c5903135cd5f730399d47
;;; Fact-ids: Name Pulse.C.Types.Union.union_field1; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(396,17-396,46); use=Pulse.C.Types.Union.fsti(396,17-396,46)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_d3c249c7ab6c5903135cd5f730399d47))
  :named haseqTm_refine_d3c249c7ab6c5903135cd5f730399d47))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.Union.union_field1; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(397,18-397,50); use=Pulse.C.Types.Union.fsti(397,18-397,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Union.fsti(397,18-397,50); use=Pulse.C.Types.Union.fsti(397,18-397,50)
      (=
       @x2
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
         @x4)
        @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
  :named refinement_interpretation_Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.Union.union_field1; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(396,17-396,46); use=Pulse.C.Types.Union.fsti(396,17-396,46)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Union.fsti(396,17-396,46); use=Pulse.C.Types.Union.fsti(396,17-396,46)
      (=
       @x2
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
         @x4)
        @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_d3c249c7ab6c5903135cd5f730399d47))
  :named refinement_interpretation_Tm_refine_d3c249c7ab6c5903135cd5f730399d47))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Union.union_field1; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(397,18-397,50); use=Pulse.C.Types.Union.fsti(397,18-397,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
  :named refinement_kinding_Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Union.union_field1; Namespace Pulse.C.Types.Union
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(396,17-396,46); use=Pulse.C.Types.Union.fsti(396,17-396,46)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d3c249c7ab6c5903135cd5f730399d47))
  :named refinement_kinding_Tm_refine_d3c249c7ab6c5903135cd5f730399d47))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)








; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field:
;   Pulse.C.Types.Fields.field_t fields
;     {Pulse.C.Types.Union.union_get_case v == FStar.Pervasives.Native.Some field}) (t': Type0)
;   (td': Pulse.C.Types.Base.typedef t') (sq_t': Prims.squash (t' == fields.fd_type field))
;   (sq_td': Prims.squash (td' == fields.fd_typedef field)) (_: Prims.unit).
;   (forall (r': Pulse.C.Types.Base.ref td').
;       (* - Could not prove post-condition *)
;       forall (any_result: Pulse.C.Types.Union.union_t0 tn n fields).
;         v == any_result ==>
;         Pulse.C.Types.Union.union_get_case v == FStar.Pervasives.Native.Some field /\
;         (forall (ghost_result: fields.fd_type field).
;             Pulse.C.Types.Union.union_get_field v field == ghost_result ==>
;             Prims.has_type (Pulse.C.Types.Union.union_get_field v field) t')) /\
;   (t' == fields.fd_type field) /\ (td' == fields.fd_typedef field)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let union_field’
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
      (@x11 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x0 @x1 @x2 @x3 @x4))
       (HasType @x7 (Tm_type U_zero))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x7))
       (HasType @x9 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x7 @x1 @x3 @x6))
       (HasType @x10 (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x8 @x1 @x3 @x6))
       (HasType @x11 Prims.unit))
      ;; def=Pulse.C.Types.Union.fsti(413,4-424,7); use=Pulse.C.Types.Union.fsti(420,2-424,7)
      (and
       ;; def=Pulse.C.Types.Union.fsti(420,2-424,7); use=Pulse.C.Types.Union.fsti(420,2-424,7)
       (forall ((@x12 Term))
        (! (implies
          (HasType @x12 (Pulse.C.Types.Base.ref @x7 @x8))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(420,2-424,7)
          (forall ((@x13 Term))
           (! (implies
             (and
              (HasType @x13 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
              ;; def=Pulse.C.Types.Union.fsti(51,3-409,5); use=Pulse.C.Types.Union.fsti(420,2-424,7)
              (= (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3) @x4) @x13))
             ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Union.fsti(420,2-424,7)
             (and
              ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(419,15-419,80)
              (or
               label_1
               ;; def=Pulse.C.Types.Union.fsti(54,14-54,46); use=Pulse.C.Types.Union.fsti(420,2-424,7)
               (=
                (Pulse.C.Types.Union.union_get_case
                 @x0
                 @x1
                 @x2
                 @x3
                 (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3) @x4))
                (FStar.Pervasives.Native.Some U_zero (Pulse.C.Types.Fields.field_t @x1 @x3) @x6)))
              ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Union.fsti(420,2-424,7)
              (forall ((@x14 Term))
               (! (implies
                 (and
                  (HasType
                   @x14
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                      @x1)
                     @x3)
                    @x6))
                  ;; def=Pulse.C.Types.Union.fsti(412,4-419,80); use=Pulse.C.Types.Union.fsti(420,2-424,7)
                  (=
                   (Pulse.C.Types.Union.union_get_field
                    @x0
                    @x1
                    @x2
                    @x3
                    (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3) @x4)
                    @x6)
                   @x14))
                 ;; def=Pulse.C.Types.Union.fsti(419,55-419,80); use=Pulse.C.Types.Union.fsti(419,55-419,80)
                 (or
                  label_2
                  (HasType
                   (Pulse.C.Types.Union.union_get_field
                    @x0
                    @x1
                    @x2
                    @x3
                    (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3) @x4)
                    @x6)
                   @x7)))
                :qid @query.3))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Pulse.C.Types.Union.fsti(378,4-378,31); use=Pulse.C.Types.Union.fsti(424,4-424,7)
       (or
        label_3
        ;; def=Pulse.C.Types.Union.fsti(378,4-378,31); use=Pulse.C.Types.Union.fsti(424,4-424,7)
        (=
         @x7
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x6)))
       ;; def=Pulse.C.Types.Union.fsti(379,4-379,34); use=Pulse.C.Types.Union.fsti(424,4-424,7)
       (or
        label_4
        ;; def=Pulse.C.Types.Union.fsti(379,4-379,34); use=Pulse.C.Types.Union.fsti(424,4-424,7)
        (=
         @x8
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
           @x3)
          @x6)))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Union.union_field, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)







; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field:
;   Pulse.C.Types.Fields.field_t fields
;     {Pulse.C.Types.Union.union_get_case v == FStar.Pervasives.Native.Some field}) (t': Type0)
;   (td': Pulse.C.Types.Base.typedef t') (sq_t': Prims.squash (t' == fields.fd_type field)).
;   fields.fd_def field /\
;   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;       fields.fd_typedef field == pure_result ==> fields.fd_type field == t')
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let union_field’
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
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Tm_refine_e1aedaf73e6e0ca67fe729074497af8d @x0 @x1 @x2 @x3 @x4))
       (HasType @x7 (Tm_type U_zero))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x7))
       (HasType @x9 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x7 @x1 @x3 @x6)))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(420,2-424,7)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(420,2-424,7)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(420,2-424,7)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
           @x3)
          @x6)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(420,2-424,7)
       (forall ((@x10 Term))
        (! (implies
          (and
           (HasType
            @x10
            (Pulse.C.Types.Base.typedef
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
               @x3)
              @x6)))
           ;; def=Pulse.C.Types.Union.fsti(413,9-415,70); use=Pulse.C.Types.Union.fsti(420,2-424,7)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
              @x3)
             @x6)
            @x10))
          ;; def=Pulse.C.Types.Union.fsti(412,4-412,6); use=Pulse.C.Types.Union.fsti(415,47-415,70)
          (or
           label_2
           ;; def=Pulse.C.Types.Union.fsti(412,4-412,6); use=Pulse.C.Types.Union.fsti(420,2-424,7)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
              @x3)
             @x6)
            @x7)))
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

; QUERY ID: (Pulse.C.Types.Union.union_field, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)






; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (v': FStar.Ghost.erased t') (r': Pulse.C.Types.Base.ref td')
;   (res: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields)).
;   (* - Could not prove post-condition *)
;   (t' == fields.fd_type field ==>
;     t' == fields.fd_type field /\
;     (forall (any_result: Pulse.C.Types.Base.typedef t'). td' == any_result ==> fields.fd_def field)) /\
;   (t' == fields.fd_type field /\ td' == fields.fd_typedef field ==>
;     (forall (any_result: Pulse.C.Types.Union.union_t0 tn n fields).
;         res == any_result ==> t' == fields.fd_type field))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Union.ununion_field’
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
   ;; def=Pulse.C.Types.Union.fsti(426,0-444,6); use=Pulse.C.Types.Union.fsti(426,0-444,6)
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
      (@x10 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType
        @x4
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)))
       (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x6 (Tm_type U_zero))
       (HasType @x7 (Pulse.C.Types.Base.typedef @x6))
       (HasType @x8 (FStar.Ghost.erased U_zero @x6))
       (HasType @x9 (Pulse.C.Types.Base.ref @x6 @x7))
       (HasType @x10 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))))
      ;; def=Prims.fst(419,66-427,89); use=Pulse.C.Types.Union.fsti(440,67-444,5)
      (and
       (implies
        ;; def=Pulse.C.Types.Union.fsti(441,6-441,32); use=Pulse.C.Types.Union.fsti(441,6-441,32)
        (=
         @x6
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x5))
        ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Union.fsti(441,6-442,36)
        (and
         ;; def=Pulse.C.Types.Fields.fsti(24,44-24,55); use=Pulse.C.Types.Union.fsti(442,6-442,9)
         (or
          label_1
          ;; def=Pulse.C.Types.Fields.fsti(24,44-24,55); use=Pulse.C.Types.Union.fsti(442,6-442,9)
          (=
           @x6
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
             @x3)
            @x5)))
         ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(441,6-442,36)
         (forall ((@x11 Term))
          (! (implies
            (and
             (HasType @x11 (Pulse.C.Types.Base.typedef @x6))
             ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Union.fsti(441,6-442,36)
             (= @x7 @x11))
            ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(442,20-442,30)
            (or
             label_2
             ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(442,20-442,30)
             (BoxBool_proj_0
              (ApplyTT
               (ApplyTT
                (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
                @x3)
               @x5))))
           :qid @query.1))))
       (implies
        ;; def=Pulse.C.Types.Union.fsti(441,6-442,36); use=Pulse.C.Types.Union.fsti(441,6-442,36)
        (and
         ;; def=Pulse.C.Types.Union.fsti(441,6-441,32); use=Pulse.C.Types.Union.fsti(441,6-441,32)
         (=
          @x6
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
            @x3)
           @x5))
         ;; def=Pulse.C.Types.Union.fsti(442,6-442,36); use=Pulse.C.Types.Union.fsti(442,6-442,36)
         (=
          @x7
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
            @x3)
           @x5)))
        ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Union.fsti(440,67-444,5)
        (forall ((@x11 Term))
         (! (implies
           (and
            (HasType @x11 (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))
            ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Union.fsti(440,67-444,5)
            (= (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3) @x10) @x11))
           ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Union.fsti(443,71-443,73)
           (or
            label_3
            ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Union.fsti(443,71-443,73)
            (=
             @x6
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
               @x3)
              @x5))))
          :qid @query.2)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Union.ununion_field, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (v': FStar.Ghost.erased t') (r': Pulse.C.Types.Base.ref td')
;   (__: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields)).
;   (t' == fields.fd_type field ==>
;     (match fields as proj_ret returns$ _: Prims.string -> Type0 with
;       | { fd_def = _ ; fd_empty = _ ; fd_type = fd_type ; fd_typedef = _ } -> fd_type) field ==
;     t') /\
;   (t' == fields.fd_type field /\ td' == fields.fd_typedef field ==> t' == fields.fd_type field)
; Context: While encoding a query
; @Pulse.C.Types.Union.fsti(463,5-467,5): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.C.Types.Union.fsti(468,1-471,5): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Union.ununion_field_and_drop] (...)’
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
      (@x10 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType
        @x4
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)))
       (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x6 (Tm_type U_zero))
       (HasType @x7 (Pulse.C.Types.Base.typedef @x6))
       (HasType @x8 (FStar.Ghost.erased U_zero @x6))
       (HasType @x9 (Pulse.C.Types.Base.ref @x6 @x7))
       (HasType @x10 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))))
      ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Union.fsti(456,17-466,70)
      (and
       (implies
        ;; def=Pulse.C.Types.Union.fsti(464,9-464,11); use=Pulse.C.Types.Union.fsti(464,9-464,11)
        (=
         @x6
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x5))
        ;; def=Pulse.C.Types.Union.fsti(456,17-456,19); use=Pulse.C.Types.Union.fsti(456,17-465,30)
        (or
         label_1
         ;; def=Pulse.C.Types.Union.fsti(456,17-456,19); use=Pulse.C.Types.Union.fsti(456,17-465,30)
         (=
          (ApplyTT
           (let ((@lb11 @x3)) (Pulse.C.Types.Fields.Mkfield_description_t_@fd_type @lb11))
           @x5)
          @x6)))
       (implies
        ;; def=Pulse.C.Types.Union.fsti(464,6-465,36); use=Pulse.C.Types.Union.fsti(464,6-465,36)
        (and
         ;; def=Pulse.C.Types.Union.fsti(464,9-464,11); use=Pulse.C.Types.Union.fsti(464,9-464,11)
         (=
          @x6
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
            @x3)
           @x5))
         ;; def=Pulse.C.Types.Union.fsti(465,10-465,12); use=Pulse.C.Types.Union.fsti(465,10-465,12)
         (=
          @x7
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
            @x3)
           @x5)))
        ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Union.fsti(466,61-466,70)
        (or
         label_2
         ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Union.fsti(466,61-466,70)
         (=
          @x6
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
            @x3)
           @x5))))))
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

; QUERY ID: (Pulse.C.Types.Union.ununion_field_and_drop, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.coerce_eq (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_5aa920a17995d0f61a4f940906701385 (Universe Term Term) Term)
; Equation for FStar.Pervasives.coerce_eq
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,4-645,13); use=FStar.Pervasives.fsti(645,4-645,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.coerce_eq @u0 @x1 @x2 @x3 @x4) @x4)
    :pattern ((FStar.Pervasives.coerce_eq @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.coerce_eq))
  :named equation_FStar.Pervasives.coerce_eq))
; haseq for Tm_refine_5aa920a17995d0f61a4f940906701385
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2))))
    :qid haseqTm_refine_5aa920a17995d0f61a4f940906701385))
  :named haseqTm_refine_5aa920a17995d0f61a4f940906701385))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
      (= @x3 @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5aa920a17995d0f61a4f940906701385))
  :named refinement_interpretation_Tm_refine_5aa920a17995d0f61a4f940906701385))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5aa920a17995d0f61a4f940906701385))
  :named refinement_kinding_Tm_refine_5aa920a17995d0f61a4f940906701385))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,4-645,13); use=FStar.Pervasives.fsti(645,4-645,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (FStar.Pervasives.coerce_eq @u0 @x1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.coerce_eq @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.coerce_eq))
  :named typing_FStar.Pervasives.coerce_eq))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



(declare-fun
 Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb
 (Term Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(36,121-469,33); use=Pulse.C.Types.Union.fsti(441,9-469,33)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (HasType
     (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb))
  :named refinement_kinding_Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(36,121-469,33); use=Pulse.C.Types.Union.fsti(441,9-469,33)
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
     (@x10 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Union.fsti(433,8-469,33); use=Pulse.C.Types.Union.fsti(441,9-469,33)
      (=
       @x2
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
         @x4)
        @x5))
      ;; def=Pulse.C.Types.Union.fsti(442,20-469,33); use=Pulse.C.Types.Union.fsti(442,10-469,33)
      (=
       @x6
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
         @x4)
        @x5))
      ;; def=Pulse.C.Types.Union.fsti(36,121-469,33); use=Pulse.C.Types.Union.fsti(443,12-469,33)
      (=
       (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x7 @x3 @x8 @x4) @x9)
       (Pulse.C.Types.Union.union_set_field
        @x7
        @x3
        @x8
        @x4
        @x5
        (FStar.Pervasives.coerce_eq
         U_zero
         @x2
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
           @x4)
          @x5)
         Tm_unit
         (FStar.Ghost.reveal U_zero @x2 @x10))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb))
  :named refinement_interpretation_Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb))
; haseq for Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(36,121-469,33); use=Pulse.C.Types.Union.fsti(441,9-469,33)
  (forall
    ((@x0 Term)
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
       (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_45f96d2db4877422ad4baefbc4f2ecdb))
  :named haseqTm_refine_45f96d2db4877422ad4baefbc4f2ecdb))



; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (v': FStar.Ghost.erased t') (r': Pulse.C.Types.Base.ref td')
;   (res: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;   (__:
;   Prims.squash (t' == fields.fd_type field /\ td' == fields.fd_typedef field /\
;       res ==
;       Pulse.C.Types.Union.union_set_field tn n fields field (FStar.Pervasives.coerce_eq () v')))
;   (__: Prims.unit).
;   t' == fields.fd_type field /\ td' == fields.fd_typedef field /\
;   res == Pulse.C.Types.Union.union_set_field tn n fields field (FStar.Pervasives.coerce_eq () v')
; Context: While encoding a query
; @Pulse.C.Types.Union.fsti(471,2-471,5): check_return
; @Pulse.C.Types.Union.fsti(471,2-471,5): Tm_Return
; @Pulse.C.Types.Union.fsti(470,2-471,5): check_bind
; @Pulse.C.Types.Union.fsti(470,2-471,5): Tm_Bind
; @Pulse.C.Types.Union.fsti(470,2-471,5): check_bind
; @Pulse.C.Types.Union.fsti(470,2-471,5): Tm_Bind
; @Pulse.C.Types.Union.fsti(468,1-471,5): check_bind
; @Pulse.C.Types.Union.fsti(468,1-471,5): Tm_Bind
; @Pulse.C.Types.Union.fsti(468,1-471,5): check_tot_bind
; @Pulse.C.Types.Union.fsti(468,1-471,5): Tm_TotBind
; @Pulse.C.Types.Union.fsti(468,1-471,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Union.ununion_field_and_drop] (...)’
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
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType
        @x4
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)))
       (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x6 (Tm_type U_zero))
       (HasType @x7 (Pulse.C.Types.Base.typedef @x6))
       (HasType @x8 (FStar.Ghost.erased U_zero @x6))
       (HasType @x9 (Pulse.C.Types.Base.ref @x6 @x7))
       (HasType @x10 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x11
        (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x6 @x1 @x3 @x5 @x7 @x0 @x2 @x10 @x8))
       (HasType @x12 Prims.unit))
      ;; def=Pulse.C.Types.Union.fsti(31,0-466,90); use=Pulse.C.Types.Union.fsti(452,32-466,90)
      (and
       ;; def=Pulse.C.Types.Union.fsti(452,32-464,32); use=Pulse.C.Types.Union.fsti(452,32-464,32)
       (or
        label_1
        ;; def=Pulse.C.Types.Union.fsti(452,32-464,32); use=Pulse.C.Types.Union.fsti(452,32-464,32)
        (=
         @x6
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x5)))
       ;; def=Pulse.C.Types.Union.fsti(452,32-465,36); use=Pulse.C.Types.Union.fsti(452,32-465,36)
       (or
        label_2
        ;; def=Pulse.C.Types.Union.fsti(452,32-465,36); use=Pulse.C.Types.Union.fsti(452,32-465,36)
        (=
         @x7
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
           @x3)
          @x5)))
       ;; def=Pulse.C.Types.Union.fsti(31,0-466,90); use=Pulse.C.Types.Union.fsti(452,32-466,90)
       (or
        label_3
        ;; def=Pulse.C.Types.Union.fsti(31,0-466,90); use=Pulse.C.Types.Union.fsti(452,32-466,90)
        (=
         (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3) @x10)
         (Pulse.C.Types.Union.union_set_field
          @x0
          @x1
          @x2
          @x3
          @x5
          (FStar.Pervasives.coerce_eq
           U_zero
           @x6
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
             @x3)
            @x5)
           Tm_unit
           (FStar.Ghost.reveal U_zero @x6 @x8)))))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Union.ununion_field_and_drop, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



(declare-fun
 Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb
 (Term Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(36,121-469,33); use=Pulse.C.Types.Union.fsti(441,9-469,33)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (HasType
     (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb))
  :named refinement_kinding_Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(36,121-469,33); use=Pulse.C.Types.Union.fsti(441,9-469,33)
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
     (@x10 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Union.fsti(433,8-469,33); use=Pulse.C.Types.Union.fsti(441,9-469,33)
      (=
       @x2
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
         @x4)
        @x5))
      ;; def=Pulse.C.Types.Union.fsti(442,20-469,33); use=Pulse.C.Types.Union.fsti(442,10-469,33)
      (=
       @x6
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
         @x4)
        @x5))
      ;; def=Pulse.C.Types.Union.fsti(36,121-469,33); use=Pulse.C.Types.Union.fsti(443,12-469,33)
      (=
       (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x7 @x3 @x8 @x4) @x9)
       (Pulse.C.Types.Union.union_set_field
        @x7
        @x3
        @x8
        @x4
        @x5
        (FStar.Pervasives.coerce_eq
         U_zero
         @x2
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
           @x4)
          @x5)
         Tm_unit
         (FStar.Ghost.reveal U_zero @x2 @x10))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb))
  :named refinement_interpretation_Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb))
; haseq for Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(36,121-469,33); use=Pulse.C.Types.Union.fsti(441,9-469,33)
  (forall
    ((@x0 Term)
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
       (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_45f96d2db4877422ad4baefbc4f2ecdb))
  :named haseqTm_refine_45f96d2db4877422ad4baefbc4f2ecdb))




; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (v': FStar.Ghost.erased t') (r': Pulse.C.Types.Base.ref td')
;   (res: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;   (__:
;   Prims.squash (t' == fields.fd_type field /\ td' == fields.fd_typedef field /\
;       res ==
;       Pulse.C.Types.Union.union_set_field tn n fields field (FStar.Pervasives.coerce_eq () v')))
;   (__: Prims.unit) (__: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields)).
;   (t' == fields.fd_type field ==>
;     (match fields as proj_ret returns$ _: Prims.string -> Type0 with
;       | { fd_def = _ ; fd_empty = _ ; fd_type = fd_type ; fd_typedef = _ } -> fd_type) field ==
;     t') /\
;   (t' == fields.fd_type field /\ td' == fields.fd_typedef field ==> t' == fields.fd_type field)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.C.Types.Union.fsti(471,2-471,5): check_return
; @Pulse.C.Types.Union.fsti(471,2-471,5): Tm_Return
; @Pulse.C.Types.Union.fsti(470,2-471,5): check_bind
; @Pulse.C.Types.Union.fsti(470,2-471,5): Tm_Bind
; @Pulse.C.Types.Union.fsti(470,2-471,5): check_bind
; @Pulse.C.Types.Union.fsti(470,2-471,5): Tm_Bind
; @Pulse.C.Types.Union.fsti(468,1-471,5): check_bind
; @Pulse.C.Types.Union.fsti(468,1-471,5): Tm_Bind
; @Pulse.C.Types.Union.fsti(468,1-471,5): check_tot_bind
; @Pulse.C.Types.Union.fsti(468,1-471,5): Tm_TotBind
; @Pulse.C.Types.Union.fsti(468,1-471,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Union.ununion_field_and_drop] (...)’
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
      (@x12 Term)
      (@x13 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType
        @x4
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)))
       (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x6 (Tm_type U_zero))
       (HasType @x7 (Pulse.C.Types.Base.typedef @x6))
       (HasType @x8 (FStar.Ghost.erased U_zero @x6))
       (HasType @x9 (Pulse.C.Types.Base.ref @x6 @x7))
       (HasType @x10 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x11
        (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x6 @x1 @x3 @x5 @x7 @x0 @x2 @x10 @x8))
       (HasType @x12 Prims.unit)
       (HasType @x13 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3))))
      ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Union.fsti(456,17-466,70)
      (and
       (implies
        ;; def=Pulse.C.Types.Union.fsti(464,9-464,11); use=Pulse.C.Types.Union.fsti(464,9-464,11)
        (=
         @x6
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x5))
        ;; def=Pulse.C.Types.Union.fsti(456,17-456,19); use=Pulse.C.Types.Union.fsti(456,17-465,30)
        (or
         label_1
         ;; def=Pulse.C.Types.Union.fsti(456,17-456,19); use=Pulse.C.Types.Union.fsti(456,17-465,30)
         (=
          (ApplyTT
           (let ((@lb14 @x3)) (Pulse.C.Types.Fields.Mkfield_description_t_@fd_type @lb14))
           @x5)
          @x6)))
       (implies
        ;; def=Pulse.C.Types.Union.fsti(464,6-465,36); use=Pulse.C.Types.Union.fsti(464,6-465,36)
        (and
         ;; def=Pulse.C.Types.Union.fsti(464,9-464,11); use=Pulse.C.Types.Union.fsti(464,9-464,11)
         (=
          @x6
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
            @x3)
           @x5))
         ;; def=Pulse.C.Types.Union.fsti(465,10-465,12); use=Pulse.C.Types.Union.fsti(465,10-465,12)
         (=
          @x7
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
            @x3)
           @x5)))
        ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Union.fsti(466,61-466,70)
        (or
         label_2
         ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Union.fsti(466,61-466,70)
         (=
          @x6
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
            @x3)
           @x5))))))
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

; QUERY ID: (Pulse.C.Types.Union.ununion_field_and_drop, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



(declare-fun
 Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb
 (Term Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(36,121-469,33); use=Pulse.C.Types.Union.fsti(441,9-469,33)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (HasType
     (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb))
  :named refinement_kinding_Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(36,121-469,33); use=Pulse.C.Types.Union.fsti(441,9-469,33)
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
     (@x10 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Union.fsti(433,8-469,33); use=Pulse.C.Types.Union.fsti(441,9-469,33)
      (=
       @x2
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
         @x4)
        @x5))
      ;; def=Pulse.C.Types.Union.fsti(442,20-469,33); use=Pulse.C.Types.Union.fsti(442,10-469,33)
      (=
       @x6
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
         @x4)
        @x5))
      ;; def=Pulse.C.Types.Union.fsti(36,121-469,33); use=Pulse.C.Types.Union.fsti(443,12-469,33)
      (=
       (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x7 @x3 @x8 @x4) @x9)
       (Pulse.C.Types.Union.union_set_field
        @x7
        @x3
        @x8
        @x4
        @x5
        (FStar.Pervasives.coerce_eq
         U_zero
         @x2
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
           @x4)
          @x5)
         Tm_unit
         (FStar.Ghost.reveal U_zero @x2 @x10))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb))
  :named refinement_interpretation_Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb))
; haseq for Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Union.fsti(36,121-469,33); use=Pulse.C.Types.Union.fsti(441,9-469,33)
  (forall
    ((@x0 Term)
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
       (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_45f96d2db4877422ad4baefbc4f2ecdb))
  :named haseqTm_refine_45f96d2db4877422ad4baefbc4f2ecdb))







; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (v': FStar.Ghost.erased t') (r': Pulse.C.Types.Base.ref td')
;   (res: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;   (__:
;   Prims.squash (t' == fields.fd_type field /\ td' == fields.fd_typedef field /\
;       res ==
;       Pulse.C.Types.Union.union_set_field tn n fields field (FStar.Pervasives.coerce_eq () v')))
;   (__: Prims.unit) (__: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;   (__:
;   Prims.squash (t' == fields.fd_type field /\ td' == fields.fd_typedef field /\
;       __ == Pulse.C.Types.Union.union_set_field tn n fields field (FStar.Pervasives.coerce_eq () v')
;     )).
;   t' == fields.fd_type field /\ td' == fields.fd_typedef field /\
;   __ == Pulse.C.Types.Union.union_set_field tn n fields field (FStar.Pervasives.coerce_eq () v')
; Context: While encoding a query
; @Pulse.C.Types.Union.fsti(471,2-471,5): check_return
; @Pulse.C.Types.Union.fsti(471,2-471,5): Tm_Return
; @Pulse.C.Types.Union.fsti(470,2-471,5): check_bind
; @Pulse.C.Types.Union.fsti(470,2-471,5): Tm_Bind
; @Pulse.C.Types.Union.fsti(470,2-471,5): check_bind
; @Pulse.C.Types.Union.fsti(470,2-471,5): Tm_Bind
; @Pulse.C.Types.Union.fsti(468,1-471,5): check_bind
; @Pulse.C.Types.Union.fsti(468,1-471,5): Tm_Bind
; @Pulse.C.Types.Union.fsti(468,1-471,5): check_tot_bind
; @Pulse.C.Types.Union.fsti(468,1-471,5): Tm_TotBind
; @Pulse.C.Types.Union.fsti(468,1-471,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Union.ununion_field_and_drop] (...)’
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
      (@x12 Term)
      (@x13 Term)
      (@x14 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType
        @x4
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)))
       (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x6 (Tm_type U_zero))
       (HasType @x7 (Pulse.C.Types.Base.typedef @x6))
       (HasType @x8 (FStar.Ghost.erased U_zero @x6))
       (HasType @x9 (Pulse.C.Types.Base.ref @x6 @x7))
       (HasType @x10 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x11
        (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x6 @x1 @x3 @x5 @x7 @x0 @x2 @x10 @x8))
       (HasType @x12 Prims.unit)
       (HasType @x13 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x14
        (Tm_refine_45f96d2db4877422ad4baefbc4f2ecdb @x6 @x1 @x3 @x5 @x7 @x0 @x2 @x13 @x8)))
      ;; def=Pulse.C.Types.Union.fsti(31,0-466,90); use=Pulse.C.Types.Union.fsti(452,32-466,90)
      (and
       ;; def=Pulse.C.Types.Union.fsti(452,32-464,32); use=Pulse.C.Types.Union.fsti(452,32-464,32)
       (or
        label_1
        ;; def=Pulse.C.Types.Union.fsti(452,32-464,32); use=Pulse.C.Types.Union.fsti(452,32-464,32)
        (=
         @x6
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x5)))
       ;; def=Pulse.C.Types.Union.fsti(452,32-465,36); use=Pulse.C.Types.Union.fsti(452,32-465,36)
       (or
        label_2
        ;; def=Pulse.C.Types.Union.fsti(452,32-465,36); use=Pulse.C.Types.Union.fsti(452,32-465,36)
        (=
         @x7
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
           @x3)
          @x5)))
       ;; def=Pulse.C.Types.Union.fsti(31,0-466,90); use=Pulse.C.Types.Union.fsti(452,32-466,90)
       (or
        label_3
        ;; def=Pulse.C.Types.Union.fsti(31,0-466,90); use=Pulse.C.Types.Union.fsti(452,32-466,90)
        (=
         (FStar.Ghost.reveal U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3) @x13)
         (Pulse.C.Types.Union.union_set_field
          @x0
          @x1
          @x2
          @x3
          @x5
          (FStar.Pervasives.coerce_eq
           U_zero
           @x6
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
             @x3)
            @x5)
           Tm_unit
           (FStar.Ghost.reveal U_zero @x6 @x8)))))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Union.ununion_field_and_drop, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)





; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (t': Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (td': Pulse.C.Types.Base.typedef t').
;     t' == fields.fd_type field ==>
;     fields.fd_def field /\
;     (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;         fields.fd_typedef field == pure_result ==> fields.fd_type field == t')
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Union.union_switch_field0’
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
   ;; def=Pulse.C.Types.Union.fsti(478,0-495,75); use=Pulse.C.Types.Union.fsti(478,0-495,75)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_type U_zero))
       (HasType @x3 Prims.string)
       (HasType @x4 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4)))
       (HasType
        @x6
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x3 @x4)))
       (HasType @x7 (Pulse.C.Types.Fields.field_t @x1 @x4)))
      ;; def=Pulse.C.Types.Union.fsti(479,8-495,75); use=Pulse.C.Types.Union.fsti(479,8-495,75)
      (forall ((@x8 Term))
       (! (implies
         (and
          (HasType @x8 (Pulse.C.Types.Base.typedef @x2))
          ;; def=Pulse.C.Types.Union.fsti(488,4-488,31); use=Pulse.C.Types.Union.fsti(488,4-488,31)
          (=
           @x2
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
             @x4)
            @x7)))
         ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(489,18-489,28)
         (and
          ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(489,18-489,28)
          (or
           label_1
           ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(489,18-489,28)
           (BoxBool_proj_0
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
              @x4)
             @x7)))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(489,18-489,28)
          (forall ((@x9 Term))
           (! (implies
             (and
              (HasType
               @x9
               (Pulse.C.Types.Base.typedef
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                  @x4)
                 @x7)))
              ;; def=Pulse.C.Types.Union.fsti(487,8-489,34); use=Pulse.C.Types.Union.fsti(489,4-489,34)
              (=
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                  @x1)
                 @x4)
                @x7)
               @x9))
             ;; def=Pulse.C.Types.Union.fsti(481,3-481,5); use=Pulse.C.Types.Union.fsti(489,11-489,34)
             (or
              label_2
              ;; def=Pulse.C.Types.Union.fsti(481,3-481,5); use=Pulse.C.Types.Union.fsti(489,11-489,34)
              (=
               (ApplyTT
                (ApplyTT
                 (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                 @x4)
                @x7)
               @x2)))
            :qid @query.2))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Union.union_switch_field0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)






; Encoding query formula : forall (tn: Type0) (tf: Type0) (t': Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (td': Pulse.C.Types.Base.typedef t')
;   (sq_t': Prims.squash (t' == fields.fd_type field))
;   (sq_td': Prims.squash (td' == fields.fd_typedef field)).
;   (* - Could not prove post-condition *)
;   t' == fields.fd_type field /\ td' == fields.fd_typedef field
; Context: While encoding a query
; While typechecking the top-level declaration ‘let union_switch_field1’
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
      (@x10 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_type U_zero))
       (HasType @x3 Prims.string)
       (HasType @x4 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4)))
       (HasType
        @x6
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x3 @x4)))
       (HasType @x7 (Pulse.C.Types.Fields.field_t @x1 @x4))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x2))
       (HasType @x9 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x2 @x1 @x4 @x7))
       (HasType @x10 (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x8 @x1 @x4 @x7)))
      ;; def=Pulse.C.Types.Union.fsti(488,4-489,34); use=Pulse.C.Types.Union.fsti(515,33-515,36)
      (and
       ;; def=Pulse.C.Types.Union.fsti(488,4-488,31); use=Pulse.C.Types.Union.fsti(515,33-515,36)
       (or
        label_1
        ;; def=Pulse.C.Types.Union.fsti(488,4-488,31); use=Pulse.C.Types.Union.fsti(515,33-515,36)
        (=
         @x2
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x4)
          @x7)))
       ;; def=Pulse.C.Types.Union.fsti(489,4-489,34); use=Pulse.C.Types.Union.fsti(515,33-515,36)
       (or
        label_2
        ;; def=Pulse.C.Types.Union.fsti(489,4-489,34); use=Pulse.C.Types.Union.fsti(515,33-515,36)
        (=
         @x8
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
           @x4)
          @x7)))))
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

; QUERY ID: (Pulse.C.Types.Union.union_switch_field1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)






; Encoding query formula : forall (tn: Type0) (tf: Type0) (t': Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (td': Pulse.C.Types.Base.typedef t')
;   (sq_t': Prims.squash (t' == fields.fd_type field)).
;   fields.fd_def field /\
;   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;       fields.fd_typedef field == pure_result ==> fields.fd_type field == t')
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let union_switch_field1’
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
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_type U_zero))
       (HasType @x3 Prims.string)
       (HasType @x4 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4)))
       (HasType
        @x6
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x3 @x4)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x3 @x4)))
       (HasType @x7 (Pulse.C.Types.Fields.field_t @x1 @x4))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x2))
       (HasType @x9 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x2 @x1 @x4 @x7)))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(515,2-515,36)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(515,2-515,36)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(515,2-515,36)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
           @x4)
          @x7)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(515,2-515,36)
       (forall ((@x10 Term))
        (! (implies
          (and
           (HasType
            @x10
            (Pulse.C.Types.Base.typedef
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
               @x4)
              @x7)))
           ;; def=Pulse.C.Types.Union.fsti(507,8-509,49); use=Pulse.C.Types.Union.fsti(515,2-515,36)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
              @x4)
             @x7)
            @x10))
          ;; def=Pulse.C.Types.Union.fsti(501,3-501,5); use=Pulse.C.Types.Union.fsti(509,26-509,49)
          (or
           label_2
           ;; def=Pulse.C.Types.Union.fsti(501,3-501,5); use=Pulse.C.Types.Union.fsti(515,2-515,36)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
              @x4)
             @x7)
            @x2)))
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

; QUERY ID: (Pulse.C.Types.Union.union_switch_field1, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)






; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (sq_t': Prims.squash (t' == fields.fd_type field))
;   (sq_td': Prims.squash (td' == fields.fd_typedef field)) (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   t' == fields.fd_type field /\ td' == fields.fd_typedef field
; Context: While encoding a query
; While typechecking the top-level declaration ‘let union_switch_field’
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
      (@x11 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x7 (Tm_type U_zero))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x7))
       (HasType @x9 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x7 @x1 @x3 @x6))
       (HasType @x10 (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x8 @x1 @x3 @x6))
       (HasType @x11 Prims.unit))
      ;; def=Pulse.C.Types.Union.fsti(488,4-489,34); use=Pulse.C.Types.Union.fsti(540,4-540,7)
      (and
       ;; def=Pulse.C.Types.Union.fsti(488,4-488,31); use=Pulse.C.Types.Union.fsti(540,4-540,7)
       (or
        label_1
        ;; def=Pulse.C.Types.Union.fsti(488,4-488,31); use=Pulse.C.Types.Union.fsti(540,4-540,7)
        (=
         @x7
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x6)))
       ;; def=Pulse.C.Types.Union.fsti(489,4-489,34); use=Pulse.C.Types.Union.fsti(540,4-540,7)
       (or
        label_2
        ;; def=Pulse.C.Types.Union.fsti(489,4-489,34); use=Pulse.C.Types.Union.fsti(540,4-540,7)
        (=
         @x8
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
           @x3)
          @x6)))))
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

; QUERY ID: (Pulse.C.Types.Union.union_switch_field, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)






; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Union.union_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Union.union0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (sq_t': Prims.squash (t' == fields.fd_type field)).
;   fields.fd_def field /\
;   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;       fields.fd_typedef field == pure_result ==> fields.fd_type field == t')
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let union_switch_field’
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
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Union.union_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Union.union0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x7 (Tm_type U_zero))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x7))
       (HasType @x9 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x7 @x1 @x3 @x6)))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Union.fsti(536,2-540,7)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(536,2-540,7)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Union.fsti(536,2-540,7)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
           @x3)
          @x6)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Union.fsti(536,2-540,7)
       (forall ((@x10 Term))
        (! (implies
          (and
           (HasType
            @x10
            (Pulse.C.Types.Base.typedef
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
               @x3)
              @x6)))
           ;; def=Pulse.C.Types.Union.fsti(527,9-529,70); use=Pulse.C.Types.Union.fsti(536,2-540,7)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
              @x3)
             @x6)
            @x10))
          ;; def=Pulse.C.Types.Union.fsti(526,4-526,6); use=Pulse.C.Types.Union.fsti(529,47-529,70)
          (or
           label_2
           ;; def=Pulse.C.Types.Union.fsti(526,4-526,6); use=Pulse.C.Types.Union.fsti(536,2-540,7)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
              @x3)
             @x6)
            @x7)))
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

; QUERY ID: (Pulse.C.Types.Union.union_switch_field, 2)
; STATUS: unsat
