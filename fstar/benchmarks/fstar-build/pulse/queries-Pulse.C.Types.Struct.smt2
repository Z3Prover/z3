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
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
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
; Constructor
(declare-fun Pulse.C.Types.Fields.field_description_t (Term) Term)
; token
(declare-fun Pulse.C.Types.Fields.field_description_t@tok () Term)
(declare-fun Pulse.C.Types.Fields.field_t (Term Term) Term)
(declare-fun Pulse.C.Types.Fields.nonempty_field_description_t (Term) Term)
(declare-fun Pulse.C.Types.Struct.struct_get_field (Term Term Term Term Term Term) Term)
(declare-fun Pulse.C.Types.Struct.struct_set_field (Term Term Term Term Term Term Term) Term)
(declare-fun Pulse.C.Types.Struct.struct_t0 (Term Term Term Term) Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
; projectee: field_description_t t -> _: Prims.string -> Prims.GTot Prims.bool
(declare-fun Tm_arrow_118b3edc17bb976f3e83db00f17debeb () Term)
; s: Prims.string -> Type0
(declare-fun Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; s: Prims.string -> Prims.Pure (Pulse.C.Types.Base.typedef (fd_type s))
(declare-fun Tm_arrow_cc77cf6f347bd6e4b731dbf0455ca094 (Term Term) Term)
; projectee: field_description_t t -> _: Prims.string -> Type0
(declare-fun Tm_arrow_d7483bd81a8bcb3dc9a338cab2482f45 () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; _: Prims.string -> Prims.GTot Prims.bool
(declare-fun Tm_ghost_arrow_7fedbf516c8569188575181255ee3bf3 () Term)
(declare-fun Tm_refine_036b72f03422dc4aa19e5049f03e791a (Term) Term)
(declare-fun Tm_refine_1a60a361e61885d5042d1e902f40252d (Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_4bf7b7074f7973c969c3671e7e41fecf (Term Term) Term)
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_e9ce25a58df773553be635a34a264039 (Term Term) Term)
(declare-fun Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca (Term) Term)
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
; Equation for Pulse.C.Types.Fields.field_t
;;; Fact-ids: Name Pulse.C.Types.Fields.field_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(32,4-32,11); use=Pulse.C.Types.Fields.fsti(32,4-32,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.C.Types.Fields.field_t @x0 @x1) (Tm_refine_1a60a361e61885d5042d1e902f40252d @x0 @x1))
    :pattern ((Pulse.C.Types.Fields.field_t @x0 @x1))
    :qid equation_Pulse.C.Types.Fields.field_t))
  :named equation_Pulse.C.Types.Fields.field_t))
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
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
; kinding_Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca
;;; Fact-ids: Name Pulse.C.Typestring.mk_string_t; Namespace Pulse.C.Typestring
(assert
 (! (HasType Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_480e7b38d07c8b22bf01a5adb26e64ca))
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
; Lemma: Pulse.C.Types.Struct.struct_get_field_same
;;; Fact-ids: Name Pulse.C.Types.Struct.struct_get_field_same; Namespace Pulse.C.Types.Struct
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
      (HasType @x4 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))
      (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
      (HasType
       @x6
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
         @x3)
        @x5)))
     ;; def=Pulse.C.Types.Struct.fsti(71,2-71,60); use=Pulse.C.Types.Struct.fsti(71,2-71,60)
     (=
      (Pulse.C.Types.Struct.struct_get_field
       @x0
       @x1
       @x2
       @x3
       (Pulse.C.Types.Struct.struct_set_field @x0 @x1 @x2 @x3 @x5 @x6 @x4)
       @x5)
      @x6))
    :pattern
     ((Pulse.C.Types.Struct.struct_get_field
       @x0
       @x1
       @x2
       @x3
       (Pulse.C.Types.Struct.struct_set_field @x0 @x1 @x2 @x3 @x5 @x6 @x4)
       @x5))
    :qid lemma_Pulse.C.Types.Struct.struct_get_field_same))
  :named lemma_Pulse.C.Types.Struct.struct_get_field_same))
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
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_empty; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(22,12-22,85); use=Pulse.C.Types.Fields.fsti(22,12-22,85)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_4bf7b7074f7973c969c3671e7e41fecf @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4bf7b7074f7973c969c3671e7e41fecf @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4bf7b7074f7973c969c3671e7e41fecf))
  :named refinement_kinding_Tm_refine_4bf7b7074f7973c969c3671e7e41fecf))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Fields.nonempty_field_description_t; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(29,2-29,54); use=Pulse.C.Types.Fields.fsti(29,2-29,54)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca @x0) (Tm_type (U_succ U_zero)))
    :pattern ((HasType (Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca @x0) (Tm_type (U_succ U_zero))))
    :qid refinement_kinding_Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca))
  :named refinement_kinding_Tm_refine_f0ed65da7f373e78901df8b6e1dec4ca))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Struct.struct_get_field; Namespace Pulse.C.Types.Struct
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(40,4-40,20); use=Pulse.C.Types.Struct.fsti(40,4-40,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
      (HasType @x4 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))
      (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3)))
     (HasType
      (Pulse.C.Types.Struct.struct_get_field @x0 @x1 @x2 @x3 @x4 @x5)
      (ApplyTT
       (ApplyTT
        (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
        @x3)
       @x5)))
    :pattern ((Pulse.C.Types.Struct.struct_get_field @x0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.C.Types.Struct.struct_get_field))
  :named typing_Pulse.C.Types.Struct.struct_get_field))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Struct.struct_set_field; Namespace Pulse.C.Types.Struct
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(38,4-38,20); use=Pulse.C.Types.Struct.fsti(38,4-38,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
      (HasType @x4 (Pulse.C.Types.Fields.field_t @x1 @x3))
      (HasType
       @x5
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
         @x3)
        @x4))
      (HasType @x6 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
     (HasType
      (Pulse.C.Types.Struct.struct_set_field @x0 @x1 @x2 @x3 @x4 @x5 @x6)
      (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
    :pattern ((Pulse.C.Types.Struct.struct_set_field @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Pulse.C.Types.Struct.struct_set_field))
  :named typing_Pulse.C.Types.Struct.struct_set_field))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Struct.struct_t0; Namespace Pulse.C.Types.Struct
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,4-33,13); use=Pulse.C.Types.Struct.fsti(33,4-33,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1)))
     (HasType (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :pattern ((Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))
    :qid typing_Pulse.C.Types.Struct.struct_t0))
  :named typing_Pulse.C.Types.Struct.struct_t0))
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)





; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (s: Pulse.C.Types.Struct.struct_t0 tn n fields)
;   (field: Pulse.C.Types.Fields.field_t fields)
;   (v: fields.fd_type field)
;   (field': Pulse.C.Types.Fields.field_t fields).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       forall (any_result: fields.fd_type field').
;         Pulse.C.Types.Struct.struct_get_field (Pulse.C.Types.Struct.struct_set_field field v s)
;           field' ==
;         any_result ==>
;         (forall (k: Prims.pure_post (fields.fd_type field')).
;             (forall (x: fields.fd_type field'). {:pattern Prims.guard_free (k x)} k x) ==>
;             field' = field == true ==>
;             Prims.has_type v
;               ((match fields as proj_ret returns$ _: Prims.string -> Type0 with
;                   | { fd_def = _ ; fd_empty = _ ; fd_type = fd_type ; fd_typedef = _ } -> fd_type) field'
;                 ))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           Pulse.C.Types.Struct.struct_get_field (Pulse.C.Types.Struct.struct_set_field field v s)
;             field' ==
;           (match field' = field with
;             | true -> v
;             | _ -> Pulse.C.Types.Struct.struct_get_field s field') ==>
;           p pure_result) ==>
;       (forall (k: Prims.pure_post Prims.unit).
;           (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;           (field' = field == true ==> (forall (any_result: Prims.unit). k any_result)) /\
;           (~(field' = field = true) ==>
;             (forall (b: Prims.bool).
;                 field' = field == b ==>
;                 field' <> field /\
;                 (forall (pure_result: Prims.unit).
;                     Pulse.C.Types.Struct.struct_get_field (Pulse.C.Types.Struct.struct_set_field field
;                           v
;                           s)
;                       field' ==
;                     Pulse.C.Types.Struct.struct_get_field s field' ==>
;                     k pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let struct_get_field_pat’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))
       (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType
        @x6
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
          @x3)
         @x5))
       (HasType @x7 (Pulse.C.Types.Fields.field_t @x1 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.C.Types.Struct.fsti(99,2-101,46); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
       (forall ((@x8 Term))
        (! (implies
          (HasType @x8 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
          (forall ((@x9 Term))
           (! (implies
             (and
              (HasType
               @x9
               (ApplyTT
                (ApplyTT
                 (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                 @x3)
                @x7))
              ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
              (=
               (Pulse.C.Types.Struct.struct_get_field
                @x0
                @x1
                @x2
                @x3
                (Pulse.C.Types.Struct.struct_set_field @x0 @x1 @x2 @x3 @x5 @x6 @x4)
                @x7)
               @x9))
             ;; def=Pulse.C.Types.Struct.fsti(99,2-101,46); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
             (forall ((@x10 Term))
              (! (implies
                (and
                 (HasType
                  @x10
                  (Prims.pure_post
                   U_zero
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                      @x1)
                     @x3)
                    @x7)))
                 ;; def=Prims.fst(368,29-368,90); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
                 (forall ((@x11 Term))
                  (! ;; def=Prims.fst(368,86-368,89); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
                   (Valid
                    ;; def=Prims.fst(368,86-368,89); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
                    (ApplyTT @x10 @x11))
                   :pattern ((ApplyTT @x10 @x11))
                   :qid @query.4))
                 ;; def=Pulse.C.Types.Struct.fsti(97,63-97,77); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
                 (=
                  (Prims.op_Equality (Pulse.C.Types.Fields.field_t @x1 @x3) @x7 @x5)
                  (BoxBool true)))
                ;; def=Pulse.C.Types.Struct.fsti(94,3-94,4); use=Pulse.C.Types.Struct.fsti(97,83-97,84)
                (or
                 label_1
                 (HasType
                  @x6
                  (ApplyTT
                   (let ((@lb11 @x3)) (Pulse.C.Types.Fields.Mkfield_description_t_@fd_type @lb11))
                   @x7))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
           (forall ((@x9 Term))
            (! (implies
              (and
               (or label_2 (HasType @x9 Prims.unit))
               ;; def=Pulse.C.Types.Struct.fsti(97,2-97,117); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
               (or
                label_3
                ;; def=Pulse.C.Types.Struct.fsti(97,2-97,117); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
                (=
                 (Pulse.C.Types.Struct.struct_get_field
                  @x0
                  @x1
                  @x2
                  @x3
                  (Pulse.C.Types.Struct.struct_set_field @x0 @x1 @x2 @x3 @x5 @x6 @x4)
                  @x7)
                 (let ((@lb10 (Prims.op_Equality (Pulse.C.Types.Fields.field_t @x1 @x3) @x7 @x5)))
                  (ite
                   (= @lb10 (BoxBool true))
                   @x6
                   (Pulse.C.Types.Struct.struct_get_field @x0 @x1 @x2 @x3 @x4 @x7))))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
               (ApplyTT @x8 @x9)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
                (ApplyTT @x8 @x9)))
             :qid @query.6)))
          ;; def=Prims.fst(368,4-368,99); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
          (forall ((@x9 Term))
           (! (implies
             (and
              (HasType @x9 (Prims.pure_post U_zero Prims.unit))
              ;; def=Prims.fst(368,4-368,99); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
              (forall ((@x10 Term))
               (! (implies
                 ;; def=Prims.fst(368,75-368,81); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
                 (Valid
                  ;; def=Prims.fst(368,75-368,81); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
                  (ApplyTT @x8 @x10))
                 ;; def=Prims.fst(368,86-368,89); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
                 (Valid
                  ;; def=Prims.fst(368,86-368,89); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
                  (ApplyTT @x9 @x10)))
                :weight 0
                :pattern ((ApplyTT @x9 @x10))
                :qid @query.8)))
             ;; def=Prims.fst(355,2-355,39); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
             (and
              (implies
               ;; def=Pulse.C.Types.Struct.fsti(99,5-99,19); use=Pulse.C.Types.Struct.fsti(99,5-99,19)
               (= (Prims.op_Equality (Pulse.C.Types.Fields.field_t @x1 @x3) @x7 @x5) (BoxBool true))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
               (forall ((@x10 Term))
                (! (implies
                  (HasType @x10 Prims.unit)
                  ;; def=Prims.fst(419,90-419,102); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
                  (Valid
                   ;; def=Prims.fst(419,90-419,102); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
                   (ApplyTT @x9 @x10)))
                 :qid @query.9)))
              (implies
               ;; def=Prims.fst(355,19-355,21); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
               (not
                ;; def=Pulse.C.Types.Struct.fsti(99,5-99,19); use=Pulse.C.Types.Struct.fsti(99,5-99,19)
                (= (Prims.op_Equality (Pulse.C.Types.Fields.field_t @x1 @x3) @x7 @x5) (BoxBool true)))
               ;; def=Prims.fst(381,28-381,49); use=Pulse.C.Types.Struct.fsti(99,2-101,46)
               (forall ((@x10 Term))
                (! (implies
                  (and
                   (HasType @x10 Prims.bool)
                   ;; def=Pulse.C.Types.Struct.fsti(99,5-101,46); use=Pulse.C.Types.Struct.fsti(99,5-101,46)
                   (= (Prims.op_Equality (Pulse.C.Types.Fields.field_t @x1 @x3) @x7 @x5) @x10))
                  ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(101,7-101,29)
                  (and
                   ;; def=Pulse.C.Types.Struct.fsti(84,12-84,29); use=Pulse.C.Types.Struct.fsti(101,7-101,29)
                   (or
                    label_4
                    ;; def=Pulse.C.Types.Struct.fsti(84,12-84,29); use=Pulse.C.Types.Struct.fsti(101,7-101,29)
                    (not (= @x7 @x5)))
                   ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(101,7-101,29)
                   (forall ((@x11 Term))
                    (! (implies
                      (and
                       (HasType @x11 Prims.unit)
                       ;; def=Pulse.C.Types.Struct.fsti(85,11-85,94); use=Pulse.C.Types.Struct.fsti(101,7-101,29)
                       (=
                        (Pulse.C.Types.Struct.struct_get_field
                         @x0
                         @x1
                         @x2
                         @x3
                         (Pulse.C.Types.Struct.struct_set_field @x0 @x1 @x2 @x3 @x5 @x6 @x4)
                         @x7)
                        (Pulse.C.Types.Struct.struct_get_field @x0 @x1 @x2 @x3 @x4 @x7)))
                      ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Struct.fsti(101,7-101,29)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Struct.fsti(101,7-101,29)
                       (ApplyTT @x9 @x11)))
                     :qid @query.11))))
                 :qid @query.10)))))
            :qid @query.7)))
         :qid @query.5))))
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

; QUERY ID: (Pulse.C.Types.Struct.struct_get_field_pat, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.C.Types.Base.fractionable (Term Term Term) Term)
(declare-fun Pulse.C.Types.Base.unknown (Term Term) Term)
(declare-fun Pulse.C.Types.Struct.struct0 (Term Term Term Term) Term)
(declare-fun Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 (Term Term) Term)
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
;;; Fact-ids: Name Pulse.C.Types.Base.unknown; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(57,14-57,15); use=Pulse.C.Types.Base.fsti(57,48-57,49)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ffc00121b6541d95c2aa627eb583ffd5))
  :named refinement_kinding_Tm_refine_ffc00121b6541d95c2aa627eb583ffd5))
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
;;; Fact-ids: Name Pulse.C.Types.Struct.struct0; Namespace Pulse.C.Types.Struct
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(104,4-104,11); use=Pulse.C.Types.Struct.fsti(104,4-104,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1)))
     (HasType
      (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)
      (Pulse.C.Types.Base.typedef (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))))
    :pattern ((Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3))
    :qid typing_Pulse.C.Types.Struct.struct0))
  :named typing_Pulse.C.Types.Struct.struct0))
(push) ;; push{1
(declare-fun label_1 () Bool)



; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (field: Pulse.C.Types.Fields.field_t fields)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (ghost_result: Pulse.C.Types.Struct.struct_t0 tn n fields).
;     Pulse.C.Types.Base.fractionable (Pulse.C.Types.Struct.struct0 tn n fields) ghost_result ==>
;     Pulse.C.Types.Base.unknown (Pulse.C.Types.Struct.struct0 tn n fields) == ghost_result ==>
;     (forall (any_result: fields.fd_type field).
;         Pulse.C.Types.Struct.struct_get_field (Pulse.C.Types.Base.unknown (Pulse.C.Types.Struct.struct0
;                   tn
;                   n
;                   fields))
;           field ==
;         any_result ==>
;         fields.fd_def field)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Struct.struct_get_field_unknown’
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
   ;; def=Pulse.C.Types.Struct.fsti(111,0-119,67); use=Pulse.C.Types.Struct.fsti(111,0-119,67)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Struct.fsti(118,21-118,28)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))
          ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Struct.fsti(118,21-118,28)
          (Valid
           ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Struct.fsti(118,21-118,28)
           (Pulse.C.Types.Base.fractionable
            (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
            (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)
            @x6))
          ;; def=Pulse.C.Types.Struct.fsti(45,3-118,51); use=Pulse.C.Types.Struct.fsti(118,2-118,95)
          (=
           (Pulse.C.Types.Base.unknown
            (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
            (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3))
           @x6))
         ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(118,2-118,95)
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
             ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Struct.fsti(118,2-118,95)
             (=
              (Pulse.C.Types.Struct.struct_get_field
               @x0
               @x1
               @x2
               @x3
               (Pulse.C.Types.Base.unknown
                (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3))
               @x4)
              @x7))
            ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(118,77-118,87)
            (or
             label_1
             ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(118,77-118,87)
             (BoxBool_proj_0
              (ApplyTT
               (ApplyTT
                (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
                @x3)
               @x4))))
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

; QUERY ID: (Pulse.C.Types.Struct.struct_get_field_unknown, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.C.Types.Base.full (Term Term Term) Term)
(declare-fun Pulse.C.Types.Base.uninitialized (Term Term) Term)
(declare-fun Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef (Term Term) Term)
(declare-fun Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok () Term)
; s: Prims.string -> Prims.Pure (Pulse.C.Types.Base.typedef (projectee.fd_type s))
(declare-fun Tm_arrow_141f7b96f219e49c6f942f924fc69088 (Term Term) Term)
; projectee: field_description_t t -> s: Prims.string   -> Prims.Pure (Pulse.C.Types.Base.typedef (projectee.fd_type s))
(declare-fun Tm_arrow_b569f78d969b941a20b001e2c3a2241f () Term)
(declare-fun Tm_refine_6e5dac50981975167bb3e621090e727d (Term Term Term) Term)
(declare-fun Tm_refine_bfec81a749d9864e899046966b12a6a3 (Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.C.Types.Fields.field_description_cons0; Namespace Pulse.C.Types.Fields
(assert
 (! (Valid
   (ApplyTT
    __uu__PartialApp
    Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok))
  :named @kick_partial_app_c9aa3bf41060a365e44cc1c118b2dbb5))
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
; haseq for Tm_refine_bfec81a749d9864e899046966b12a6a3
;;; Fact-ids: Name Pulse.C.Types.Base.uninitialized; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(53,20-53,21); use=Pulse.C.Types.Base.fsti(53,54-53,55)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bfec81a749d9864e899046966b12a6a3 @x0 @x1)))
     (Valid (Prims.hasEq U_zero @x0)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bfec81a749d9864e899046966b12a6a3 @x0 @x1))))
    :qid haseqTm_refine_bfec81a749d9864e899046966b12a6a3))
  :named haseqTm_refine_bfec81a749d9864e899046966b12a6a3))
; kinding_Tm_arrow_141f7b96f219e49c6f942f924fc69088
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef; Namespace Pulse.C.Types.Fields
(assert
 (! ;; def=Pulse.C.Types.Fields.fsti(24,19-24,56); use=Pulse.C.Types.Fields.fsti(24,19-24,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_141f7b96f219e49c6f942f924fc69088 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_141f7b96f219e49c6f942f924fc69088 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_141f7b96f219e49c6f942f924fc69088))
  :named kinding_Tm_arrow_141f7b96f219e49c6f942f924fc69088))
; kinding_Tm_arrow_b569f78d969b941a20b001e2c3a2241f
;;; Fact-ids: Name Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef; Namespace Pulse.C.Types.Fields
(assert
 (! (HasType Tm_arrow_b569f78d969b941a20b001e2c3a2241f (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_b569f78d969b941a20b001e2c3a2241f))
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
; Lemma: Pulse.C.Types.Struct.struct_get_field_unknown
;;; Fact-ids: Name Pulse.C.Types.Struct.struct_get_field_unknown; Namespace Pulse.C.Types.Struct
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
      (HasType @x4 (Pulse.C.Types.Fields.field_t @x1 @x3)))
     ;; def=Pulse.C.Types.Struct.fsti(118,2-118,95); use=Pulse.C.Types.Struct.fsti(118,2-118,95)
     (=
      (Pulse.C.Types.Struct.struct_get_field
       @x0
       @x1
       @x2
       @x3
       (Pulse.C.Types.Base.unknown
        (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
        (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3))
       @x4)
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
    :pattern
     ((Pulse.C.Types.Struct.struct_get_field
       @x0
       @x1
       @x2
       @x3
       (Pulse.C.Types.Base.unknown
        (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
        (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3))
       @x4))
    :qid lemma_Pulse.C.Types.Struct.struct_get_field_unknown))
  :named lemma_Pulse.C.Types.Struct.struct_get_field_unknown))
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
;;; Fact-ids: Name Pulse.C.Types.Base.uninitialized; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(53,20-53,21); use=Pulse.C.Types.Base.fsti(53,54-53,55)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bfec81a749d9864e899046966b12a6a3 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=Pulse.C.Types.Base.fsti(55,21-55,30); use=Pulse.C.Types.Base.fsti(55,21-55,30)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(55,21-55,30); use=Pulse.C.Types.Base.fsti(55,21-55,30)
       (Pulse.C.Types.Base.full @x2 @x3 @x1))
      ;; def=Pulse.C.Types.Base.fsti(55,34-55,51); use=Pulse.C.Types.Base.fsti(55,34-55,51)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(55,34-55,51); use=Pulse.C.Types.Base.fsti(55,34-55,51)
       (Pulse.C.Types.Base.fractionable @x2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bfec81a749d9864e899046966b12a6a3 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_bfec81a749d9864e899046966b12a6a3))
  :named refinement_interpretation_Tm_refine_bfec81a749d9864e899046966b12a6a3))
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
;;; Fact-ids: Name Pulse.C.Types.Base.uninitialized; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(53,20-53,21); use=Pulse.C.Types.Base.fsti(53,54-53,55)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_bfec81a749d9864e899046966b12a6a3 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bfec81a749d9864e899046966b12a6a3 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bfec81a749d9864e899046966b12a6a3))
  :named refinement_kinding_Tm_refine_bfec81a749d9864e899046966b12a6a3))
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
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.uninitialized; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(53,4-53,17); use=Pulse.C.Types.Base.fsti(53,4-53,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.C.Types.Base.typedef @x0)))
     (HasType
      (Pulse.C.Types.Base.uninitialized @x0 @x1)
      (Tm_refine_bfec81a749d9864e899046966b12a6a3 @x0 @x1)))
    :pattern ((Pulse.C.Types.Base.uninitialized @x0 @x1))
    :qid typing_Pulse.C.Types.Base.uninitialized))
  :named typing_Pulse.C.Types.Base.uninitialized))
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
(push) ;; push{1
(declare-fun label_1 () Bool)



; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (field: Pulse.C.Types.Fields.field_t fields)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (ghost_result: Pulse.C.Types.Struct.struct_t0 tn n fields).
;     Pulse.C.Types.Base.full (Pulse.C.Types.Struct.struct0 tn n fields) ghost_result /\
;     Pulse.C.Types.Base.fractionable (Pulse.C.Types.Struct.struct0 tn n fields) ghost_result ==>
;     Pulse.C.Types.Base.uninitialized (Pulse.C.Types.Struct.struct0 tn n fields) == ghost_result ==>
;     (forall (any_result: fields.fd_type field).
;         Pulse.C.Types.Struct.struct_get_field (Pulse.C.Types.Base.uninitialized (Pulse.C.Types.Struct.struct0
;                   tn
;                   n
;                   fields))
;           field ==
;         any_result ==>
;         fields.fd_def field)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Struct.struct_get_field_uninitialized’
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
   ;; def=Pulse.C.Types.Struct.fsti(121,0-129,73); use=Pulse.C.Types.Struct.fsti(121,0-129,73)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Struct.fsti(128,21-128,34)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))
          ;; def=Pulse.C.Types.Base.fsti(55,21-55,30); use=Pulse.C.Types.Struct.fsti(128,21-128,34)
          (Valid
           ;; def=Pulse.C.Types.Base.fsti(55,21-55,30); use=Pulse.C.Types.Struct.fsti(128,21-128,34)
           (Pulse.C.Types.Base.full
            (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
            (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)
            @x6))
          ;; def=Pulse.C.Types.Base.fsti(55,34-55,51); use=Pulse.C.Types.Struct.fsti(128,21-128,34)
          (Valid
           ;; def=Pulse.C.Types.Base.fsti(55,34-55,51); use=Pulse.C.Types.Struct.fsti(128,21-128,34)
           (Pulse.C.Types.Base.fractionable
            (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
            (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)
            @x6))
          ;; def=Pulse.C.Types.Struct.fsti(45,3-128,57); use=Pulse.C.Types.Struct.fsti(128,2-128,107)
          (=
           (Pulse.C.Types.Base.uninitialized
            (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
            (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3))
           @x6))
         ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(128,2-128,107)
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
             ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Struct.fsti(128,2-128,107)
             (=
              (Pulse.C.Types.Struct.struct_get_field
               @x0
               @x1
               @x2
               @x3
               (Pulse.C.Types.Base.uninitialized
                (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3))
               @x4)
              @x7))
            ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(128,89-128,99)
            (or
             label_1
             ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(128,89-128,99)
             (BoxBool_proj_0
              (ApplyTT
               (ApplyTT
                (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
                @x3)
               @x4))))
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

; QUERY ID: (Pulse.C.Types.Struct.struct_get_field_uninitialized, 1)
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
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (r': Pulse.C.Types.Base.ref td') (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   t' == fields.fd_type field ==>
;   fields.fd_def field /\
;   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;       fields.fd_typedef field == pure_result ==> fields.fd_type field == t')
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Struct.has_struct_field_prop’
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
   ;; def=Pulse.C.Types.Struct.fsti(143,0-158,6); use=Pulse.C.Types.Struct.fsti(143,0-158,6)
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
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType
        @x4
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)))
       (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x6 (Tm_type U_zero))
       (HasType @x7 (Pulse.C.Types.Base.typedef @x6))
       (HasType @x8 (Pulse.C.Types.Base.ref @x6 @x7))
       (HasType @x9 Prims.unit)
       ;; def=Pulse.C.Types.Struct.fsti(156,6-156,32); use=Pulse.C.Types.Struct.fsti(156,6-156,32)
       (=
        @x6
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
          @x3)
         @x5)))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(157,20-157,30)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(157,20-157,30)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(157,20-157,30)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
           @x3)
          @x5)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(157,20-157,30)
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
           ;; def=Pulse.C.Types.Struct.fsti(151,9-157,36); use=Pulse.C.Types.Struct.fsti(157,6-157,36)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
              @x3)
             @x5)
            @x10))
          ;; def=Pulse.C.Types.Struct.fsti(150,4-150,6); use=Pulse.C.Types.Struct.fsti(157,13-157,36)
          (or
           label_2
           ;; def=Pulse.C.Types.Struct.fsti(150,4-150,6); use=Pulse.C.Types.Struct.fsti(157,13-157,36)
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

; QUERY ID: (Pulse.C.Types.Struct.has_struct_field_prop, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_e558333ac4ede30df92b871b032f02dd (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(187,20-187,44); use=Pulse.C.Types.Struct.fsti(187,2-187,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e558333ac4ede30df92b871b032f02dd @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e558333ac4ede30df92b871b032f02dd @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e558333ac4ede30df92b871b032f02dd))
  :named refinement_kinding_Tm_refine_e558333ac4ede30df92b871b032f02dd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(187,20-187,44); use=Pulse.C.Types.Struct.fsti(187,2-187,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e558333ac4ede30df92b871b032f02dd @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(187,21-187,29); use=Pulse.C.Types.Struct.fsti(187,2-187,11)
      (= @x2 @x3)
      ;; def=Pulse.C.Types.Struct.fsti(187,33-187,43); use=Pulse.C.Types.Struct.fsti(187,2-187,11)
      (= @x4 @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e558333ac4ede30df92b871b032f02dd @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e558333ac4ede30df92b871b032f02dd))
  :named refinement_interpretation_Tm_refine_e558333ac4ede30df92b871b032f02dd))
; haseq for Tm_refine_e558333ac4ede30df92b871b032f02dd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(187,20-187,44); use=Pulse.C.Types.Struct.fsti(187,2-187,11)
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
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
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
; While typechecking the top-level declaration ‘val Pulse.C.Types.Struct.has_struct_field_inj’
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
   ;; def=Pulse.C.Types.Struct.fsti(174,0-190,107); use=Pulse.C.Types.Struct.fsti(174,0-190,107)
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
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)))
       (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x6 (Tm_type U_zero))
       (HasType @x7 (Pulse.C.Types.Base.typedef @x6))
       (HasType @x8 (Pulse.C.Types.Base.ref @x6 @x7))
       (HasType @x9 (Tm_type U_zero))
       (HasType @x10 (Pulse.C.Types.Base.typedef @x9))
       (HasType @x11 (Pulse.C.Types.Base.ref @x9 @x10)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Struct.fsti(175,8-190,107)
      (and
       (implies
        ;; def=Pulse.C.Types.Struct.fsti(187,21-187,29); use=Pulse.C.Types.Struct.fsti(187,21-187,29)
        (= @x6 @x9)
        ;; def=Pulse.C.Types.Struct.fsti(181,4-184,6); use=Pulse.C.Types.Struct.fsti(187,40-187,43)
        (or
         label_1
         ;; def=Pulse.C.Types.Struct.fsti(181,4-184,6); use=Pulse.C.Types.Struct.fsti(187,40-187,43)
         (= @x9 @x6)))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(175,8-190,107)
       (forall ((@x12 Term))
        (! (implies
          (and
           (HasType @x12 Prims.prop)
           ;; def=Prims.fst(134,13-134,14); use=Pulse.C.Types.Struct.fsti(175,8-190,107)
           (=
            (Prims.l_and
             (Prims.eq2 (U_succ U_zero) (Tm_type U_zero) @x6 @x9)
             (Prims.eq2 U_zero (Pulse.C.Types.Base.typedef @x6) @x7 @x10))
            @x12))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(175,8-190,107)
          (forall ((@x13 Term))
           (! (implies
             (and
              (HasType @x13 (Tm_type U_zero))
              ;; def=Pulse.Lib.Core.fsti(457,5-457,6); use=Pulse.C.Types.Struct.fsti(175,8-190,107)
              (= (Tm_refine_e558333ac4ede30df92b871b032f02dd @x6 @x9 @x7 @x10) @x13))
             ;; def=Pulse.C.Types.Struct.fsti(175,8-190,107); use=Pulse.C.Types.Struct.fsti(175,8-190,107)
             (and
              (implies
               ;; def=Pulse.C.Types.Struct.fsti(187,21-187,29); use=Pulse.C.Types.Struct.fsti(190,14-190,106)
               (= @x6 @x9)
               ;; def=Pulse.C.Types.Struct.fsti(181,4-184,6); use=Pulse.C.Types.Struct.fsti(187,40-187,43)
               (or
                label_2
                ;; def=Pulse.C.Types.Struct.fsti(181,4-184,6); use=Pulse.C.Types.Struct.fsti(190,14-190,106)
                (= @x9 @x6)))
              ;; def=Pulse.C.Types.Struct.fsti(175,8-190,107); use=Pulse.C.Types.Struct.fsti(175,8-190,107)
              (forall ((@x14 Term))
               (! (implies
                 (HasType @x14 (Tm_refine_e558333ac4ede30df92b871b032f02dd @x6 @x9 @x7 @x10))
                 ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(190,100-190,102)
                 (or
                  label_3
                  ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(190,100-190,102)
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

; QUERY ID: (Pulse.C.Types.Struct.has_struct_field_inj, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun Pulse.C.Types.Base.pts_to (Term Term Term Term) Term)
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
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.pts_to; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(118,4-118,10); use=Pulse.C.Types.Base.fsti(118,4-118,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
      (HasType @x2 (Pulse.C.Types.Base.ref @x0 @x1))
      (HasType @x3 (FStar.Ghost.erased U_zero @x0)))
     (HasType (Pulse.C.Types.Base.pts_to @x0 @x1 @x2 @x3) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.C.Types.Base.pts_to @x0 @x1 @x2 @x3))
    :qid typing_Pulse.C.Types.Base.pts_to))
  :named typing_Pulse.C.Types.Base.pts_to))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)












(declare-fun Tm_refine_f4f648aab129e55df8b2d3f907c92428 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(234,20-237,3); use=Pulse.C.Types.Struct.fsti(234,2-234,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_f4f648aab129e55df8b2d3f907c92428 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f4f648aab129e55df8b2d3f907c92428 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f4f648aab129e55df8b2d3f907c92428))
  :named refinement_kinding_Tm_refine_f4f648aab129e55df8b2d3f907c92428))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(234,20-237,3); use=Pulse.C.Types.Struct.fsti(234,2-234,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f4f648aab129e55df8b2d3f907c92428 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(235,6-235,32); use=Pulse.C.Types.Struct.fsti(234,2-234,11)
      (=
       @x2
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
         @x4)
        @x5))
      ;; def=Pulse.C.Types.Struct.fsti(236,6-236,36); use=Pulse.C.Types.Struct.fsti(234,2-234,11)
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
 (! ;; def=Pulse.C.Types.Struct.fsti(234,20-237,3); use=Pulse.C.Types.Struct.fsti(234,2-234,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f4f648aab129e55df8b2d3f907c92428 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_f4f648aab129e55df8b2d3f907c92428 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_f4f648aab129e55df8b2d3f907c92428))
  :named haseqTm_refine_f4f648aab129e55df8b2d3f907c92428))




















; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (r': Pulse.C.Types.Base.ref td').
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
;               fields.fd_def field /\
;               (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;                   fields.fd_typedef field == pure_result ==>
;                   (forall (ghost_result: fields.fd_type field).
;                       Pulse.C.Types.Base.fractionable (fields.fd_typedef field) ghost_result ==>
;                       Pulse.C.Types.Base.unknown (fields.fd_typedef field) == ghost_result ==>
;                       (forall (any_result: Pulse.C.Types.Struct.struct_t0 tn n fields).
;                           Pulse.C.Types.Struct.struct_set_field field
;                             (Pulse.C.Types.Base.unknown (fields.fd_typedef field))
;                             v ==
;                           any_result ==>
;                           (forall (any_result:
;                               FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields)).
;                               Pulse.C.Types.Struct.struct_set_field field
;                                 (Pulse.C.Types.Base.unknown (fields.fd_typedef field))
;                                 v ==
;                               any_result ==>
;                               (forall (any_result: Pulse.Lib.Core.slprop).
;                                   Pulse.C.Types.Base.pts_to r
;                                     (Pulse.C.Types.Struct.struct_set_field field
;                                         (Pulse.C.Types.Base.unknown (fields.fd_typedef field))
;                                         v) ==
;                                   any_result ==>
;                                   fields.fd_type field == t'))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Struct.ghost_struct_field_focus’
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
   ;; def=Pulse.C.Types.Struct.fsti(223,0-240,185); use=Pulse.C.Types.Struct.fsti(223,0-240,185)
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
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x7 (Tm_type U_zero))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x7))
       (HasType @x9 (Pulse.C.Types.Base.ref @x7 @x8)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Struct.fsti(224,8-240,185)
      (and
       (implies
        ;; def=Pulse.C.Types.Struct.fsti(235,6-235,32); use=Pulse.C.Types.Struct.fsti(235,6-235,32)
        (=
         @x7
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x6))
        ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(236,20-236,30)
        (and
         ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(236,20-236,30)
         (or
          label_1
          ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(236,20-236,30)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
             @x3)
            @x6)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(236,20-236,30)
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
             ;; def=Pulse.C.Types.Struct.fsti(232,9-236,36); use=Pulse.C.Types.Struct.fsti(236,6-236,36)
             (=
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                 @x1)
                @x3)
               @x6)
              @x10))
            ;; def=Pulse.C.Types.Struct.fsti(231,4-231,6); use=Pulse.C.Types.Struct.fsti(236,13-236,36)
            (or
             label_2
             ;; def=Pulse.C.Types.Struct.fsti(231,4-231,6); use=Pulse.C.Types.Struct.fsti(236,13-236,36)
             (=
              (ApplyTT
               (ApplyTT
                (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                @x3)
               @x6)
              @x7)))
           :qid @query.1))))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(224,8-240,185)
       (forall ((@x10 Term))
        (! (implies
          (and
           (HasType @x10 Prims.prop)
           ;; def=Prims.fst(134,13-134,14); use=Pulse.C.Types.Struct.fsti(224,8-240,185)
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
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(224,8-240,185)
          (forall ((@x11 Term))
           (! (implies
             (and
              (HasType @x11 (Tm_type U_zero))
              ;; def=Pulse.Lib.Core.fsti(457,5-457,6); use=Pulse.C.Types.Struct.fsti(224,8-240,185)
              (= (Tm_refine_f4f648aab129e55df8b2d3f907c92428 @x7 @x1 @x3 @x6 @x8) @x11))
             ;; def=Pulse.C.Types.Struct.fsti(224,8-240,185); use=Pulse.C.Types.Struct.fsti(224,8-240,185)
             (and
              (implies
               ;; def=Pulse.C.Types.Struct.fsti(235,6-235,32); use=Pulse.C.Types.Struct.fsti(240,14-240,184)
               (=
                @x7
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                  @x3)
                 @x6))
               ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(240,14-240,184)
               (and
                ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(240,14-240,184)
                (or
                 label_3
                 ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(240,14-240,184)
                 (BoxBool_proj_0
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                     @x1)
                    @x3)
                   @x6)))
                ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(240,14-240,184)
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
                    ;; def=Pulse.C.Types.Struct.fsti(232,9-236,36); use=Pulse.C.Types.Struct.fsti(240,14-240,184)
                    (=
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                        @x1)
                       @x3)
                      @x6)
                     @x12))
                   ;; def=Pulse.C.Types.Struct.fsti(231,4-231,6); use=Pulse.C.Types.Struct.fsti(234,2-234,11)
                   (or
                    label_4
                    ;; def=Pulse.C.Types.Struct.fsti(231,4-231,6); use=Pulse.C.Types.Struct.fsti(240,14-240,184)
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
              ;; def=Pulse.C.Types.Struct.fsti(224,8-240,185); use=Pulse.C.Types.Struct.fsti(224,8-240,185)
              (forall ((@x12 Term))
               (! (implies
                 (HasType @x12 (Tm_refine_f4f648aab129e55df8b2d3f907c92428 @x7 @x1 @x3 @x6 @x8))
                 ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(240,95-240,105)
                 (and
                  ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(240,95-240,105)
                  (or
                   label_5
                   ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(240,95-240,105)
                   (BoxBool_proj_0
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                       @x1)
                      @x3)
                     @x6)))
                  ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(240,95-240,105)
                  (forall ((@x13 Term))
                   (! (implies
                     (and
                      (HasType
                       @x13
                       (Pulse.C.Types.Base.typedef
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                           @x1)
                          @x3)
                         @x6)))
                      ;; def=Pulse.C.Types.Base.fsti(57,25-57,27); use=Pulse.C.Types.Struct.fsti(240,14-240,184)
                      (=
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                          @x1)
                         @x3)
                        @x6)
                       @x13))
                     ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Struct.fsti(240,79-240,86)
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
                         ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Struct.fsti(240,79-240,86)
                         (Valid
                          ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Struct.fsti(240,79-240,86)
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
                           @x14))
                         ;; def=Pulse.C.Types.Struct.fsti(38,124-240,113); use=Pulse.C.Types.Struct.fsti(240,14-240,184)
                         (=
                          (Pulse.C.Types.Base.unknown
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
                          @x14))
                        ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(240,14-240,184)
                        (forall ((@x15 Term))
                         (! (implies
                           (and
                            (HasType @x15 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))
                            ;; def=Pulse.C.Types.Struct.fsti(240,14-240,184); use=Pulse.C.Types.Struct.fsti(240,14-240,184)
                            (=
                             (Pulse.C.Types.Struct.struct_set_field
                              @x0
                              @x1
                              @x2
                              @x3
                              @x6
                              (Pulse.C.Types.Base.unknown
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
                              (FStar.Ghost.reveal
                               U_zero
                               (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                               @x4))
                             @x15))
                           ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(240,14-240,184)
                           (forall ((@x16 Term))
                            (! (implies
                              (and
                               (HasType
                                @x16
                                (FStar.Ghost.erased
                                 U_zero
                                 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
                               ;; def=Pulse.C.Types.Base.fsti(118,61-118,62); use=Pulse.C.Types.Struct.fsti(240,14-240,184)
                               (=
                                (FStar.Ghost.hide
                                 U_zero
                                 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                 (Pulse.C.Types.Struct.struct_set_field
                                  @x0
                                  @x1
                                  @x2
                                  @x3
                                  @x6
                                  (Pulse.C.Types.Base.unknown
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
                                  (FStar.Ghost.reveal
                                   U_zero
                                   (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                   @x4)))
                                @x16))
                              ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(240,14-240,184)
                              (forall ((@x17 Term))
                               (! (implies
                                 (and
                                  (HasType @x17 Pulse.Lib.Core.slprop)
                                  ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.Struct.fsti(240,14-240,184)
                                  (=
                                   (Pulse.C.Types.Base.pts_to
                                    (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                    (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)
                                    @x5
                                    (FStar.Ghost.hide
                                     U_zero
                                     (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                     (Pulse.C.Types.Struct.struct_set_field
                                      @x0
                                      @x1
                                      @x2
                                      @x3
                                      @x6
                                      (Pulse.C.Types.Base.unknown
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
                                      (FStar.Ghost.reveal
                                       U_zero
                                       (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                       @x4))))
                                   @x17))
                                 ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(240,153-240,155)
                                 (or
                                  label_6
                                  ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(240,153-240,155)
                                  (=
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                      @x1)
                                     @x3)
                                    @x6)
                                   @x7)))
                                :qid @query.10)))
                             :qid @query.9)))
                          :qid @query.8)))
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

; QUERY ID: (Pulse.C.Types.Struct.ghost_struct_field_focus, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: Pulse.C.Types.Struct.struct_get_field_pat
;;; Fact-ids: Name Pulse.C.Types.Struct.struct_get_field_pat; Namespace Pulse.C.Types.Struct
(assert
 (! (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
      (HasType @x4 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))
      (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
      (HasType
       @x6
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
         @x3)
        @x5))
      (HasType @x7 (Pulse.C.Types.Fields.field_t @x1 @x3)))
     ;; def=Pulse.C.Types.Struct.fsti(97,2-97,117); use=Pulse.C.Types.Struct.fsti(97,2-97,117)
     (=
      (Pulse.C.Types.Struct.struct_get_field
       @x0
       @x1
       @x2
       @x3
       (Pulse.C.Types.Struct.struct_set_field @x0 @x1 @x2 @x3 @x5 @x6 @x4)
       @x7)
      (let ((@lb8 (Prims.op_Equality (Pulse.C.Types.Fields.field_t @x1 @x3) @x7 @x5)))
       (ite
        (= @lb8 (BoxBool true))
        @x6
        (Pulse.C.Types.Struct.struct_get_field @x0 @x1 @x2 @x3 @x4 @x7)))))
    :pattern
     ((Pulse.C.Types.Struct.struct_get_field
       @x0
       @x1
       @x2
       @x3
       (Pulse.C.Types.Struct.struct_set_field @x0 @x1 @x2 @x3 @x5 @x6 @x4)
       @x7))
    :qid lemma_Pulse.C.Types.Struct.struct_get_field_pat))
  :named lemma_Pulse.C.Types.Struct.struct_get_field_pat))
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
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields).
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
;                       (forall (ghost_result: fields.fd_type field).
;                           Pulse.C.Types.Base.fractionable (fields.fd_typedef field) ghost_result ==>
;                           Pulse.C.Types.Base.unknown (fields.fd_typedef field) == ghost_result ==>
;                           (forall (any_result: Pulse.C.Types.Struct.struct_t0 tn n fields).
;                               Pulse.C.Types.Struct.struct_set_field field
;                                 (Pulse.C.Types.Base.unknown (fields.fd_typedef field))
;                                 v ==
;                               any_result ==>
;                               (forall (any_result:
;                                   FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields)).
;                                   Pulse.C.Types.Struct.struct_set_field field
;                                     (Pulse.C.Types.Base.unknown (fields.fd_typedef field))
;                                     v ==
;                                   any_result ==>
;                                   (forall (any_result: Pulse.Lib.Core.slprop).
;                                       Pulse.C.Types.Base.pts_to r
;                                         (Pulse.C.Types.Struct.struct_set_field field
;                                             (Pulse.C.Types.Base.unknown (fields.fd_typedef field))
;                                             v) ==
;                                       any_result ==>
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
;                                                       (forall (any_result: Pulse.Lib.Core.slprop).
;                                                           Pulse.C.Types.Base.pts_to r'
;                                                             (Pulse.C.Types.Struct.struct_get_field v
;                                                                 field) ==
;                                                           any_result ==>
;                                                           fields.fd_def field /\
;                                                           (forall (pure_result:
;                                                               Pulse.C.Types.Base.typedef (fields
;                                                                     .fd_type field)).
;                                                               fields.fd_typedef field == pure_result ==>
;                                                               fields.fd_def field)))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Struct.ghost_struct_field’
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
   ;; def=Pulse.C.Types.Struct.fsti(242,0-253,158); use=Pulse.C.Types.Struct.fsti(242,0-253,158)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3)))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(250,39-250,49)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(250,39-250,49)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(250,39-250,49)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
           @x3)
          @x6)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(250,39-250,49)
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
           ;; def=Pulse.C.Types.Base.fsti(116,20-116,22); use=Pulse.C.Types.Struct.fsti(243,8-253,158)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
              @x3)
             @x6)
            @x7))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(243,8-253,158)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 (Tm_type U_zero))
              ;; def=FStar.Ghost.fsti(49,35-49,36); use=Pulse.C.Types.Struct.fsti(243,8-253,158)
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
             ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(243,8-253,158)
             (forall ((@x9 Term))
              (! (implies
                (and
                 (HasType @x9 (Tm_type U_zero))
                 ;; def=Pulse.Lib.Core.fsti(457,5-457,6); use=Pulse.C.Types.Struct.fsti(243,8-253,158)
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
                ;; def=Pulse.C.Types.Struct.fsti(243,8-253,158); use=Pulse.C.Types.Struct.fsti(243,8-253,158)
                (and
                 ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
                 (or
                  label_2
                  ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
                  (BoxBool_proj_0
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                      @x1)
                     @x3)
                    @x6)))
                 ;; def=Pulse.C.Types.Struct.fsti(243,8-253,158); use=Pulse.C.Types.Struct.fsti(243,8-253,158)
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
                    ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(253,65-253,75)
                    (and
                     ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(253,65-253,75)
                     (or
                      label_3
                      ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(253,65-253,75)
                      (BoxBool_proj_0
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                          @x1)
                         @x3)
                        @x6)))
                     ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(253,65-253,75)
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
                         ;; def=Pulse.C.Types.Base.fsti(57,25-57,27); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
                         (=
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                             @x1)
                            @x3)
                           @x6)
                          @x11))
                        ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Struct.fsti(253,49-253,56)
                        (forall ((@x12 Term))
                         (! (implies
                           (and
                            (HasType
                             @x12
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                @x1)
                               @x3)
                              @x6))
                            ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Struct.fsti(253,49-253,56)
                            (Valid
                             ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Struct.fsti(253,49-253,56)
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
                              @x12))
                            ;; def=Pulse.C.Types.Struct.fsti(38,124-253,83); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
                            (=
                             (Pulse.C.Types.Base.unknown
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
                             @x12))
                           ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
                           (forall ((@x13 Term))
                            (! (implies
                              (and
                               (HasType @x13 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))
                               ;; def=Pulse.C.Types.Struct.fsti(253,15-253,157); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
                               (=
                                (Pulse.C.Types.Struct.struct_set_field
                                 @x0
                                 @x1
                                 @x2
                                 @x3
                                 @x6
                                 (Pulse.C.Types.Base.unknown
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
                                 (FStar.Ghost.reveal
                                  U_zero
                                  (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                  @x4))
                                @x13))
                              ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
                              (forall ((@x14 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x14
                                   (FStar.Ghost.erased
                                    U_zero
                                    (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
                                  ;; def=Pulse.C.Types.Base.fsti(118,61-118,62); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
                                  (=
                                   (FStar.Ghost.hide
                                    U_zero
                                    (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                    (Pulse.C.Types.Struct.struct_set_field
                                     @x0
                                     @x1
                                     @x2
                                     @x3
                                     @x6
                                     (Pulse.C.Types.Base.unknown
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
                                     (FStar.Ghost.reveal
                                      U_zero
                                      (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                      @x4)))
                                   @x14))
                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
                                 (forall ((@x15 Term))
                                  (! (implies
                                    (and
                                     (HasType @x15 Pulse.Lib.Core.slprop)
                                     ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
                                     (=
                                      (Pulse.C.Types.Base.pts_to
                                       (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                       (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)
                                       @x5
                                       (FStar.Ghost.hide
                                        U_zero
                                        (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                        (Pulse.C.Types.Struct.struct_set_field
                                         @x0
                                         @x1
                                         @x2
                                         @x3
                                         @x6
                                         (Pulse.C.Types.Base.unknown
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
                                         (FStar.Ghost.reveal
                                          U_zero
                                          (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                          @x4))))
                                      @x15))
                                    ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(253,97-253,99)
                                    (and
                                     ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(253,97-253,99)
                                     (or
                                      label_4
                                      ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(253,97-253,99)
                                      (BoxBool_proj_0
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                                          @x1)
                                         @x3)
                                        @x6)))
                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(253,97-253,99)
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
                                         ;; def=Pulse.C.Types.Base.fsti(118,24-118,26); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
                                         (=
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                             @x1)
                                            @x3)
                                           @x6)
                                          @x16))
                                        ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(253,97-253,99)
                                        (and
                                         ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(253,97-253,99)
                                         (or
                                          label_5
                                          ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(253,97-253,99)
                                          (BoxBool_proj_0
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                                              @x1)
                                             @x3)
                                            @x6)))
                                         ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(253,97-253,99)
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
                                             ;; def=Pulse.C.Types.Base.fsti(116,20-116,22); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
                                             (=
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                                 @x1)
                                                @x3)
                                               @x6)
                                              @x17))
                                            ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
                                            (forall ((@x18 Term))
                                             (! (implies
                                               (and
                                                (HasType @x18 (Tm_type U_zero))
                                                ;; def=FStar.Ghost.fsti(53,13-53,14); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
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
                                               ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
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
                                                   ;; def=Pulse.C.Types.Base.fsti(118,49-118,50); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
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
                                                  ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
                                                  (forall ((@x20 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x20 Pulse.Lib.Core.slprop)
                                                      ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
                                                      (=
                                                       (Pulse.C.Types.Base.pts_to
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
                                                         @x10)
                                                        (FStar.Ghost.hide
                                                         U_zero
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                                            @x1)
                                                           @x3)
                                                          @x6)
                                                         (Pulse.C.Types.Struct.struct_get_field
                                                          @x0
                                                          @x1
                                                          @x2
                                                          @x3
                                                          (FStar.Ghost.reveal
                                                           U_zero
                                                           (Pulse.C.Types.Struct.struct_t0
                                                            @x0
                                                            @x1
                                                            @x2
                                                            @x3)
                                                           @x4)
                                                          @x6)))
                                                       @x20))
                                                     ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(253,155-253,157)
                                                     (and
                                                      ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(253,155-253,157)
                                                      (or
                                                       label_6
                                                       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(253,155-253,157)
                                                       (BoxBool_proj_0
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (ApplyTT
                                                           Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                                                           @x1)
                                                          @x3)
                                                         @x6)))
                                                      ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(253,155-253,157)
                                                      (forall ((@x21 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType
                                                           @x21
                                                           (Pulse.C.Types.Base.typedef
                                                            (ApplyTT
                                                             (ApplyTT
                                                              (ApplyTT
                                                               Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                                               @x1)
                                                              @x3)
                                                             @x6)))
                                                          ;; def=Pulse.C.Types.Struct.fsti(139,4-250,56); use=Pulse.C.Types.Struct.fsti(253,15-253,157)
                                                          (=
                                                           (ApplyTT
                                                            (ApplyTT
                                                             (ApplyTT
                                                              Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                                              @x1)
                                                             @x3)
                                                            @x6)
                                                           @x21))
                                                         ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(253,155-253,157)
                                                         (or
                                                          label_7
                                                          ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(253,155-253,157)
                                                          (BoxBool_proj_0
                                                           (ApplyTT
                                                            (ApplyTT
                                                             (ApplyTT
                                                              Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                                                              @x1)
                                                             @x3)
                                                            @x6))))
                                                        :qid @query.15))))
                                                    :qid @query.14)))
                                                 :qid @query.13)))
                                              :qid @query.12)))
                                           :qid @query.11))))
                                       :qid @query.10))))
                                   :qid @query.9)))
                                :qid @query.8)))
                             :qid @query.7)))
                          :qid @query.6)))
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

; QUERY ID: (Pulse.C.Types.Struct.ghost_struct_field, 1)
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
 (! ;; def=Pulse.C.Types.Struct.fsti(265,2-268,4); use=Pulse.C.Types.Struct.fsti(265,2-268,4)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_63ec35b948c1ee0e33db3fce70b04213 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_63ec35b948c1ee0e33db3fce70b04213 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_63ec35b948c1ee0e33db3fce70b04213))
  :named refinement_kinding_Tm_refine_63ec35b948c1ee0e33db3fce70b04213))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(265,2-268,4); use=Pulse.C.Types.Struct.fsti(265,2-268,4)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_63ec35b948c1ee0e33db3fce70b04213 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.C.Types.Base.typedef @x2))
      ;; def=Pulse.C.Types.Struct.fsti(266,4-266,31); use=Pulse.C.Types.Struct.fsti(266,4-266,31)
      (=
       @x2
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
         @x4)
        @x5))
      ;; def=Pulse.C.Types.Struct.fsti(267,4-267,34); use=Pulse.C.Types.Struct.fsti(267,4-267,34)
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
 (! ;; def=Pulse.C.Types.Struct.fsti(265,2-268,4); use=Pulse.C.Types.Struct.fsti(265,2-268,4)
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
;     (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;     (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;     (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;     (field: Pulse.C.Types.Fields.field_t fields).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (td': Pulse.C.Types.Base.typedef t').
;       t' == fields.fd_type field ==>
;       fields.fd_def field /\
;       (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;           fields.fd_typedef field == pure_result ==> fields.fd_type field == t')) /\
; (forall (tn: Type0) (tf: Type0) (t': Type0) (n: Prims.string)
;     (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;     (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;     (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;     (field: Pulse.C.Types.Fields.field_t fields)
;     (td':
;     Pulse.C.Types.Base.typedef t' {t' == fields.fd_type field /\ td' == fields.fd_typedef field})
;     (r': Pulse.C.Types.Base.ref td').
;     (* - Could not prove post-condition *)
;     fields.fd_def field /\
;     (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;         fields.fd_typedef field == pure_result ==>
;         (forall (ghost_result: fields.fd_type field).
;             Pulse.C.Types.Base.fractionable (fields.fd_typedef field) ghost_result ==>
;             Pulse.C.Types.Base.unknown (fields.fd_typedef field) == ghost_result ==>
;             (forall (any_result: Pulse.C.Types.Struct.struct_t0 tn n fields).
;                 Pulse.C.Types.Struct.struct_set_field field
;                   (Pulse.C.Types.Base.unknown (fields.fd_typedef field))
;                   v ==
;                 any_result ==>
;                 (forall (any_result:
;                     FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields)).
;                     Pulse.C.Types.Struct.struct_set_field field
;                       (Pulse.C.Types.Base.unknown (fields.fd_typedef field))
;                       v ==
;                     any_result ==>
;                     (forall (any_result: Pulse.Lib.Core.slprop).
;                         Pulse.C.Types.Base.pts_to r
;                           (Pulse.C.Types.Struct.struct_set_field field
;                               (Pulse.C.Types.Base.unknown (fields.fd_typedef field))
;                               v) ==
;                         any_result ==>
;                         fields.fd_type field == t'))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Struct.struct_field0’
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
   ;; def=Pulse.C.Types.Struct.fsti(256,0-271,186); use=Pulse.C.Types.Struct.fsti(256,0-271,186)
   (and
    ;; def=Pulse.C.Types.Struct.fsti(256,0-271,186); use=Pulse.C.Types.Struct.fsti(256,0-271,186)
    (forall
      ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type U_zero))
        (HasType @x1 (Tm_type U_zero))
        (HasType @x2 (Tm_type U_zero))
        (HasType @x3 Prims.string)
        (HasType @x4 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
        (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)))
        (HasType
         @x6
         (Pulse.C.Types.Base.ref
          (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
          (Pulse.C.Types.Struct.struct0 @x0 @x1 @x3 @x4)))
        (HasType @x7 (Pulse.C.Types.Fields.field_t @x1 @x4)))
       ;; def=Pulse.C.Types.Struct.fsti(257,8-271,186); use=Pulse.C.Types.Struct.fsti(257,8-271,186)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 (Pulse.C.Types.Base.typedef @x2))
           ;; def=Pulse.C.Types.Struct.fsti(266,4-266,31); use=Pulse.C.Types.Struct.fsti(266,4-266,31)
           (=
            @x2
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
              @x4)
             @x7)))
          ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(267,18-267,28)
          (and
           ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(267,18-267,28)
           (or
            label_1
            ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(267,18-267,28)
            (BoxBool_proj_0
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
               @x4)
              @x7)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(267,18-267,28)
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
               ;; def=Pulse.C.Types.Struct.fsti(265,8-267,34); use=Pulse.C.Types.Struct.fsti(267,4-267,34)
               (=
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                   @x1)
                  @x4)
                 @x7)
                @x9))
              ;; def=Pulse.C.Types.Struct.fsti(259,3-259,5); use=Pulse.C.Types.Struct.fsti(267,11-267,34)
              (or
               label_2
               ;; def=Pulse.C.Types.Struct.fsti(259,3-259,5); use=Pulse.C.Types.Struct.fsti(267,11-267,34)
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
    ;; def=Pulse.C.Types.Struct.fsti(256,0-271,186); use=Pulse.C.Types.Struct.fsti(256,0-271,186)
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
        (HasType @x4 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
        (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)))
        (HasType
         @x6
         (Pulse.C.Types.Base.ref
          (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
          (Pulse.C.Types.Struct.struct0 @x0 @x1 @x3 @x4)))
        (HasType @x7 (Pulse.C.Types.Fields.field_t @x1 @x4))
        (HasType @x8 (Tm_refine_63ec35b948c1ee0e33db3fce70b04213 @x2 @x1 @x4 @x7))
        (HasType @x9 (Pulse.C.Types.Base.ref @x2 @x8)))
       ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(271,65-271,75)
       (and
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(271,65-271,75)
        (or
         label_3
         ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(271,65-271,75)
         (BoxBool_proj_0
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
            @x4)
           @x7)))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(271,65-271,75)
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
            ;; def=Pulse.C.Types.Base.fsti(57,25-57,27); use=Pulse.C.Types.Struct.fsti(271,15-271,185)
            (=
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
               @x4)
              @x7)
             @x10))
           ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Struct.fsti(271,49-271,56)
           (forall ((@x11 Term))
            (! (implies
              (and
               (HasType
                @x11
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                  @x4)
                 @x7))
               ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Struct.fsti(271,49-271,56)
               (Valid
                ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Struct.fsti(271,49-271,56)
                (Pulse.C.Types.Base.fractionable
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                    @x1)
                   @x4)
                  @x7)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                    @x1)
                   @x4)
                  @x7)
                 @x11))
               ;; def=Pulse.C.Types.Struct.fsti(38,124-271,83); use=Pulse.C.Types.Struct.fsti(271,15-271,185)
               (=
                (Pulse.C.Types.Base.unknown
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                    @x1)
                   @x4)
                  @x7)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                    @x1)
                   @x4)
                  @x7))
                @x11))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(271,15-271,185)
              (forall ((@x12 Term))
               (! (implies
                 (and
                  (HasType @x12 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4))
                  ;; def=Pulse.C.Types.Struct.fsti(271,15-271,185); use=Pulse.C.Types.Struct.fsti(271,15-271,185)
                  (=
                   (Pulse.C.Types.Struct.struct_set_field
                    @x0
                    @x1
                    @x3
                    @x4
                    @x7
                    (Pulse.C.Types.Base.unknown
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                        @x1)
                       @x4)
                      @x7)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                        @x1)
                       @x4)
                      @x7))
                    (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4) @x5))
                   @x12))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(271,15-271,185)
                 (forall ((@x13 Term))
                  (! (implies
                    (and
                     (HasType
                      @x13
                      (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)))
                     ;; def=Pulse.C.Types.Base.fsti(118,61-118,62); use=Pulse.C.Types.Struct.fsti(271,15-271,185)
                     (=
                      (FStar.Ghost.hide
                       U_zero
                       (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
                       (Pulse.C.Types.Struct.struct_set_field
                        @x0
                        @x1
                        @x3
                        @x4
                        @x7
                        (Pulse.C.Types.Base.unknown
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                            @x1)
                           @x4)
                          @x7)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                            @x1)
                           @x4)
                          @x7))
                        (FStar.Ghost.reveal
                         U_zero
                         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
                         @x5)))
                      @x13))
                    ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(271,15-271,185)
                    (forall ((@x14 Term))
                     (! (implies
                       (and
                        (HasType @x14 Pulse.Lib.Core.slprop)
                        ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.Struct.fsti(271,15-271,185)
                        (=
                         (Pulse.C.Types.Base.pts_to
                          (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
                          (Pulse.C.Types.Struct.struct0 @x0 @x1 @x3 @x4)
                          @x6
                          (FStar.Ghost.hide
                           U_zero
                           (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
                           (Pulse.C.Types.Struct.struct_set_field
                            @x0
                            @x1
                            @x3
                            @x4
                            @x7
                            (Pulse.C.Types.Base.unknown
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                @x1)
                               @x4)
                              @x7)
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                @x1)
                               @x4)
                              @x7))
                            (FStar.Ghost.reveal
                             U_zero
                             (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
                             @x5))))
                         @x14))
                       ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(271,123-271,125)
                       (or
                        label_4
                        ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(271,123-271,125)
                        (=
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                            @x1)
                           @x4)
                          @x7)
                         @x2)))
                      :qid @query.8)))
                   :qid @query.7)))
                :qid @query.6)))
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

; QUERY ID: (Pulse.C.Types.Struct.struct_field0, 1)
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
 (! ;; def=Pulse.C.Types.Struct.fsti(285,17-285,46); use=Pulse.C.Types.Struct.fsti(285,17-285,46)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d3c249c7ab6c5903135cd5f730399d47))
  :named refinement_kinding_Tm_refine_d3c249c7ab6c5903135cd5f730399d47))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(285,17-285,46); use=Pulse.C.Types.Struct.fsti(285,17-285,46)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(285,17-285,46); use=Pulse.C.Types.Struct.fsti(285,17-285,46)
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
 (! ;; def=Pulse.C.Types.Struct.fsti(285,17-285,46); use=Pulse.C.Types.Struct.fsti(285,17-285,46)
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
 (! ;; def=Pulse.C.Types.Struct.fsti(286,18-286,50); use=Pulse.C.Types.Struct.fsti(286,18-286,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
  :named refinement_kinding_Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(286,18-286,50); use=Pulse.C.Types.Struct.fsti(286,18-286,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(286,18-286,50); use=Pulse.C.Types.Struct.fsti(286,18-286,50)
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
 (! ;; def=Pulse.C.Types.Struct.fsti(286,18-286,50); use=Pulse.C.Types.Struct.fsti(286,18-286,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
  :named haseqTm_refine_a0d76d420b85dd17967a1c3fb37ae02a))

















; Encoding query formula : forall (tn: Type0) (tf: Type0) (t': Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (td': Pulse.C.Types.Base.typedef t')
;   (sq_t': Prims.squash (t' == fields.fd_type field))
;   (sq_td': Prims.squash (td' == fields.fd_typedef field)).
;   (forall (r': Pulse.C.Types.Base.ref td').
;       (* - Could not prove post-condition *)
;       fields.fd_def field /\
;       (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;           fields.fd_typedef field == pure_result ==>
;           (forall (ghost_result: fields.fd_type field).
;               Pulse.C.Types.Base.fractionable (fields.fd_typedef field) ghost_result ==>
;               Pulse.C.Types.Base.unknown (fields.fd_typedef field) == ghost_result ==>
;               (forall (any_result: Pulse.C.Types.Struct.struct_t0 tn n fields).
;                   Pulse.C.Types.Struct.struct_set_field field
;                     (Pulse.C.Types.Base.unknown (fields.fd_typedef field))
;                     v ==
;                   any_result ==>
;                   (forall (any_result:
;                       FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields)).
;                       Pulse.C.Types.Struct.struct_set_field field
;                         (Pulse.C.Types.Base.unknown (fields.fd_typedef field))
;                         v ==
;                       any_result ==>
;                       (forall (any_result: Pulse.Lib.Core.slprop).
;                           Pulse.C.Types.Base.pts_to r
;                             (Pulse.C.Types.Struct.struct_set_field field
;                                 (Pulse.C.Types.Base.unknown (fields.fd_typedef field))
;                                 v) ==
;                           any_result ==>
;                           (forall (any_result: fields.fd_type field).
;                               Pulse.C.Types.Struct.struct_get_field v field == any_result ==>
;                               Prims.has_type (Pulse.C.Types.Struct.struct_get_field v field) t')))))
;       )) /\ (t' == fields.fd_type field) /\ (td' == fields.fd_typedef field)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let struct_field1’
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
       (HasType @x4 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)))
       (HasType
        @x6
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x3 @x4)))
       (HasType @x7 (Pulse.C.Types.Fields.field_t @x1 @x4))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x2))
       (HasType @x9 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x2 @x1 @x4 @x7))
       (HasType @x10 (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x8 @x1 @x4 @x7)))
      ;; def=Pulse.C.Types.Struct.fsti(284,3-290,30); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
      (and
       ;; def=Pulse.C.Types.Struct.fsti(290,2-290,30); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
       (forall ((@x11 Term))
        (! (implies
          (HasType @x11 (Pulse.C.Types.Base.ref @x2 @x8))
          ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
          (and
           ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(289,15-289,157)
           (or
            label_1
            ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
            (BoxBool_proj_0
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
               @x4)
              @x7)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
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
                   @x4)
                  @x7)))
               ;; def=Pulse.C.Types.Base.fsti(57,25-57,27); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
               (=
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                   @x1)
                  @x4)
                 @x7)
                @x12))
              ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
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
                  ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
                  (Valid
                   ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
                   (Pulse.C.Types.Base.fractionable
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                       @x1)
                      @x4)
                     @x7)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                       @x1)
                      @x4)
                     @x7)
                    @x13))
                  ;; def=Pulse.C.Types.Struct.fsti(38,124-289,83); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
                  (=
                   (Pulse.C.Types.Base.unknown
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                       @x1)
                      @x4)
                     @x7)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                       @x1)
                      @x4)
                     @x7))
                   @x13))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
                 (forall ((@x14 Term))
                  (! (implies
                    (and
                     (HasType @x14 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4))
                     ;; def=Pulse.C.Types.Struct.fsti(289,15-289,157); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
                     (=
                      (Pulse.C.Types.Struct.struct_set_field
                       @x0
                       @x1
                       @x3
                       @x4
                       @x7
                       (Pulse.C.Types.Base.unknown
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                           @x1)
                          @x4)
                         @x7)
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                           @x1)
                          @x4)
                         @x7))
                       (FStar.Ghost.reveal
                        U_zero
                        (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
                        @x5))
                      @x14))
                    ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
                    (forall ((@x15 Term))
                     (! (implies
                       (and
                        (HasType
                         @x15
                         (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)))
                        ;; def=Pulse.C.Types.Base.fsti(118,61-118,62); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
                        (=
                         (FStar.Ghost.hide
                          U_zero
                          (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
                          (Pulse.C.Types.Struct.struct_set_field
                           @x0
                           @x1
                           @x3
                           @x4
                           @x7
                           (Pulse.C.Types.Base.unknown
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                               @x1)
                              @x4)
                             @x7)
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                               @x1)
                              @x4)
                             @x7))
                           (FStar.Ghost.reveal
                            U_zero
                            (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
                            @x5)))
                         @x15))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
                       (forall ((@x16 Term))
                        (! (implies
                          (and
                           (HasType @x16 Pulse.Lib.Core.slprop)
                           ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
                           (=
                            (Pulse.C.Types.Base.pts_to
                             (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
                             (Pulse.C.Types.Struct.struct0 @x0 @x1 @x3 @x4)
                             @x6
                             (FStar.Ghost.hide
                              U_zero
                              (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
                              (Pulse.C.Types.Struct.struct_set_field
                               @x0
                               @x1
                               @x3
                               @x4
                               @x7
                               (Pulse.C.Types.Base.unknown
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                   @x1)
                                  @x4)
                                 @x7)
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                   @x1)
                                  @x4)
                                 @x7))
                               (FStar.Ghost.reveal
                                U_zero
                                (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
                                @x5))))
                            @x16))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
                          (forall ((@x17 Term))
                           (! (implies
                             (and
                              (HasType
                               @x17
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                  @x1)
                                 @x4)
                                @x7))
                              ;; def=Pulse.C.Types.Struct.fsti(278,3-289,126); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
                              (=
                               (Pulse.C.Types.Struct.struct_get_field
                                @x0
                                @x1
                                @x3
                                @x4
                                (FStar.Ghost.reveal
                                 U_zero
                                 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
                                 @x5)
                                @x7)
                               @x17))
                             ;; def=Pulse.C.Types.Struct.fsti(289,100-289,126); use=Pulse.C.Types.Struct.fsti(289,100-289,126)
                             (or
                              label_2
                              (HasType
                               (Pulse.C.Types.Struct.struct_get_field
                                @x0
                                @x1
                                @x3
                                @x4
                                (FStar.Ghost.reveal
                                 U_zero
                                 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
                                 @x5)
                                @x7)
                               @x2)))
                            :qid @query.7)))
                         :qid @query.6)))
                      :qid @query.5)))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Pulse.C.Types.Struct.fsti(266,4-266,31); use=Pulse.C.Types.Struct.fsti(290,27-290,30)
       (or
        label_3
        ;; def=Pulse.C.Types.Struct.fsti(266,4-266,31); use=Pulse.C.Types.Struct.fsti(290,27-290,30)
        (=
         @x2
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x4)
          @x7)))
       ;; def=Pulse.C.Types.Struct.fsti(267,4-267,34); use=Pulse.C.Types.Struct.fsti(290,27-290,30)
       (or
        label_4
        ;; def=Pulse.C.Types.Struct.fsti(267,4-267,34); use=Pulse.C.Types.Struct.fsti(290,27-290,30)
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

; QUERY ID: (Pulse.C.Types.Struct.struct_field1, 1)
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
 (! ;; def=Pulse.C.Types.Struct.fsti(285,17-285,46); use=Pulse.C.Types.Struct.fsti(285,17-285,46)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d3c249c7ab6c5903135cd5f730399d47))
  :named refinement_kinding_Tm_refine_d3c249c7ab6c5903135cd5f730399d47))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(285,17-285,46); use=Pulse.C.Types.Struct.fsti(285,17-285,46)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(285,17-285,46); use=Pulse.C.Types.Struct.fsti(285,17-285,46)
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
 (! ;; def=Pulse.C.Types.Struct.fsti(285,17-285,46); use=Pulse.C.Types.Struct.fsti(285,17-285,46)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_d3c249c7ab6c5903135cd5f730399d47))
  :named haseqTm_refine_d3c249c7ab6c5903135cd5f730399d47))




; Encoding query formula : forall (tn: Type0) (tf: Type0) (t': Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (td': Pulse.C.Types.Base.typedef t')
;   (sq_t': Prims.squash (t' == fields.fd_type field)).
;   fields.fd_def field /\
;   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;       fields.fd_typedef field == pure_result ==> fields.fd_type field == t')
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let struct_field1’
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
       (HasType @x4 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)))
       (HasType
        @x6
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x3 @x4)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x3 @x4)))
       (HasType @x7 (Pulse.C.Types.Fields.field_t @x1 @x4))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x2))
       (HasType @x9 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x2 @x1 @x4 @x7)))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
           @x4)
          @x7)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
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
           ;; def=Pulse.C.Types.Struct.fsti(284,8-286,49); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
              @x4)
             @x7)
            @x10))
          ;; def=Pulse.C.Types.Struct.fsti(278,3-278,5); use=Pulse.C.Types.Struct.fsti(286,26-286,49)
          (or
           label_2
           ;; def=Pulse.C.Types.Struct.fsti(278,3-278,5); use=Pulse.C.Types.Struct.fsti(290,2-290,30)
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

; QUERY ID: (Pulse.C.Types.Struct.struct_field1, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a (Term Term Term Term) Term)
(declare-fun Tm_refine_d3c249c7ab6c5903135cd5f730399d47 (Term Term Term Term) Term)
; haseq for Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a
;;; Fact-ids: Name Pulse.C.Types.Struct.struct_field1; Namespace Pulse.C.Types.Struct
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(286,18-286,50); use=Pulse.C.Types.Struct.fsti(286,18-286,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
  :named haseqTm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
; haseq for Tm_refine_d3c249c7ab6c5903135cd5f730399d47
;;; Fact-ids: Name Pulse.C.Types.Struct.struct_field1; Namespace Pulse.C.Types.Struct
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(285,17-285,46); use=Pulse.C.Types.Struct.fsti(285,17-285,46)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_d3c249c7ab6c5903135cd5f730399d47))
  :named haseqTm_refine_d3c249c7ab6c5903135cd5f730399d47))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.Struct.struct_field1; Namespace Pulse.C.Types.Struct
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(286,18-286,50); use=Pulse.C.Types.Struct.fsti(286,18-286,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(286,18-286,50); use=Pulse.C.Types.Struct.fsti(286,18-286,50)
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
;;; Fact-ids: Name Pulse.C.Types.Struct.struct_field1; Namespace Pulse.C.Types.Struct
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(285,17-285,46); use=Pulse.C.Types.Struct.fsti(285,17-285,46)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(285,17-285,46); use=Pulse.C.Types.Struct.fsti(285,17-285,46)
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
;;; Fact-ids: Name Pulse.C.Types.Struct.struct_field1; Namespace Pulse.C.Types.Struct
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(286,18-286,50); use=Pulse.C.Types.Struct.fsti(286,18-286,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
  :named refinement_kinding_Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Struct.struct_field1; Namespace Pulse.C.Types.Struct
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(285,17-285,46); use=Pulse.C.Types.Struct.fsti(285,17-285,46)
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
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (sq_t': Prims.squash (t' == fields.fd_type field))
;   (sq_td': Prims.squash (td' == fields.fd_typedef field)) (_: Prims.unit).
;   (forall (r': Pulse.C.Types.Base.ref td').
;       (* - Could not prove post-condition *)
;       fields.fd_def field /\
;       (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;           fields.fd_typedef field == pure_result ==>
;           (forall (ghost_result: fields.fd_type field).
;               Pulse.C.Types.Base.fractionable (fields.fd_typedef field) ghost_result ==>
;               Pulse.C.Types.Base.unknown (fields.fd_typedef field) == ghost_result ==>
;               (forall (any_result: Pulse.C.Types.Struct.struct_t0 tn n fields).
;                   Pulse.C.Types.Struct.struct_set_field field
;                     (Pulse.C.Types.Base.unknown (fields.fd_typedef field))
;                     v ==
;                   any_result ==>
;                   (forall (any_result:
;                       FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields)).
;                       Pulse.C.Types.Struct.struct_set_field field
;                         (Pulse.C.Types.Base.unknown (fields.fd_typedef field))
;                         v ==
;                       any_result ==>
;                       (forall (any_result: Pulse.Lib.Core.slprop).
;                           Pulse.C.Types.Base.pts_to r
;                             (Pulse.C.Types.Struct.struct_set_field field
;                                 (Pulse.C.Types.Base.unknown (fields.fd_typedef field))
;                                 v) ==
;                           any_result ==>
;                           (forall (any_result: fields.fd_type field).
;                               Pulse.C.Types.Struct.struct_get_field v field == any_result ==>
;                               Prims.has_type (Pulse.C.Types.Struct.struct_get_field v field) t')))))
;       )) /\ (t' == fields.fd_type field) /\ (td' == fields.fd_typedef field)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let struct_field’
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
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x7 (Tm_type U_zero))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x7))
       (HasType @x9 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x7 @x1 @x3 @x6))
       (HasType @x10 (Tm_refine_a0d76d420b85dd17967a1c3fb37ae02a @x8 @x1 @x3 @x6))
       (HasType @x11 Prims.unit))
      ;; def=Pulse.C.Types.Struct.fsti(302,4-313,7); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
      (and
       ;; def=Pulse.C.Types.Struct.fsti(309,2-313,7); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
       (forall ((@x12 Term))
        (! (implies
          (HasType @x12 (Pulse.C.Types.Base.ref @x7 @x8))
          ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
          (and
           ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(308,15-308,157)
           (or
            label_1
            ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
            (BoxBool_proj_0
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
               @x3)
              @x6)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
           (forall ((@x13 Term))
            (! (implies
              (and
               (HasType
                @x13
                (Pulse.C.Types.Base.typedef
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                    @x1)
                   @x3)
                  @x6)))
               ;; def=Pulse.C.Types.Base.fsti(57,25-57,27); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
               (=
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                   @x1)
                  @x3)
                 @x6)
                @x13))
              ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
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
                  ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
                  (Valid
                   ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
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
                    @x14))
                  ;; def=Pulse.C.Types.Struct.fsti(38,124-308,83); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
                  (=
                   (Pulse.C.Types.Base.unknown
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
                   @x14))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
                 (forall ((@x15 Term))
                  (! (implies
                    (and
                     (HasType @x15 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))
                     ;; def=Pulse.C.Types.Struct.fsti(308,15-308,157); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
                     (=
                      (Pulse.C.Types.Struct.struct_set_field
                       @x0
                       @x1
                       @x2
                       @x3
                       @x6
                       (Pulse.C.Types.Base.unknown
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
                       (FStar.Ghost.reveal
                        U_zero
                        (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                        @x4))
                      @x15))
                    ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
                    (forall ((@x16 Term))
                     (! (implies
                       (and
                        (HasType
                         @x16
                         (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
                        ;; def=Pulse.C.Types.Base.fsti(118,61-118,62); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
                        (=
                         (FStar.Ghost.hide
                          U_zero
                          (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                          (Pulse.C.Types.Struct.struct_set_field
                           @x0
                           @x1
                           @x2
                           @x3
                           @x6
                           (Pulse.C.Types.Base.unknown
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
                           (FStar.Ghost.reveal
                            U_zero
                            (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                            @x4)))
                         @x16))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
                       (forall ((@x17 Term))
                        (! (implies
                          (and
                           (HasType @x17 Pulse.Lib.Core.slprop)
                           ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
                           (=
                            (Pulse.C.Types.Base.pts_to
                             (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                             (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)
                             @x5
                             (FStar.Ghost.hide
                              U_zero
                              (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                              (Pulse.C.Types.Struct.struct_set_field
                               @x0
                               @x1
                               @x2
                               @x3
                               @x6
                               (Pulse.C.Types.Base.unknown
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
                               (FStar.Ghost.reveal
                                U_zero
                                (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                @x4))))
                            @x17))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
                          (forall ((@x18 Term))
                           (! (implies
                             (and
                              (HasType
                               @x18
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                  @x1)
                                 @x3)
                                @x6))
                              ;; def=Pulse.C.Types.Struct.fsti(301,4-308,126); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
                              (=
                               (Pulse.C.Types.Struct.struct_get_field
                                @x0
                                @x1
                                @x2
                                @x3
                                (FStar.Ghost.reveal
                                 U_zero
                                 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                 @x4)
                                @x6)
                               @x18))
                             ;; def=Pulse.C.Types.Struct.fsti(308,100-308,126); use=Pulse.C.Types.Struct.fsti(308,100-308,126)
                             (or
                              label_2
                              (HasType
                               (Pulse.C.Types.Struct.struct_get_field
                                @x0
                                @x1
                                @x2
                                @x3
                                (FStar.Ghost.reveal
                                 U_zero
                                 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                 @x4)
                                @x6)
                               @x7)))
                            :qid @query.7)))
                         :qid @query.6)))
                      :qid @query.5)))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Pulse.C.Types.Struct.fsti(266,4-266,31); use=Pulse.C.Types.Struct.fsti(313,4-313,7)
       (or
        label_3
        ;; def=Pulse.C.Types.Struct.fsti(266,4-266,31); use=Pulse.C.Types.Struct.fsti(313,4-313,7)
        (=
         @x7
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x6)))
       ;; def=Pulse.C.Types.Struct.fsti(267,4-267,34); use=Pulse.C.Types.Struct.fsti(313,4-313,7)
       (or
        label_4
        ;; def=Pulse.C.Types.Struct.fsti(267,4-267,34); use=Pulse.C.Types.Struct.fsti(313,4-313,7)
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

; QUERY ID: (Pulse.C.Types.Struct.struct_field, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)






; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (sq_t': Prims.squash (t' == fields.fd_type field)).
;   fields.fd_def field /\
;   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;       fields.fd_typedef field == pure_result ==> fields.fd_type field == t')
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let struct_field’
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
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x7 (Tm_type U_zero))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x7))
       (HasType @x9 (Tm_refine_d3c249c7ab6c5903135cd5f730399d47 @x7 @x1 @x3 @x6)))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
           @x3)
          @x6)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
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
           ;; def=Pulse.C.Types.Struct.fsti(302,9-304,70); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
              @x3)
             @x6)
            @x10))
          ;; def=Pulse.C.Types.Struct.fsti(301,4-301,6); use=Pulse.C.Types.Struct.fsti(304,47-304,70)
          (or
           label_2
           ;; def=Pulse.C.Types.Struct.fsti(301,4-301,6); use=Pulse.C.Types.Struct.fsti(309,2-313,7)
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

; QUERY ID: (Pulse.C.Types.Struct.struct_field, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 Pulse.C.Types.Struct.has_struct_field
 (Term Term Term Term Term Term Term Term Term)
 Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.pure (Term) Term)
; Lemma: Pulse.Lib.Core.timeless_pure
;;; Fact-ids: Name Pulse.Lib.Core.timeless_pure; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.prop)
     ;; def=Pulse.Lib.Core.fsti(84,8-84,27); use=Pulse.Lib.Core.fsti(84,8-84,27)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(84,8-84,27); use=Pulse.Lib.Core.fsti(84,8-84,27)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.pure @x0))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.pure @x0)))
    :qid lemma_Pulse.Lib.Core.timeless_pure))
  :named lemma_Pulse.Lib.Core.timeless_pure))
; Lemma: Pulse.Lib.Core.timeless_star
;;; Fact-ids: Name Pulse.Lib.Core.timeless_star; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.slprop)
      (HasType @x1 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fsti(91,14-91,24)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fsti(91,14-91,24)
       (Pulse.Lib.Core.timeless @x0))
      ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fsti(91,28-91,38)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fsti(91,28-91,38)
       (Pulse.Lib.Core.timeless @x1)))
     ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fsti(92,13-92,30)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fsti(92,13-92,30)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_Star_Star @x0 @x1))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_Star_Star @x0 @x1)))
    :qid lemma_Pulse.Lib.Core.timeless_star))
  :named lemma_Pulse.Lib.Core.timeless_star))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Struct.has_struct_field; Namespace Pulse.C.Types.Struct
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(131,4-131,20); use=Pulse.C.Types.Struct.fsti(131,4-131,20)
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
      (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
      (HasType
       @x4
       (Pulse.C.Types.Base.ref
        (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
        (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)))
      (HasType @x5 (Pulse.C.Types.Fields.field_t @x1 @x3))
      (HasType @x6 (Tm_type U_zero))
      (HasType @x7 (Pulse.C.Types.Base.typedef @x6))
      (HasType @x8 (Pulse.C.Types.Base.ref @x6 @x7)))
     (HasType
      (Pulse.C.Types.Struct.has_struct_field @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      Pulse.Lib.Core.slprop))
    :pattern ((Pulse.C.Types.Struct.has_struct_field @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_Pulse.C.Types.Struct.has_struct_field))
  :named typing_Pulse.C.Types.Struct.has_struct_field))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.op_Star_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(87,6-87,8); use=Pulse.Lib.Core.fsti(87,6-87,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Core.op_Star_Star @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.op_Star_Star @x0 @x1))
    :qid typing_Pulse.Lib.Core.op_Star_Star))
  :named typing_Pulse.Lib.Core.op_Star_Star))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.pure; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(81,4-81,8); use=Pulse.Lib.Core.fsti(81,4-81,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Pulse.Lib.Core.pure @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.pure @x0))
    :qid typing_Pulse.Lib.Core.pure))
  :named typing_Pulse.Lib.Core.pure))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)






























; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (v': FStar.Ghost.erased t') (r': Pulse.C.Types.Base.ref td') (any_result: fields.fd_type field).
;   Pulse.C.Types.Struct.struct_get_field v field == any_result ==>
;   fields.fd_def field /\
;   (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;       fields.fd_typedef field == pure_result ==>
;       (forall (ghost_result: fields.fd_type field).
;           Pulse.C.Types.Base.fractionable (fields.fd_typedef field) ghost_result ==>
;           Pulse.C.Types.Base.unknown (fields.fd_typedef field) == ghost_result ==>
;           (forall (any_result: Prims.prop).
;               Pulse.C.Types.Struct.struct_get_field v field ==
;               Pulse.C.Types.Base.unknown (fields.fd_typedef field) ==
;               any_result ==>
;               (forall (any_result: Pulse.Lib.Core.slprop).
;                   Pulse.Lib.Core.pure (Pulse.C.Types.Struct.struct_get_field v field ==
;                       Pulse.C.Types.Base.unknown (fields.fd_typedef field)) ==
;                   any_result ==>
;                   (forall (any_result: Pulse.Lib.Core.slprop).
;                       Pulse.C.Types.Base.pts_to r' v' **
;                       Pulse.Lib.Core.pure (Pulse.C.Types.Struct.struct_get_field v field ==
;                           Pulse.C.Types.Base.unknown (fields.fd_typedef field)) ==
;                       any_result ==>
;                       (forall (any_result: Pulse.Lib.Core.slprop).
;                           Pulse.C.Types.Base.pts_to r v **
;                           Pulse.C.Types.Base.pts_to r' v' **
;                           Pulse.Lib.Core.pure (Pulse.C.Types.Struct.struct_get_field v field ==
;                               Pulse.C.Types.Base.unknown (fields.fd_typedef field)) ==
;                           any_result ==>
;                           (forall (any_result: Pulse.Lib.Core.slprop).
;                               Pulse.C.Types.Struct.has_struct_field r field r' **
;                               Pulse.C.Types.Base.pts_to r v **
;                               Pulse.C.Types.Base.pts_to r' v' **
;                               Pulse.Lib.Core.pure (Pulse.C.Types.Struct.struct_get_field v field ==
;                                   Pulse.C.Types.Base.unknown (fields.fd_typedef field)) ==
;                               any_result ==>
;                               (forall (res:
;                                   FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields)).
;                                   (* - Could not prove post-condition *)
;                                   (t' == fields.fd_type field ==>
;                                     t' == fields.fd_type field /\
;                                     (forall (any_result: Pulse.C.Types.Base.typedef t').
;                                         td' == any_result ==> fields.fd_def field)) /\
;                                   (t' == fields.fd_type field /\ td' == fields.fd_typedef field ==>
;                                     (forall (any_result: Pulse.C.Types.Struct.struct_t0 tn n fields)
;                                       .
;                                         res == any_result ==> t' == fields.fd_type field))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Struct.unstruct_field’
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
   ;; def=Pulse.C.Types.Struct.fsti(315,0-336,6); use=Pulse.C.Types.Struct.fsti(315,0-336,6)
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
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x7 (Tm_type U_zero))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x7))
       (HasType @x9 (FStar.Ghost.erased U_zero @x7))
       (HasType @x10 (Pulse.C.Types.Base.ref @x7 @x8))
       (HasType
        @x11
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
          @x3)
         @x6))
       ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Struct.fsti(316,8-336,6)
       (=
        (Pulse.C.Types.Struct.struct_get_field
         @x0
         @x1
         @x2
         @x3
         (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3) @x4)
         @x6)
        @x11))
      ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(330,50-330,60)
      (and
       ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(330,50-330,60)
       (or
        label_1
        ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(330,50-330,60)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
           @x3)
          @x6)))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(330,50-330,60)
       (forall ((@x12 Term))
        (! (implies
          (and
           (HasType
            @x12
            (Pulse.C.Types.Base.typedef
             (ApplyTT
              (ApplyTT
               (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
               @x3)
              @x6)))
           ;; def=Pulse.C.Types.Base.fsti(57,25-57,27); use=Pulse.C.Types.Struct.fsti(316,8-336,6)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
              @x3)
             @x6)
            @x12))
          ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Struct.fsti(330,34-330,41)
          (forall ((@x13 Term))
           (! (implies
             (and
              (HasType
               @x13
               (ApplyTT
                (ApplyTT
                 (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
                 @x3)
                @x6))
              ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Struct.fsti(330,34-330,41)
              (Valid
               ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Struct.fsti(330,34-330,41)
               (Pulse.C.Types.Base.fractionable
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
                 @x6)
                @x13))
              ;; def=Prims.fst(160,48-160,49); use=Pulse.C.Types.Struct.fsti(316,8-336,6)
              (=
               (Pulse.C.Types.Base.unknown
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
               @x13))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(316,8-336,6)
             (forall ((@x14 Term))
              (! (implies
                (and
                 (HasType @x14 Prims.prop)
                 ;; def=Pulse.Lib.Core.fsti(81,10-81,11); use=Pulse.C.Types.Struct.fsti(316,8-336,6)
                 (=
                  (Prims.eq2
                   U_zero
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                      @x1)
                     @x3)
                    @x6)
                   (Pulse.C.Types.Struct.struct_get_field
                    @x0
                    @x1
                    @x2
                    @x3
                    (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3) @x4)
                    @x6)
                   (Pulse.C.Types.Base.unknown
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
                  @x14))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(316,8-336,6)
                (forall ((@x15 Term))
                 (! (implies
                   (and
                    (HasType @x15 Pulse.Lib.Core.slprop)
                    ;; def=Pulse.Lib.Core.fsti(87,14-87,15); use=Pulse.C.Types.Struct.fsti(316,8-336,6)
                    (=
                     (Pulse.Lib.Core.pure
                      (Prims.eq2
                       U_zero
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                          @x1)
                         @x3)
                        @x6)
                       (Pulse.C.Types.Struct.struct_get_field
                        @x0
                        @x1
                        @x2
                        @x3
                        (FStar.Ghost.reveal
                         U_zero
                         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                         @x4)
                        @x6)
                       (Pulse.C.Types.Base.unknown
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
                     @x15))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(316,8-336,6)
                   (forall ((@x16 Term))
                    (! (implies
                      (and
                       (HasType @x16 Pulse.Lib.Core.slprop)
                       ;; def=Pulse.Lib.Core.fsti(87,14-87,15); use=Pulse.C.Types.Struct.fsti(316,8-336,6)
                       (=
                        (Pulse.Lib.Core.op_Star_Star
                         (Pulse.C.Types.Base.pts_to @x7 @x8 @x10 @x9)
                         (Pulse.Lib.Core.pure
                          (Prims.eq2
                           U_zero
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                              @x1)
                             @x3)
                            @x6)
                           (Pulse.C.Types.Struct.struct_get_field
                            @x0
                            @x1
                            @x2
                            @x3
                            (FStar.Ghost.reveal
                             U_zero
                             (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                             @x4)
                            @x6)
                           (Pulse.C.Types.Base.unknown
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
                             @x6)))))
                        @x16))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(316,8-336,6)
                      (forall ((@x17 Term))
                       (! (implies
                         (and
                          (HasType @x17 Pulse.Lib.Core.slprop)
                          ;; def=Pulse.Lib.Core.fsti(87,14-87,15); use=Pulse.C.Types.Struct.fsti(316,8-336,6)
                          (=
                           (Pulse.Lib.Core.op_Star_Star
                            (Pulse.C.Types.Base.pts_to
                             (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                             (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)
                             @x5
                             @x4)
                            (Pulse.Lib.Core.op_Star_Star
                             (Pulse.C.Types.Base.pts_to @x7 @x8 @x10 @x9)
                             (Pulse.Lib.Core.pure
                              (Prims.eq2
                               U_zero
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                  @x1)
                                 @x3)
                                @x6)
                               (Pulse.C.Types.Struct.struct_get_field
                                @x0
                                @x1
                                @x2
                                @x3
                                (FStar.Ghost.reveal
                                 U_zero
                                 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                 @x4)
                                @x6)
                               (Pulse.C.Types.Base.unknown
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
                                 @x6))))))
                           @x17))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(316,8-336,6)
                         (forall ((@x18 Term))
                          (! (implies
                            (and
                             (HasType @x18 Pulse.Lib.Core.slprop)
                             ;; def=Pulse.Lib.Core.fsti(459,5-459,8); use=Pulse.C.Types.Struct.fsti(316,8-336,6)
                             (=
                              (Pulse.Lib.Core.op_Star_Star
                               (Pulse.C.Types.Struct.has_struct_field
                                @x0
                                @x1
                                @x2
                                @x3
                                @x5
                                @x6
                                @x7
                                @x8
                                @x10)
                               (Pulse.Lib.Core.op_Star_Star
                                (Pulse.C.Types.Base.pts_to
                                 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                 (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)
                                 @x5
                                 @x4)
                                (Pulse.Lib.Core.op_Star_Star
                                 (Pulse.C.Types.Base.pts_to @x7 @x8 @x10 @x9)
                                 (Pulse.Lib.Core.pure
                                  (Prims.eq2
                                   U_zero
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                      @x1)
                                     @x3)
                                    @x6)
                                   (Pulse.C.Types.Struct.struct_get_field
                                    @x0
                                    @x1
                                    @x2
                                    @x3
                                    (FStar.Ghost.reveal
                                     U_zero
                                     (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                     @x4)
                                    @x6)
                                   (Pulse.C.Types.Base.unknown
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
                                     @x6)))))))
                              @x18))
                            ;; def=Pulse.C.Types.Struct.fsti(316,8-336,6); use=Pulse.C.Types.Struct.fsti(316,8-336,6)
                            (forall ((@x19 Term))
                             (! (implies
                               (HasType
                                @x19
                                (FStar.Ghost.erased
                                 U_zero
                                 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
                               ;; def=Prims.fst(419,66-427,89); use=Pulse.C.Types.Struct.fsti(332,68-336,5)
                               (and
                                (implies
                                 ;; def=Pulse.C.Types.Struct.fsti(333,6-333,32); use=Pulse.C.Types.Struct.fsti(333,6-333,32)
                                 (=
                                  @x7
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                     @x1)
                                    @x3)
                                   @x6))
                                 ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Struct.fsti(333,6-334,36)
                                 (and
                                  ;; def=Pulse.C.Types.Fields.fsti(24,44-24,55); use=Pulse.C.Types.Struct.fsti(334,6-334,9)
                                  (or
                                   label_2
                                   ;; def=Pulse.C.Types.Fields.fsti(24,44-24,55); use=Pulse.C.Types.Struct.fsti(334,6-334,9)
                                   (=
                                    @x7
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT
                                       Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                       @x1)
                                      @x3)
                                     @x6)))
                                  ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(333,6-334,36)
                                  (forall ((@x20 Term))
                                   (! (implies
                                     (and
                                      (HasType @x20 (Pulse.C.Types.Base.typedef @x7))
                                      ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Struct.fsti(333,6-334,36)
                                      (= @x8 @x20))
                                     ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(334,20-334,30)
                                     (or
                                      label_3
                                      ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(334,20-334,30)
                                      (BoxBool_proj_0
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok
                                          @x1)
                                         @x3)
                                        @x6))))
                                    :qid @query.9))))
                                (implies
                                 ;; def=Pulse.C.Types.Struct.fsti(333,6-334,36); use=Pulse.C.Types.Struct.fsti(333,6-334,36)
                                 (and
                                  ;; def=Pulse.C.Types.Struct.fsti(333,6-333,32); use=Pulse.C.Types.Struct.fsti(333,6-333,32)
                                  (=
                                   @x7
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                      @x1)
                                     @x3)
                                    @x6))
                                  ;; def=Pulse.C.Types.Struct.fsti(334,6-334,36); use=Pulse.C.Types.Struct.fsti(334,6-334,36)
                                  (=
                                   @x8
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                                      @x1)
                                     @x3)
                                    @x6)))
                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(332,68-336,5)
                                 (forall ((@x20 Term))
                                  (! (implies
                                    (and
                                     (HasType @x20 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))
                                     ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Struct.fsti(332,68-336,5)
                                     (=
                                      (FStar.Ghost.reveal
                                       U_zero
                                       (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                                       @x19)
                                      @x20))
                                    ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(335,60-335,62)
                                    (or
                                     label_4
                                     ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(335,60-335,62)
                                     (=
                                      @x7
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok
                                         @x1)
                                        @x3)
                                       @x6))))
                                   :qid @query.10)))))
                              :qid @query.8)))
                           :qid @query.7)))
                        :qid @query.6)))
                     :qid @query.5)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Struct.unstruct_field, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (v': FStar.Ghost.erased t') (r': Pulse.C.Types.Base.ref td')
;   (__: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields)).
;   (t' == fields.fd_type field ==>
;     (match fields as proj_ret returns$ _: Prims.string -> Type0 with
;       | { fd_def = _ ; fd_empty = _ ; fd_type = fd_type ; fd_typedef = _ } -> fd_type) field ==
;     t') /\
;   (t' == fields.fd_type field /\ td' == fields.fd_typedef field ==> t' == fields.fd_type field)
; Context: While encoding a query
; @Pulse.C.Types.Struct.fsti(358,5-362,5): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.C.Types.Struct.fsti(363,1-366,5): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Struct.unstruct_field_and_drop] (...)’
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
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x7 (Tm_type U_zero))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x7))
       (HasType @x9 (FStar.Ghost.erased U_zero @x7))
       (HasType @x10 (Pulse.C.Types.Base.ref @x7 @x8))
       (HasType @x11 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))))
      ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(349,17-361,59)
      (and
       (implies
        ;; def=Pulse.C.Types.Struct.fsti(359,9-359,11); use=Pulse.C.Types.Struct.fsti(359,9-359,11)
        (=
         @x7
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x6))
        ;; def=Pulse.C.Types.Struct.fsti(349,17-349,19); use=Pulse.C.Types.Struct.fsti(349,17-360,30)
        (or
         label_1
         ;; def=Pulse.C.Types.Struct.fsti(349,17-349,19); use=Pulse.C.Types.Struct.fsti(349,17-360,30)
         (=
          (ApplyTT
           (let ((@lb12 @x3)) (Pulse.C.Types.Fields.Mkfield_description_t_@fd_type @lb12))
           @x6)
          @x7)))
       (implies
        ;; def=Pulse.C.Types.Struct.fsti(359,6-360,36); use=Pulse.C.Types.Struct.fsti(359,6-360,36)
        (and
         ;; def=Pulse.C.Types.Struct.fsti(359,9-359,11); use=Pulse.C.Types.Struct.fsti(359,9-359,11)
         (=
          @x7
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
            @x3)
           @x6))
         ;; def=Pulse.C.Types.Struct.fsti(360,10-360,12); use=Pulse.C.Types.Struct.fsti(360,10-360,12)
         (=
          @x8
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
            @x3)
           @x6)))
        ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(361,50-361,59)
        (or
         label_2
         ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(361,50-361,59)
         (=
          @x7
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
            @x3)
           @x6))))))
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

; QUERY ID: (Pulse.C.Types.Struct.unstruct_field_and_drop, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_d84f1df9485da76c73c4d73f3aeba032 (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named refinement_kinding_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
      (=
       (Pulse.C.Types.Struct.struct_get_field
        @x2
        @x3
        @x4
        @x5
        (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x2 @x3 @x4 @x5) @x6)
        @x7)
       (Pulse.C.Types.Base.unknown
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
          @x5)
         @x7)
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
          @x5)
         @x7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named refinement_interpretation_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
; haseq for Tm_refine_d84f1df9485da76c73c4d73f3aeba032
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named haseqTm_refine_d84f1df9485da76c73c4d73f3aeba032))


; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (v': FStar.Ghost.erased t') (r': Pulse.C.Types.Base.ref td')
;   (__:
;   Prims.squash (Pulse.C.Types.Struct.struct_get_field v field ==
;       Pulse.C.Types.Base.unknown (fields.fd_typedef field))).
;   Pulse.C.Types.Struct.struct_get_field v field ==
;   Pulse.C.Types.Base.unknown (fields.fd_typedef field)
; Context: While encoding a query
; @Pulse.C.Types.Struct.fsti(364,12-364,37): st
; @Pulse.C.Types.Struct.fsti(364,12-364,37): Tm_ST
; @Pulse.C.Types.Struct.fsti(363,1-366,5): check_bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): Tm_Bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): check_tot_bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): Tm_TotBind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Struct.unstruct_field_and_drop] (...)’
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
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x7 (Tm_type U_zero))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x7))
       (HasType @x9 (FStar.Ghost.erased U_zero @x7))
       (HasType @x10 (Pulse.C.Types.Base.ref @x7 @x8))
       (HasType @x11 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x6)))
      ;; def=Pulse.C.Types.Struct.fsti(47,15-364,34); use=Pulse.C.Types.Struct.fsti(330,23-364,34)
      (or
       label_1
       ;; def=Pulse.C.Types.Struct.fsti(47,15-364,34); use=Pulse.C.Types.Struct.fsti(330,23-364,34)
       (=
        (Pulse.C.Types.Struct.struct_get_field
         @x0
         @x1
         @x2
         @x3
         (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3) @x4)
         @x6)
        (Pulse.C.Types.Base.unknown
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x6)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Struct.unstruct_field_and_drop, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_d84f1df9485da76c73c4d73f3aeba032 (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named refinement_kinding_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
      (=
       (Pulse.C.Types.Struct.struct_get_field
        @x2
        @x3
        @x4
        @x5
        (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x2 @x3 @x4 @x5) @x6)
        @x7)
       (Pulse.C.Types.Base.unknown
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
          @x5)
         @x7)
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
          @x5)
         @x7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named refinement_interpretation_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
; haseq for Tm_refine_d84f1df9485da76c73c4d73f3aeba032
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named haseqTm_refine_d84f1df9485da76c73c4d73f3aeba032))




; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (v': FStar.Ghost.erased t') (r': Pulse.C.Types.Base.ref td')
;   (__:
;   Prims.squash (Pulse.C.Types.Struct.struct_get_field v field ==
;       Pulse.C.Types.Base.unknown (fields.fd_typedef field)))
;   (__: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields)).
;   (t' == fields.fd_type field ==>
;     t' ==
;     (match fields as proj_ret returns$ _: Prims.string -> Type0 with
;       | { fd_def = _ ; fd_empty = _ ; fd_type = fd_type ; fd_typedef = _ } -> fd_type) field) /\
;   (t' == fields.fd_type field /\ td' == fields.fd_typedef field ==> t' == fields.fd_type field)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.C.Types.Struct.fsti(364,12-364,37): st
; @Pulse.C.Types.Struct.fsti(364,12-364,37): Tm_ST
; @Pulse.C.Types.Struct.fsti(363,1-366,5): check_bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): Tm_Bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): check_tot_bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): Tm_TotBind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Struct.unstruct_field_and_drop] (...)’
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
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x7 (Tm_type U_zero))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x7))
       (HasType @x9 (FStar.Ghost.erased U_zero @x7))
       (HasType @x10 (Pulse.C.Types.Base.ref @x7 @x8))
       (HasType @x11 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x6))
       (HasType @x12 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))))
      ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(335,50-364,26)
      (and
       (implies
        ;; def=Pulse.C.Types.Struct.fsti(333,6-333,32); use=Pulse.C.Types.Struct.fsti(364,12-364,26)
        (=
         @x7
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x6))
        ;; def=Pulse.C.Types.Fields.fsti(24,44-24,55); use=Pulse.C.Types.Struct.fsti(351,11-364,26)
        (or
         label_1
         ;; def=Pulse.C.Types.Fields.fsti(24,44-24,55); use=Pulse.C.Types.Struct.fsti(351,11-364,26)
         (=
          @x7
          (ApplyTT
           (let ((@lb13 @x3)) (Pulse.C.Types.Fields.Mkfield_description_t_@fd_type @lb13))
           @x6))))
       (implies
        ;; def=Pulse.C.Types.Struct.fsti(333,6-334,36); use=Pulse.C.Types.Struct.fsti(364,12-364,26)
        (and
         ;; def=Pulse.C.Types.Struct.fsti(333,6-333,32); use=Pulse.C.Types.Struct.fsti(364,12-364,26)
         (=
          @x7
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
            @x3)
           @x6))
         ;; def=Pulse.C.Types.Struct.fsti(334,6-334,36); use=Pulse.C.Types.Struct.fsti(364,12-364,26)
         (=
          @x8
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
            @x3)
           @x6)))
        ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(335,50-335,59)
        (or
         label_2
         ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(335,50-335,59)
         (=
          @x7
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
            @x3)
           @x6))))))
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

; QUERY ID: (Pulse.C.Types.Struct.unstruct_field_and_drop, 3)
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


(declare-fun Tm_refine_d84f1df9485da76c73c4d73f3aeba032 (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named refinement_kinding_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
      (=
       (Pulse.C.Types.Struct.struct_get_field
        @x2
        @x3
        @x4
        @x5
        (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x2 @x3 @x4 @x5) @x6)
        @x7)
       (Pulse.C.Types.Base.unknown
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
          @x5)
         @x7)
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
          @x5)
         @x7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named refinement_interpretation_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
; haseq for Tm_refine_d84f1df9485da76c73c4d73f3aeba032
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named haseqTm_refine_d84f1df9485da76c73c4d73f3aeba032))



(declare-fun
 Tm_refine_d832ff7aa93cf374416cfe555f38755e
 (Term Term Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(38,134-364,34); use=Pulse.C.Types.Struct.fsti(333,9-364,34)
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
   (! (HasType
     (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d832ff7aa93cf374416cfe555f38755e))
  :named refinement_kinding_Tm_refine_d832ff7aa93cf374416cfe555f38755e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(38,134-364,34); use=Pulse.C.Types.Struct.fsti(333,9-364,34)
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
     (@x11 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(323,8-364,34); use=Pulse.C.Types.Struct.fsti(333,9-364,34)
      (=
       @x2
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
         @x4)
        @x5))
      ;; def=Pulse.C.Types.Struct.fsti(334,20-364,34); use=Pulse.C.Types.Struct.fsti(334,10-364,34)
      (=
       @x6
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
         @x4)
        @x5))
      ;; def=Pulse.C.Types.Struct.fsti(38,134-364,34); use=Pulse.C.Types.Struct.fsti(335,12-364,34)
      (=
       (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x7 @x3 @x8 @x4) @x9)
       (Pulse.C.Types.Struct.struct_set_field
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
         (FStar.Ghost.reveal U_zero @x2 @x10))
        (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x7 @x3 @x8 @x4) @x11)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :qid refinement_interpretation_Tm_refine_d832ff7aa93cf374416cfe555f38755e))
  :named refinement_interpretation_Tm_refine_d832ff7aa93cf374416cfe555f38755e))
; haseq for Tm_refine_d832ff7aa93cf374416cfe555f38755e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(38,134-364,34); use=Pulse.C.Types.Struct.fsti(333,9-364,34)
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
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))))
    :qid haseqTm_refine_d832ff7aa93cf374416cfe555f38755e))
  :named haseqTm_refine_d832ff7aa93cf374416cfe555f38755e))



; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (v': FStar.Ghost.erased t') (r': Pulse.C.Types.Base.ref td')
;   (__:
;   Prims.squash (Pulse.C.Types.Struct.struct_get_field v field ==
;       Pulse.C.Types.Base.unknown (fields.fd_typedef field)))
;   (res: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (__:
;   Prims.squash (t' == fields.fd_type field /\ td' == fields.fd_typedef field /\
;       res == Pulse.C.Types.Struct.struct_set_field field (FStar.Pervasives.coerce_eq () v') v))
;   (__: Prims.unit).
;   t' == fields.fd_type field /\ td' == fields.fd_typedef field /\
;   res == Pulse.C.Types.Struct.struct_set_field field (FStar.Pervasives.coerce_eq () v') v
; Context: While encoding a query
; @Pulse.C.Types.Struct.fsti(366,2-366,5): check_return
; @Pulse.C.Types.Struct.fsti(366,2-366,5): Tm_Return
; @Pulse.C.Types.Struct.fsti(365,2-366,5): check_bind
; @Pulse.C.Types.Struct.fsti(365,2-366,5): Tm_Bind
; @Pulse.C.Types.Struct.fsti(365,2-366,5): check_bind
; @Pulse.C.Types.Struct.fsti(365,2-366,5): Tm_Bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): check_bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): Tm_Bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): check_tot_bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): Tm_TotBind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Struct.unstruct_field_and_drop] (...)’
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
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x7 (Tm_type U_zero))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x7))
       (HasType @x9 (FStar.Ghost.erased U_zero @x7))
       (HasType @x10 (Pulse.C.Types.Base.ref @x7 @x8))
       (HasType @x11 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x6))
       (HasType @x12 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x13
        (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x7 @x1 @x3 @x6 @x8 @x0 @x2 @x12 @x9 @x4))
       (HasType @x14 Prims.unit))
      ;; def=Pulse.C.Types.Struct.fsti(33,0-361,83); use=Pulse.C.Types.Struct.fsti(344,41-361,83)
      (and
       ;; def=Pulse.C.Types.Struct.fsti(344,41-359,32); use=Pulse.C.Types.Struct.fsti(344,41-359,32)
       (or
        label_1
        ;; def=Pulse.C.Types.Struct.fsti(344,41-359,32); use=Pulse.C.Types.Struct.fsti(344,41-359,32)
        (=
         @x7
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x6)))
       ;; def=Pulse.C.Types.Struct.fsti(344,41-360,36); use=Pulse.C.Types.Struct.fsti(344,41-360,36)
       (or
        label_2
        ;; def=Pulse.C.Types.Struct.fsti(344,41-360,36); use=Pulse.C.Types.Struct.fsti(344,41-360,36)
        (=
         @x8
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
           @x3)
          @x6)))
       ;; def=Pulse.C.Types.Struct.fsti(33,0-361,83); use=Pulse.C.Types.Struct.fsti(344,41-361,83)
       (or
        label_3
        ;; def=Pulse.C.Types.Struct.fsti(33,0-361,83); use=Pulse.C.Types.Struct.fsti(344,41-361,83)
        (=
         (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3) @x12)
         (Pulse.C.Types.Struct.struct_set_field
          @x0
          @x1
          @x2
          @x3
          @x6
          (FStar.Pervasives.coerce_eq
           U_zero
           @x7
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
             @x3)
            @x6)
           Tm_unit
           (FStar.Ghost.reveal U_zero @x7 @x9))
          (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3) @x4))))))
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

; QUERY ID: (Pulse.C.Types.Struct.unstruct_field_and_drop, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_d84f1df9485da76c73c4d73f3aeba032 (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named refinement_kinding_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
      (=
       (Pulse.C.Types.Struct.struct_get_field
        @x2
        @x3
        @x4
        @x5
        (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x2 @x3 @x4 @x5) @x6)
        @x7)
       (Pulse.C.Types.Base.unknown
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
          @x5)
         @x7)
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
          @x5)
         @x7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named refinement_interpretation_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
; haseq for Tm_refine_d84f1df9485da76c73c4d73f3aeba032
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named haseqTm_refine_d84f1df9485da76c73c4d73f3aeba032))



(declare-fun
 Tm_refine_d832ff7aa93cf374416cfe555f38755e
 (Term Term Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(38,134-364,34); use=Pulse.C.Types.Struct.fsti(333,9-364,34)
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
   (! (HasType
     (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d832ff7aa93cf374416cfe555f38755e))
  :named refinement_kinding_Tm_refine_d832ff7aa93cf374416cfe555f38755e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(38,134-364,34); use=Pulse.C.Types.Struct.fsti(333,9-364,34)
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
     (@x11 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(323,8-364,34); use=Pulse.C.Types.Struct.fsti(333,9-364,34)
      (=
       @x2
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
         @x4)
        @x5))
      ;; def=Pulse.C.Types.Struct.fsti(334,20-364,34); use=Pulse.C.Types.Struct.fsti(334,10-364,34)
      (=
       @x6
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
         @x4)
        @x5))
      ;; def=Pulse.C.Types.Struct.fsti(38,134-364,34); use=Pulse.C.Types.Struct.fsti(335,12-364,34)
      (=
       (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x7 @x3 @x8 @x4) @x9)
       (Pulse.C.Types.Struct.struct_set_field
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
         (FStar.Ghost.reveal U_zero @x2 @x10))
        (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x7 @x3 @x8 @x4) @x11)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :qid refinement_interpretation_Tm_refine_d832ff7aa93cf374416cfe555f38755e))
  :named refinement_interpretation_Tm_refine_d832ff7aa93cf374416cfe555f38755e))
; haseq for Tm_refine_d832ff7aa93cf374416cfe555f38755e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(38,134-364,34); use=Pulse.C.Types.Struct.fsti(333,9-364,34)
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
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))))
    :qid haseqTm_refine_d832ff7aa93cf374416cfe555f38755e))
  :named haseqTm_refine_d832ff7aa93cf374416cfe555f38755e))




; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (v': FStar.Ghost.erased t') (r': Pulse.C.Types.Base.ref td')
;   (__:
;   Prims.squash (Pulse.C.Types.Struct.struct_get_field v field ==
;       Pulse.C.Types.Base.unknown (fields.fd_typedef field)))
;   (res: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (__:
;   Prims.squash (t' == fields.fd_type field /\ td' == fields.fd_typedef field /\
;       res == Pulse.C.Types.Struct.struct_set_field field (FStar.Pervasives.coerce_eq () v') v))
;   (__: Prims.unit) (__: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields)).
;   (t' == fields.fd_type field ==>
;     (match fields as proj_ret returns$ _: Prims.string -> Type0 with
;       | { fd_def = _ ; fd_empty = _ ; fd_type = fd_type ; fd_typedef = _ } -> fd_type) field ==
;     t') /\
;   (t' == fields.fd_type field /\ td' == fields.fd_typedef field ==> t' == fields.fd_type field)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.C.Types.Struct.fsti(366,2-366,5): check_return
; @Pulse.C.Types.Struct.fsti(366,2-366,5): Tm_Return
; @Pulse.C.Types.Struct.fsti(365,2-366,5): check_bind
; @Pulse.C.Types.Struct.fsti(365,2-366,5): Tm_Bind
; @Pulse.C.Types.Struct.fsti(365,2-366,5): check_bind
; @Pulse.C.Types.Struct.fsti(365,2-366,5): Tm_Bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): check_bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): Tm_Bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): check_tot_bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): Tm_TotBind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Struct.unstruct_field_and_drop] (...)’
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
      (@x14 Term)
      (@x15 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x7 (Tm_type U_zero))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x7))
       (HasType @x9 (FStar.Ghost.erased U_zero @x7))
       (HasType @x10 (Pulse.C.Types.Base.ref @x7 @x8))
       (HasType @x11 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x6))
       (HasType @x12 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x13
        (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x7 @x1 @x3 @x6 @x8 @x0 @x2 @x12 @x9 @x4))
       (HasType @x14 Prims.unit)
       (HasType @x15 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))))
      ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(349,17-361,59)
      (and
       (implies
        ;; def=Pulse.C.Types.Struct.fsti(359,9-359,11); use=Pulse.C.Types.Struct.fsti(359,9-359,11)
        (=
         @x7
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x6))
        ;; def=Pulse.C.Types.Struct.fsti(349,17-349,19); use=Pulse.C.Types.Struct.fsti(349,17-360,30)
        (or
         label_1
         ;; def=Pulse.C.Types.Struct.fsti(349,17-349,19); use=Pulse.C.Types.Struct.fsti(349,17-360,30)
         (=
          (ApplyTT
           (let ((@lb16 @x3)) (Pulse.C.Types.Fields.Mkfield_description_t_@fd_type @lb16))
           @x6)
          @x7)))
       (implies
        ;; def=Pulse.C.Types.Struct.fsti(359,6-360,36); use=Pulse.C.Types.Struct.fsti(359,6-360,36)
        (and
         ;; def=Pulse.C.Types.Struct.fsti(359,9-359,11); use=Pulse.C.Types.Struct.fsti(359,9-359,11)
         (=
          @x7
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
            @x3)
           @x6))
         ;; def=Pulse.C.Types.Struct.fsti(360,10-360,12); use=Pulse.C.Types.Struct.fsti(360,10-360,12)
         (=
          @x8
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
            @x3)
           @x6)))
        ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(361,50-361,59)
        (or
         label_2
         ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.Struct.fsti(361,50-361,59)
         (=
          @x7
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
            @x3)
           @x6))))))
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

; QUERY ID: (Pulse.C.Types.Struct.unstruct_field_and_drop, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_d84f1df9485da76c73c4d73f3aeba032 (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named refinement_kinding_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
      (=
       (Pulse.C.Types.Struct.struct_get_field
        @x2
        @x3
        @x4
        @x5
        (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x2 @x3 @x4 @x5) @x6)
        @x7)
       (Pulse.C.Types.Base.unknown
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
          @x5)
         @x7)
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
          @x5)
         @x7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named refinement_interpretation_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
; haseq for Tm_refine_d84f1df9485da76c73c4d73f3aeba032
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-354,66); use=Pulse.C.Types.Struct.fsti(344,41-354,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named haseqTm_refine_d84f1df9485da76c73c4d73f3aeba032))



(declare-fun
 Tm_refine_d832ff7aa93cf374416cfe555f38755e
 (Term Term Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(38,134-364,34); use=Pulse.C.Types.Struct.fsti(333,9-364,34)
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
   (! (HasType
     (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d832ff7aa93cf374416cfe555f38755e))
  :named refinement_kinding_Tm_refine_d832ff7aa93cf374416cfe555f38755e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(38,134-364,34); use=Pulse.C.Types.Struct.fsti(333,9-364,34)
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
     (@x11 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(323,8-364,34); use=Pulse.C.Types.Struct.fsti(333,9-364,34)
      (=
       @x2
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
         @x4)
        @x5))
      ;; def=Pulse.C.Types.Struct.fsti(334,20-364,34); use=Pulse.C.Types.Struct.fsti(334,10-364,34)
      (=
       @x6
       (ApplyTT
        (ApplyTT
         (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
         @x4)
        @x5))
      ;; def=Pulse.C.Types.Struct.fsti(38,134-364,34); use=Pulse.C.Types.Struct.fsti(335,12-364,34)
      (=
       (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x7 @x3 @x8 @x4) @x9)
       (Pulse.C.Types.Struct.struct_set_field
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
         (FStar.Ghost.reveal U_zero @x2 @x10))
        (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x7 @x3 @x8 @x4) @x11)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :qid refinement_interpretation_Tm_refine_d832ff7aa93cf374416cfe555f38755e))
  :named refinement_interpretation_Tm_refine_d832ff7aa93cf374416cfe555f38755e))
; haseq for Tm_refine_d832ff7aa93cf374416cfe555f38755e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(38,134-364,34); use=Pulse.C.Types.Struct.fsti(333,9-364,34)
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
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))))
    :qid haseqTm_refine_d832ff7aa93cf374416cfe555f38755e))
  :named haseqTm_refine_d832ff7aa93cf374416cfe555f38755e))







; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (t': Type0) (td': Pulse.C.Types.Base.typedef t')
;   (v': FStar.Ghost.erased t') (r': Pulse.C.Types.Base.ref td')
;   (__:
;   Prims.squash (Pulse.C.Types.Struct.struct_get_field v field ==
;       Pulse.C.Types.Base.unknown (fields.fd_typedef field)))
;   (res: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (__:
;   Prims.squash (t' == fields.fd_type field /\ td' == fields.fd_typedef field /\
;       res == Pulse.C.Types.Struct.struct_set_field field (FStar.Pervasives.coerce_eq () v') v))
;   (__: Prims.unit) (__: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (__:
;   Prims.squash (t' == fields.fd_type field /\ td' == fields.fd_typedef field /\
;       __ == Pulse.C.Types.Struct.struct_set_field field (FStar.Pervasives.coerce_eq () v') v)).
;   t' == fields.fd_type field /\ td' == fields.fd_typedef field /\
;   __ == Pulse.C.Types.Struct.struct_set_field field (FStar.Pervasives.coerce_eq () v') v
; Context: While encoding a query
; @Pulse.C.Types.Struct.fsti(366,2-366,5): check_return
; @Pulse.C.Types.Struct.fsti(366,2-366,5): Tm_Return
; @Pulse.C.Types.Struct.fsti(365,2-366,5): check_bind
; @Pulse.C.Types.Struct.fsti(365,2-366,5): Tm_Bind
; @Pulse.C.Types.Struct.fsti(365,2-366,5): check_bind
; @Pulse.C.Types.Struct.fsti(365,2-366,5): Tm_Bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): check_bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): Tm_Bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): check_tot_bind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): Tm_TotBind
; @Pulse.C.Types.Struct.fsti(363,1-366,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Struct.unstruct_field_and_drop] (...)’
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
      (@x14 Term)
      (@x15 Term)
      (@x16 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType @x7 (Tm_type U_zero))
       (HasType @x8 (Pulse.C.Types.Base.typedef @x7))
       (HasType @x9 (FStar.Ghost.erased U_zero @x7))
       (HasType @x10 (Pulse.C.Types.Base.ref @x7 @x8))
       (HasType @x11 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x6))
       (HasType @x12 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x13
        (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x7 @x1 @x3 @x6 @x8 @x0 @x2 @x12 @x9 @x4))
       (HasType @x14 Prims.unit)
       (HasType @x15 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x16
        (Tm_refine_d832ff7aa93cf374416cfe555f38755e @x7 @x1 @x3 @x6 @x8 @x0 @x2 @x15 @x9 @x4)))
      ;; def=Pulse.C.Types.Struct.fsti(33,0-361,83); use=Pulse.C.Types.Struct.fsti(344,41-361,83)
      (and
       ;; def=Pulse.C.Types.Struct.fsti(344,41-359,32); use=Pulse.C.Types.Struct.fsti(344,41-359,32)
       (or
        label_1
        ;; def=Pulse.C.Types.Struct.fsti(344,41-359,32); use=Pulse.C.Types.Struct.fsti(344,41-359,32)
        (=
         @x7
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x6)))
       ;; def=Pulse.C.Types.Struct.fsti(344,41-360,36); use=Pulse.C.Types.Struct.fsti(344,41-360,36)
       (or
        label_2
        ;; def=Pulse.C.Types.Struct.fsti(344,41-360,36); use=Pulse.C.Types.Struct.fsti(344,41-360,36)
        (=
         @x8
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
           @x3)
          @x6)))
       ;; def=Pulse.C.Types.Struct.fsti(33,0-361,83); use=Pulse.C.Types.Struct.fsti(344,41-361,83)
       (or
        label_3
        ;; def=Pulse.C.Types.Struct.fsti(33,0-361,83); use=Pulse.C.Types.Struct.fsti(344,41-361,83)
        (=
         (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3) @x15)
         (Pulse.C.Types.Struct.struct_set_field
          @x0
          @x1
          @x2
          @x3
          @x6
          (FStar.Pervasives.coerce_eq
           U_zero
           @x7
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
             @x3)
            @x6)
           Tm_unit
           (FStar.Ghost.reveal U_zero @x7 @x9))
          (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3) @x4))))))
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

; QUERY ID: (Pulse.C.Types.Struct.unstruct_field_and_drop, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)





(declare-fun Tm_refine_d84f1df9485da76c73c4d73f3aeba032 (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-384,66); use=Pulse.C.Types.Struct.fsti(376,41-384,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named refinement_kinding_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-384,66); use=Pulse.C.Types.Struct.fsti(376,41-384,66)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(33,0-384,66); use=Pulse.C.Types.Struct.fsti(376,41-384,66)
      (=
       (Pulse.C.Types.Struct.struct_get_field
        @x2
        @x3
        @x4
        @x5
        (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x2 @x3 @x4 @x5) @x6)
        @x7)
       (Pulse.C.Types.Base.unknown
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
          @x5)
         @x7)
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
          @x5)
         @x7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named refinement_interpretation_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
; haseq for Tm_refine_d84f1df9485da76c73c4d73f3aeba032
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-384,66); use=Pulse.C.Types.Struct.fsti(376,41-384,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named haseqTm_refine_d84f1df9485da76c73c4d73f3aeba032))


; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (v': FStar.Ghost.erased (fields.fd_type field))
;   (r': Pulse.C.Types.Base.ref (fields.fd_typedef field))
;   (__:
;   Prims.squash (Pulse.C.Types.Struct.struct_get_field v field ==
;       Pulse.C.Types.Base.unknown (fields.fd_typedef field))).
;   Pulse.C.Types.Struct.struct_get_field v field ==
;   Pulse.C.Types.Base.unknown (fields.fd_typedef field)
; Context: While encoding a query
; @Pulse.C.Types.Struct.fsti(392,2-392,27): st
; @Pulse.C.Types.Struct.fsti(392,2-392,27): Tm_ST
; @Pulse.C.Types.Struct.fsti(392,2-392,27): Tm_Return
; @Pulse.C.Types.Struct.fsti(392,2-392,27): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Struct.unstruct_field_alt] (...)’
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
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType
        @x7
        (FStar.Ghost.erased
         U_zero
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x6)))
       (HasType
        @x8
        (Pulse.C.Types.Base.ref
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x6)
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
           @x3)
          @x6)))
       (HasType @x9 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x6)))
      ;; def=Pulse.C.Types.Struct.fsti(47,15-392,24); use=Pulse.C.Types.Struct.fsti(330,23-392,24)
      (or
       label_1
       ;; def=Pulse.C.Types.Struct.fsti(47,15-392,24); use=Pulse.C.Types.Struct.fsti(330,23-392,24)
       (=
        (Pulse.C.Types.Struct.struct_get_field
         @x0
         @x1
         @x2
         @x3
         (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3) @x4)
         @x6)
        (Pulse.C.Types.Base.unknown
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x6)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Struct.unstruct_field_alt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)





(declare-fun Tm_refine_d84f1df9485da76c73c4d73f3aeba032 (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-384,66); use=Pulse.C.Types.Struct.fsti(376,41-384,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named refinement_kinding_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-384,66); use=Pulse.C.Types.Struct.fsti(376,41-384,66)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(33,0-384,66); use=Pulse.C.Types.Struct.fsti(376,41-384,66)
      (=
       (Pulse.C.Types.Struct.struct_get_field
        @x2
        @x3
        @x4
        @x5
        (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x2 @x3 @x4 @x5) @x6)
        @x7)
       (Pulse.C.Types.Base.unknown
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
          @x5)
         @x7)
        (ApplyTT
         (ApplyTT
          (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x3)
          @x5)
         @x7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named refinement_interpretation_Tm_refine_d84f1df9485da76c73c4d73f3aeba032))
; haseq for Tm_refine_d84f1df9485da76c73c4d73f3aeba032
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(33,0-384,66); use=Pulse.C.Types.Struct.fsti(376,41-384,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_d84f1df9485da76c73c4d73f3aeba032))
  :named haseqTm_refine_d84f1df9485da76c73c4d73f3aeba032))



(declare-fun
 Tm_refine_178087c6c9446b7a7461fb24eaa3ccc5
 (Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(38,134-392,24); use=Pulse.C.Types.Struct.fsti(335,12-392,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_178087c6c9446b7a7461fb24eaa3ccc5 @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_178087c6c9446b7a7461fb24eaa3ccc5 @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_178087c6c9446b7a7461fb24eaa3ccc5))
  :named refinement_kinding_Tm_refine_178087c6c9446b7a7461fb24eaa3ccc5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(38,134-392,24); use=Pulse.C.Types.Struct.fsti(335,12-392,24)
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
     (@x9 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_178087c6c9446b7a7461fb24eaa3ccc5 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.fsti(38,134-392,24); use=Pulse.C.Types.Struct.fsti(335,12-392,24)
      (=
       (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x2 @x3 @x4 @x5) @x6)
       (Pulse.C.Types.Struct.struct_set_field
        @x2
        @x3
        @x4
        @x5
        @x7
        (FStar.Pervasives.coerce_eq
         U_zero
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
           @x5)
          @x7)
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
           @x5)
          @x7)
         Tm_unit
         (FStar.Ghost.reveal
          U_zero
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x3)
            @x5)
           @x7)
          @x8))
        (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x2 @x3 @x4 @x5) @x9)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_178087c6c9446b7a7461fb24eaa3ccc5 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_178087c6c9446b7a7461fb24eaa3ccc5))
  :named refinement_interpretation_Tm_refine_178087c6c9446b7a7461fb24eaa3ccc5))
; haseq for Tm_refine_178087c6c9446b7a7461fb24eaa3ccc5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Struct.fsti(38,134-392,24); use=Pulse.C.Types.Struct.fsti(335,12-392,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_178087c6c9446b7a7461fb24eaa3ccc5 @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_178087c6c9446b7a7461fb24eaa3ccc5 @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_178087c6c9446b7a7461fb24eaa3ccc5))
  :named haseqTm_refine_178087c6c9446b7a7461fb24eaa3ccc5))

; Encoding query formula : forall (tn: Type0) (tf: Type0) (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Struct.struct0 tn n fields))
;   (field: Pulse.C.Types.Fields.field_t fields) (v': FStar.Ghost.erased (fields.fd_type field))
;   (r': Pulse.C.Types.Base.ref (fields.fd_typedef field))
;   (__:
;   Prims.squash (Pulse.C.Types.Struct.struct_get_field v field ==
;       Pulse.C.Types.Base.unknown (fields.fd_typedef field)))
;   (_fret: FStar.Ghost.erased (Pulse.C.Types.Struct.struct_t0 tn n fields))
;   (__:
;   Prims.squash (_fret ==
;       Pulse.C.Types.Struct.struct_set_field field (FStar.Pervasives.coerce_eq () v') v)).
;   _fret == Pulse.C.Types.Struct.struct_set_field field v' v
; Context: While encoding a query
; @Pulse.C.Types.Struct.fsti(392,2-392,27): st
; @Pulse.C.Types.Struct.fsti(392,2-392,27): Tm_ST
; @Pulse.C.Types.Struct.fsti(392,2-392,27): Tm_Return
; @Pulse.C.Types.Struct.fsti(392,2-392,27): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Struct.unstruct_field_alt] (...)’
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
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
         (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)))
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType
        @x7
        (FStar.Ghost.erased
         U_zero
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x6)))
       (HasType
        @x8
        (Pulse.C.Types.Base.ref
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
           @x3)
          @x6)
         (ApplyTT
          (ApplyTT
           (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok @x1)
           @x3)
          @x6)))
       (HasType @x9 (Tm_refine_d84f1df9485da76c73c4d73f3aeba032 @x0 @x1 @x2 @x3 @x4 @x6))
       (HasType @x10 (FStar.Ghost.erased U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
       (HasType @x11 (Tm_refine_178087c6c9446b7a7461fb24eaa3ccc5 @x0 @x1 @x2 @x3 @x10 @x6 @x7 @x4)))
      ;; def=Pulse.C.Types.Struct.fsti(33,0-389,52); use=Pulse.C.Types.Struct.fsti(376,41-389,52)
      (or
       label_1
       ;; def=Pulse.C.Types.Struct.fsti(33,0-389,52); use=Pulse.C.Types.Struct.fsti(376,41-389,52)
       (=
        (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3) @x10)
        (Pulse.C.Types.Struct.struct_set_field
         @x0
         @x1
         @x2
         @x3
         @x6
         (FStar.Ghost.reveal
          U_zero
          (ApplyTT
           (ApplyTT
            (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_type@tok @x1)
            @x3)
           @x6)
          @x7)
         (FStar.Ghost.reveal U_zero (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3) @x4)))))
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

; QUERY ID: (Pulse.C.Types.Struct.unstruct_field_alt, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)




; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (s: Pulse.C.Types.Struct.struct_t0 tn n fields)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (field: s: Prims.string{fields.fd_def s}). fields.fd_def field
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Struct.fractionable_struct’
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
   ;; def=Pulse.C.Types.Struct.fsti(396,0-404,49); use=Pulse.C.Types.Struct.fsti(396,0-404,49)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))
       (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Pulse.C.Types.Struct.fsti(403,2-403,128); use=Pulse.C.Types.Struct.fsti(403,2-403,128)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_1a60a361e61885d5042d1e902f40252d @x1 @x3))
         ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(403,82-403,92)
         (or
          label_1
          ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(403,82-403,92)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
             @x3)
            @x6))))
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

; QUERY ID: (Pulse.C.Types.Struct.fractionable_struct, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Less_Equals_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
(declare-fun Pulse.C.Types.Base.mk_fraction (Term Term Term Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf (Term Term Term) Term)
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
; Lemma: Pulse.C.Types.Struct.fractionable_struct
;;; Fact-ids: Name Pulse.C.Types.Struct.fractionable_struct; Namespace Pulse.C.Types.Struct
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 Prims.string)
      (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
      (HasType @x4 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)))
     ;; def=Pulse.C.Types.Struct.fsti(403,2-403,128); use=Pulse.C.Types.Struct.fsti(403,2-403,128)
     (iff
      ;; def=Pulse.C.Types.Struct.fsti(403,3-403,39); use=Pulse.C.Types.Struct.fsti(403,3-403,39)
      (Valid
       ;; def=Pulse.C.Types.Struct.fsti(403,3-403,39); use=Pulse.C.Types.Struct.fsti(403,3-403,39)
       (Pulse.C.Types.Base.fractionable
        (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
        (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)
        @x4))
      ;; def=Pulse.C.Types.Struct.fsti(403,45-403,127); use=Pulse.C.Types.Struct.fsti(403,45-403,127)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_1a60a361e61885d5042d1e902f40252d @x1 @x3))
         ;; def=Pulse.C.Types.Struct.fsti(403,61-403,126); use=Pulse.C.Types.Struct.fsti(403,61-403,126)
         (Valid
          ;; def=Pulse.C.Types.Struct.fsti(403,61-403,126); use=Pulse.C.Types.Struct.fsti(403,61-403,126)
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
           (Pulse.C.Types.Struct.struct_get_field @x0 @x1 @x2 @x3 @x4 @x5))))
        :qid lemma_Pulse.C.Types.Struct.fractionable_struct.1))))
    :pattern
     ((Pulse.C.Types.Base.fractionable
       (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
       (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)
       @x4))
    :qid lemma_Pulse.C.Types.Struct.fractionable_struct))
  :named lemma_Pulse.C.Types.Struct.fractionable_struct))
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Valid (FStar.Real.op_Greater_Dot @x0 @x1)) (> (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Greater_Dot))
  :named primitive_FStar.Real.op_Greater_Dot))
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
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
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
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named typing_FStar.Real.real))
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
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)







; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (s: Pulse.C.Types.Struct.struct_t0 tn n fields)
;   (p: PulseCore.FractionalPermission.perm)
;   (field: Pulse.C.Types.Fields.field_t fields)
;   (_: Prims.squash (Pulse.C.Types.Base.fractionable (Pulse.C.Types.Struct.struct0 tn n fields) s)).
;   (* - Could not prove post-condition *)
;   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Struct.struct0 tn n fields) s /\
;   (forall (ghost_result: Pulse.C.Types.Struct.struct_t0 tn n fields).
;       (p <=. 1.0R ==>
;         Pulse.C.Types.Base.fractionable (Pulse.C.Types.Struct.struct0 tn n fields) ghost_result) ==>
;       Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Struct.struct0 tn n fields) s p == ghost_result ==>
;       (forall (any_result: fields.fd_type field).
;           Pulse.C.Types.Struct.struct_get_field (Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Struct.struct0
;                     tn
;                     n
;                     fields)
;                 s
;                 p)
;             field ==
;           any_result ==>
;           fields.fd_def field /\
;           (forall (pure_result: Pulse.C.Types.Base.typedef (fields.fd_type field)).
;               fields.fd_typedef field == pure_result ==>
;               (forall (any_result: fields.fd_type field).
;                   Pulse.C.Types.Struct.struct_get_field s field == any_result ==>
;                   Pulse.C.Types.Base.fractionable (fields.fd_typedef field)
;                     (Pulse.C.Types.Struct.struct_get_field s field)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Struct.mk_fraction_struct’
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
   ;; def=Pulse.C.Types.Struct.fsti(406,0-417,75); use=Pulse.C.Types.Struct.fsti(406,0-417,75)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 (Pulse.C.Types.Fields.field_t @x1 @x3))
       (HasType
        @x7
        (Prims.squash
         (Pulse.C.Types.Base.fractionable
          (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
          (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)
          @x4))))
      ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Struct.fsti(416,30-416,41)
      (and
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Struct.fsti(416,30-416,41)
       (or
        label_1
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Struct.fsti(416,30-416,41)
        (Valid
         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Struct.fsti(416,30-416,41)
         (Pulse.C.Types.Base.fractionable
          (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
          (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)
          @x4)))
       ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Struct.fsti(416,30-416,41)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))
           ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Struct.fsti(416,30-416,41)
           (implies
            ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Struct.fsti(416,30-416,41)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Struct.fsti(416,30-416,41)
             (FStar.Real.op_Less_Equals_Dot @x5 (BoxReal 1.0)))
            ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Struct.fsti(416,30-416,41)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Struct.fsti(416,30-416,41)
             (Pulse.C.Types.Base.fractionable
              (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
              (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)
              @x8)))
           ;; def=Pulse.C.Types.Struct.fsti(45,3-416,68); use=Pulse.C.Types.Struct.fsti(416,11-416,145)
           (=
            (Pulse.C.Types.Base.mk_fraction
             (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
             (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)
             @x4
             @x5)
            @x8))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(416,11-416,145)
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
              ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Struct.fsti(416,11-416,145)
              (=
               (Pulse.C.Types.Struct.struct_get_field
                @x0
                @x1
                @x2
                @x3
                (Pulse.C.Types.Base.mk_fraction
                 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3)
                 (Pulse.C.Types.Struct.struct0 @x0 @x1 @x2 @x3)
                 @x4
                 @x5)
                @x6)
               @x9))
             ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Struct.fsti(416,98-416,108)
             (and
              ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(416,98-416,108)
              (or
               label_2
               ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(416,98-416,108)
               (BoxBool_proj_0
                (ApplyTT
                 (ApplyTT
                  (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
                  @x3)
                 @x6)))
              ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Struct.fsti(416,98-416,108)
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
                  ;; def=Pulse.C.Types.Base.fsti(38,29-38,31); use=Pulse.C.Types.Struct.fsti(416,11-416,145)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_typedef@tok
                      @x1)
                     @x3)
                    @x6)
                   @x10))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Struct.fsti(416,11-416,145)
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
                     ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Struct.fsti(416,11-416,145)
                     (= (Pulse.C.Types.Struct.struct_get_field @x0 @x1 @x2 @x3 @x4 @x6) @x11))
                    ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Struct.fsti(416,78-416,89)
                    (or
                     label_3
                     ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Struct.fsti(416,78-416,89)
                     (Valid
                      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Struct.fsti(416,78-416,89)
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
                       (Pulse.C.Types.Struct.struct_get_field @x0 @x1 @x2 @x3 @x4 @x6)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Struct.mk_fraction_struct, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)




; Encoding query formula : forall (tn: Type0)
;   (tf: Type0)
;   (n: Prims.string)
;   (fields: Pulse.C.Types.Fields.nonempty_field_description_t tf)
;   (s: Pulse.C.Types.Struct.struct_t0 tn n fields)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (field: s: Prims.string{fields.fd_def s}). fields.fd_def field
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Struct.full_struct’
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
   ;; def=Pulse.C.Types.Struct.fsti(437,0-445,41); use=Pulse.C.Types.Struct.fsti(437,0-445,41)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 Prims.string)
       (HasType @x3 (Pulse.C.Types.Fields.nonempty_field_description_t @x1))
       (HasType @x4 (Pulse.C.Types.Struct.struct_t0 @x0 @x1 @x2 @x3))
       (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Pulse.C.Types.Struct.fsti(444,2-444,112); use=Pulse.C.Types.Struct.fsti(444,2-444,112)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_1a60a361e61885d5042d1e902f40252d @x1 @x3))
         ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(444,66-444,76)
         (or
          label_1
          ;; def=Pulse.C.Types.Fields.fsti(24,67-24,77); use=Pulse.C.Types.Struct.fsti(444,66-444,76)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT
             (ApplyTT Pulse.C.Types.Fields.__proj__Mkfield_description_t__item__fd_def@tok @x1)
             @x3)
            @x6))))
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

; QUERY ID: (Pulse.C.Types.Struct.full_struct, 1)
; STATUS: unsat
