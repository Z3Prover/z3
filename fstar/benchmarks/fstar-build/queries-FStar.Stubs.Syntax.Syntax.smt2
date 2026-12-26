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
(declare-fun FStar.Stubs.Reflection.Types.ident () Term)
(declare-fun FStar.Stubs.Reflection.Types.namedv () Term)
(declare-fun FStar.Stubs.Reflection.Types.term () Term)
(declare-fun FStar.Stubs.Reflection.Types.universe () Term)
; Constructor
(declare-fun FStar.Stubs.Syntax.Syntax.DB (Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Syntax.Syntax.DB_@_0 (Term) Term)
; Projector
(declare-fun FStar.Stubs.Syntax.Syntax.DB_@_1 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Syntax.Syntax.DT (Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Syntax.Syntax.DT_@_0 (Term) Term)
; Projector
(declare-fun FStar.Stubs.Syntax.Syntax.DT_@_1 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Syntax.Syntax.NM (Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Syntax.Syntax.NM_@_0 (Term) Term)
; Projector
(declare-fun FStar.Stubs.Syntax.Syntax.NM_@_1 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Syntax.Syntax.NT (Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Syntax.Syntax.NT_@_0 (Term) Term)
; Projector
(declare-fun FStar.Stubs.Syntax.Syntax.NT_@_1 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Syntax.Syntax.UD (Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Syntax.Syntax.UD_@_0 (Term) Term)
; Projector
(declare-fun FStar.Stubs.Syntax.Syntax.UD_@_1 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Syntax.Syntax.UN (Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Syntax.Syntax.UN_@_0 (Term) Term)
; Projector
(declare-fun FStar.Stubs.Syntax.Syntax.UN_@_1 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Syntax.Syntax.subst_elt () Term)
(declare-fun FStar.Stubs.Syntax.Syntax.uu___is_DB (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.prop () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a60c1955d846f28c14f0dccba675d567 () Term)
; Discriminator definition
(define-fun is-FStar.Stubs.Syntax.Syntax.DB ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 110)
  (=
   __@x0
   (FStar.Stubs.Syntax.Syntax.DB
    (FStar.Stubs.Syntax.Syntax.DB_@_0 __@x0)
    (FStar.Stubs.Syntax.Syntax.DB_@_1 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Syntax.Syntax.DT ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 115)
  (=
   __@x0
   (FStar.Stubs.Syntax.Syntax.DT
    (FStar.Stubs.Syntax.Syntax.DT_@_0 __@x0)
    (FStar.Stubs.Syntax.Syntax.DT_@_1 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Syntax.Syntax.NM ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 120)
  (=
   __@x0
   (FStar.Stubs.Syntax.Syntax.NM
    (FStar.Stubs.Syntax.Syntax.NM_@_0 __@x0)
    (FStar.Stubs.Syntax.Syntax.NM_@_1 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Syntax.Syntax.NT ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 125)
  (=
   __@x0
   (FStar.Stubs.Syntax.Syntax.NT
    (FStar.Stubs.Syntax.Syntax.NT_@_0 __@x0)
    (FStar.Stubs.Syntax.Syntax.NT_@_1 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Syntax.Syntax.UD ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 135)
  (=
   __@x0
   (FStar.Stubs.Syntax.Syntax.UD
    (FStar.Stubs.Syntax.Syntax.UD_@_0 __@x0)
    (FStar.Stubs.Syntax.Syntax.UD_@_1 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Syntax.Syntax.UN ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 130)
  (=
   __@x0
   (FStar.Stubs.Syntax.Syntax.UN
    (FStar.Stubs.Syntax.Syntax.UN_@_0 __@x0)
    (FStar.Stubs.Syntax.Syntax.UN_@_1 __@x0)))))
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
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.ident; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 131 (Term_constr_id FStar.Stubs.Reflection.Types.ident))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.ident))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.namedv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 101 (Term_constr_id FStar.Stubs.Reflection.Types.namedv))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.namedv))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 110 (Term_constr_id FStar.Stubs.Reflection.Types.term))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.term))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 137 (Term_constr_id FStar.Stubs.Reflection.Types.universe))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.universe))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6); use=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 110 (Term_constr_id (FStar.Stubs.Syntax.Syntax.DB @x0 @x1)))
    :pattern ((FStar.Stubs.Syntax.Syntax.DB @x0 @x1))
    :qid constructor_distinct_FStar.Stubs.Syntax.Syntax.DB))
  :named constructor_distinct_FStar.Stubs.Syntax.Syntax.DB))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6); use=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 115 (Term_constr_id (FStar.Stubs.Syntax.Syntax.DT @x0 @x1)))
    :pattern ((FStar.Stubs.Syntax.Syntax.DT @x0 @x1))
    :qid constructor_distinct_FStar.Stubs.Syntax.Syntax.DT))
  :named constructor_distinct_FStar.Stubs.Syntax.Syntax.DT))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6); use=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 120 (Term_constr_id (FStar.Stubs.Syntax.Syntax.NM @x0 @x1)))
    :pattern ((FStar.Stubs.Syntax.Syntax.NM @x0 @x1))
    :qid constructor_distinct_FStar.Stubs.Syntax.Syntax.NM))
  :named constructor_distinct_FStar.Stubs.Syntax.Syntax.NM))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6); use=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 125 (Term_constr_id (FStar.Stubs.Syntax.Syntax.NT @x0 @x1)))
    :pattern ((FStar.Stubs.Syntax.Syntax.NT @x0 @x1))
    :qid constructor_distinct_FStar.Stubs.Syntax.Syntax.NT))
  :named constructor_distinct_FStar.Stubs.Syntax.Syntax.NT))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6); use=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 135 (Term_constr_id (FStar.Stubs.Syntax.Syntax.UD @x0 @x1)))
    :pattern ((FStar.Stubs.Syntax.Syntax.UD @x0 @x1))
    :qid constructor_distinct_FStar.Stubs.Syntax.Syntax.UD))
  :named constructor_distinct_FStar.Stubs.Syntax.Syntax.UD))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6); use=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 130 (Term_constr_id (FStar.Stubs.Syntax.Syntax.UN @x0 @x1)))
    :pattern ((FStar.Stubs.Syntax.Syntax.UN @x0 @x1))
    :qid constructor_distinct_FStar.Stubs.Syntax.Syntax.UN))
  :named constructor_distinct_FStar.Stubs.Syntax.Syntax.UN))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (= 104 (Term_constr_id FStar.Stubs.Syntax.Syntax.subst_elt))
  :named constructor_distinct_FStar.Stubs.Syntax.Syntax.subst_elt))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6); use=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Syntax.Syntax.DB @x1 @x2)
      FStar.Stubs.Syntax.Syntax.subst_elt)
     (and (HasTypeFuel @u0 @x1 Prims.int) (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.namedv)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Syntax.Syntax.DB @x1 @x2)
       FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid data_elim_FStar.Stubs.Syntax.Syntax.DB))
  :named data_elim_FStar.Stubs.Syntax.Syntax.DB))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6); use=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Syntax.Syntax.DT @x1 @x2)
      FStar.Stubs.Syntax.Syntax.subst_elt)
     (and (HasTypeFuel @u0 @x1 Prims.int) (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Syntax.Syntax.DT @x1 @x2)
       FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid data_elim_FStar.Stubs.Syntax.Syntax.DT))
  :named data_elim_FStar.Stubs.Syntax.Syntax.DT))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6); use=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Syntax.Syntax.NM @x1 @x2)
      FStar.Stubs.Syntax.Syntax.subst_elt)
     (and (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.namedv) (HasTypeFuel @u0 @x2 Prims.int)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Syntax.Syntax.NM @x1 @x2)
       FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid data_elim_FStar.Stubs.Syntax.Syntax.NM))
  :named data_elim_FStar.Stubs.Syntax.Syntax.NM))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6); use=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Syntax.Syntax.NT @x1 @x2)
      FStar.Stubs.Syntax.Syntax.subst_elt)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.namedv)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Syntax.Syntax.NT @x1 @x2)
       FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid data_elim_FStar.Stubs.Syntax.Syntax.NT))
  :named data_elim_FStar.Stubs.Syntax.Syntax.NT))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6); use=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Syntax.Syntax.UD @x1 @x2)
      FStar.Stubs.Syntax.Syntax.subst_elt)
     (and (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.ident) (HasTypeFuel @u0 @x2 Prims.int)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Syntax.Syntax.UD @x1 @x2)
       FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid data_elim_FStar.Stubs.Syntax.Syntax.UD))
  :named data_elim_FStar.Stubs.Syntax.Syntax.UD))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6); use=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Syntax.Syntax.UN @x1 @x2)
      FStar.Stubs.Syntax.Syntax.subst_elt)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.universe)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Syntax.Syntax.UN @x1 @x2)
       FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid data_elim_FStar.Stubs.Syntax.Syntax.UN))
  :named data_elim_FStar.Stubs.Syntax.Syntax.UN))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6); use=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x1 Prims.int) (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.namedv))
     (HasTypeFuel @u0 (FStar.Stubs.Syntax.Syntax.DB @x1 @x2) FStar.Stubs.Syntax.Syntax.subst_elt))
    :pattern
     ((HasTypeFuel @u0 (FStar.Stubs.Syntax.Syntax.DB @x1 @x2) FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid data_typing_intro_FStar.Stubs.Syntax.Syntax.DB@tok))
  :named data_typing_intro_FStar.Stubs.Syntax.Syntax.DB@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6); use=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x1 Prims.int) (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.term))
     (HasTypeFuel @u0 (FStar.Stubs.Syntax.Syntax.DT @x1 @x2) FStar.Stubs.Syntax.Syntax.subst_elt))
    :pattern
     ((HasTypeFuel @u0 (FStar.Stubs.Syntax.Syntax.DT @x1 @x2) FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid data_typing_intro_FStar.Stubs.Syntax.Syntax.DT@tok))
  :named data_typing_intro_FStar.Stubs.Syntax.Syntax.DT@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6); use=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.namedv) (HasTypeFuel @u0 @x2 Prims.int))
     (HasTypeFuel @u0 (FStar.Stubs.Syntax.Syntax.NM @x1 @x2) FStar.Stubs.Syntax.Syntax.subst_elt))
    :pattern
     ((HasTypeFuel @u0 (FStar.Stubs.Syntax.Syntax.NM @x1 @x2) FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid data_typing_intro_FStar.Stubs.Syntax.Syntax.NM@tok))
  :named data_typing_intro_FStar.Stubs.Syntax.Syntax.NM@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6); use=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.namedv)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.term))
     (HasTypeFuel @u0 (FStar.Stubs.Syntax.Syntax.NT @x1 @x2) FStar.Stubs.Syntax.Syntax.subst_elt))
    :pattern
     ((HasTypeFuel @u0 (FStar.Stubs.Syntax.Syntax.NT @x1 @x2) FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid data_typing_intro_FStar.Stubs.Syntax.Syntax.NT@tok))
  :named data_typing_intro_FStar.Stubs.Syntax.Syntax.NT@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6); use=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.ident) (HasTypeFuel @u0 @x2 Prims.int))
     (HasTypeFuel @u0 (FStar.Stubs.Syntax.Syntax.UD @x1 @x2) FStar.Stubs.Syntax.Syntax.subst_elt))
    :pattern
     ((HasTypeFuel @u0 (FStar.Stubs.Syntax.Syntax.UD @x1 @x2) FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid data_typing_intro_FStar.Stubs.Syntax.Syntax.UD@tok))
  :named data_typing_intro_FStar.Stubs.Syntax.Syntax.UD@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6); use=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.universe))
     (HasTypeFuel @u0 (FStar.Stubs.Syntax.Syntax.UN @x1 @x2) FStar.Stubs.Syntax.Syntax.subst_elt))
    :pattern
     ((HasTypeFuel @u0 (FStar.Stubs.Syntax.Syntax.UN @x1 @x2) FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid data_typing_intro_FStar.Stubs.Syntax.Syntax.UN@tok))
  :named data_typing_intro_FStar.Stubs.Syntax.Syntax.UN@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.uu___is_DB; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6); use=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.uu___is_DB @x0) (BoxBool (is-FStar.Stubs.Syntax.Syntax.DB @x0)))
    :pattern ((FStar.Stubs.Syntax.Syntax.uu___is_DB @x0))
    :qid disc_equation_FStar.Stubs.Syntax.Syntax.DB))
  :named disc_equation_FStar.Stubs.Syntax.Syntax.DB))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; inversion axiom
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(5,5-5,14); use=FStar.Stubs.Syntax.Syntax.fsti(5,5-5,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Syntax.Syntax.subst_elt)
     (or
      (is-FStar.Stubs.Syntax.Syntax.DB @x1)
      (is-FStar.Stubs.Syntax.Syntax.DT @x1)
      (is-FStar.Stubs.Syntax.Syntax.NM @x1)
      (is-FStar.Stubs.Syntax.Syntax.NT @x1)
      (is-FStar.Stubs.Syntax.Syntax.UN @x1)
      (is-FStar.Stubs.Syntax.Syntax.UD @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid fuel_guarded_inversion_FStar.Stubs.Syntax.Syntax.subst_elt))
  :named fuel_guarded_inversion_FStar.Stubs.Syntax.Syntax.subst_elt))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.ident; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.ident (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.ident))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.namedv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.namedv (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.namedv))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.term (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.term))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.universe))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_a60c1955d846f28c14f0dccba675d567
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__DB__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_a60c1955d846f28c14f0dccba675d567))
   (Valid (Prims.hasEq U_zero FStar.Stubs.Syntax.Syntax.subst_elt)))
  :named haseqTm_refine_a60c1955d846f28c14f0dccba675d567))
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
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (HasType FStar.Stubs.Syntax.Syntax.subst_elt (Tm_type U_zero))
  :named kinding_FStar.Stubs.Syntax.Syntax.subst_elt@tok))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6); use=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.DB_@_0 (FStar.Stubs.Syntax.Syntax.DB @x0 @x1)) @x0)
    :pattern ((FStar.Stubs.Syntax.Syntax.DB @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Syntax.Syntax.DB_@_0))
  :named projection_inverse_FStar.Stubs.Syntax.Syntax.DB_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6); use=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.DB_@_1 (FStar.Stubs.Syntax.Syntax.DB @x0 @x1)) @x1)
    :pattern ((FStar.Stubs.Syntax.Syntax.DB @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Syntax.Syntax.DB_@_1))
  :named projection_inverse_FStar.Stubs.Syntax.Syntax.DB_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6); use=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.DT_@_0 (FStar.Stubs.Syntax.Syntax.DT @x0 @x1)) @x0)
    :pattern ((FStar.Stubs.Syntax.Syntax.DT @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Syntax.Syntax.DT_@_0))
  :named projection_inverse_FStar.Stubs.Syntax.Syntax.DT_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6); use=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.DT_@_1 (FStar.Stubs.Syntax.Syntax.DT @x0 @x1)) @x1)
    :pattern ((FStar.Stubs.Syntax.Syntax.DT @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Syntax.Syntax.DT_@_1))
  :named projection_inverse_FStar.Stubs.Syntax.Syntax.DT_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6); use=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.NM_@_0 (FStar.Stubs.Syntax.Syntax.NM @x0 @x1)) @x0)
    :pattern ((FStar.Stubs.Syntax.Syntax.NM @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Syntax.Syntax.NM_@_0))
  :named projection_inverse_FStar.Stubs.Syntax.Syntax.NM_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6); use=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.NM_@_1 (FStar.Stubs.Syntax.Syntax.NM @x0 @x1)) @x1)
    :pattern ((FStar.Stubs.Syntax.Syntax.NM @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Syntax.Syntax.NM_@_1))
  :named projection_inverse_FStar.Stubs.Syntax.Syntax.NM_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6); use=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.NT_@_0 (FStar.Stubs.Syntax.Syntax.NT @x0 @x1)) @x0)
    :pattern ((FStar.Stubs.Syntax.Syntax.NT @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Syntax.Syntax.NT_@_0))
  :named projection_inverse_FStar.Stubs.Syntax.Syntax.NT_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6); use=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.NT_@_1 (FStar.Stubs.Syntax.Syntax.NT @x0 @x1)) @x1)
    :pattern ((FStar.Stubs.Syntax.Syntax.NT @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Syntax.Syntax.NT_@_1))
  :named projection_inverse_FStar.Stubs.Syntax.Syntax.NT_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6); use=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.UD_@_0 (FStar.Stubs.Syntax.Syntax.UD @x0 @x1)) @x0)
    :pattern ((FStar.Stubs.Syntax.Syntax.UD @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Syntax.Syntax.UD_@_0))
  :named projection_inverse_FStar.Stubs.Syntax.Syntax.UD_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6); use=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.UD_@_1 (FStar.Stubs.Syntax.Syntax.UD @x0 @x1)) @x1)
    :pattern ((FStar.Stubs.Syntax.Syntax.UD @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Syntax.Syntax.UD_@_1))
  :named projection_inverse_FStar.Stubs.Syntax.Syntax.UD_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6); use=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.UN_@_0 (FStar.Stubs.Syntax.Syntax.UN @x0 @x1)) @x0)
    :pattern ((FStar.Stubs.Syntax.Syntax.UN @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Syntax.Syntax.UN_@_0))
  :named projection_inverse_FStar.Stubs.Syntax.Syntax.UN_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6); use=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.UN_@_1 (FStar.Stubs.Syntax.Syntax.UN @x0 @x1)) @x1)
    :pattern ((FStar.Stubs.Syntax.Syntax.UN @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Syntax.Syntax.UN_@_1))
  :named projection_inverse_FStar.Stubs.Syntax.Syntax.UN_@_1))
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
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__DB__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6); use=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_a60c1955d846f28c14f0dccba675d567)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Syntax.Syntax.subst_elt)
      ;; def=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6); use=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6)
      (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_DB @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_a60c1955d846f28c14f0dccba675d567))
    :qid refinement_interpretation_Tm_refine_a60c1955d846f28c14f0dccba675d567))
  :named refinement_interpretation_Tm_refine_a60c1955d846f28c14f0dccba675d567))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__DB__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (HasType Tm_refine_a60c1955d846f28c14f0dccba675d567 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_a60c1955d846f28c14f0dccba675d567))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6); use=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Syntax.Syntax.DB @x1 @x2)
      FStar.Stubs.Syntax.Syntax.subst_elt)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Syntax.Syntax.DB @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Syntax.Syntax.DB @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Syntax.Syntax.DB @x1 @x2)
       FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid subterm_ordering_FStar.Stubs.Syntax.Syntax.DB))
  :named subterm_ordering_FStar.Stubs.Syntax.Syntax.DB))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6); use=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Syntax.Syntax.DT @x1 @x2)
      FStar.Stubs.Syntax.Syntax.subst_elt)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Syntax.Syntax.DT @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Syntax.Syntax.DT @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Syntax.Syntax.DT @x1 @x2)
       FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid subterm_ordering_FStar.Stubs.Syntax.Syntax.DT))
  :named subterm_ordering_FStar.Stubs.Syntax.Syntax.DT))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6); use=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Syntax.Syntax.NM @x1 @x2)
      FStar.Stubs.Syntax.Syntax.subst_elt)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Syntax.Syntax.NM @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Syntax.Syntax.NM @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Syntax.Syntax.NM @x1 @x2)
       FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid subterm_ordering_FStar.Stubs.Syntax.Syntax.NM))
  :named subterm_ordering_FStar.Stubs.Syntax.Syntax.NM))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6); use=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Syntax.Syntax.NT @x1 @x2)
      FStar.Stubs.Syntax.Syntax.subst_elt)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Syntax.Syntax.NT @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Syntax.Syntax.NT @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Syntax.Syntax.NT @x1 @x2)
       FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid subterm_ordering_FStar.Stubs.Syntax.Syntax.NT))
  :named subterm_ordering_FStar.Stubs.Syntax.Syntax.NT))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6); use=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Syntax.Syntax.UD @x1 @x2)
      FStar.Stubs.Syntax.Syntax.subst_elt)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Syntax.Syntax.UD @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Syntax.Syntax.UD @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Syntax.Syntax.UD @x1 @x2)
       FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid subterm_ordering_FStar.Stubs.Syntax.Syntax.UD))
  :named subterm_ordering_FStar.Stubs.Syntax.Syntax.UD))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.subst_elt; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DB; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.DT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NM; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.NT; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UN; Namespace FStar.Stubs.Syntax.Syntax; Name FStar.Stubs.Syntax.Syntax.UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6); use=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Syntax.Syntax.UN @x1 @x2)
      FStar.Stubs.Syntax.Syntax.subst_elt)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Syntax.Syntax.UN @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Syntax.Syntax.UN @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Syntax.Syntax.UN @x1 @x2)
       FStar.Stubs.Syntax.Syntax.subst_elt))
    :qid subterm_ordering_FStar.Stubs.Syntax.Syntax.UN))
  :named subterm_ordering_FStar.Stubs.Syntax.Syntax.UN))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.ident; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.ident (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.ident))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.namedv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.namedv (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.namedv))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.term (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.term))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.universe))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.uu___is_DB; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6); use=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Syntax.Syntax.subst_elt)
     (HasType (FStar.Stubs.Syntax.Syntax.uu___is_DB @x0) Prims.bool))
    :pattern ((FStar.Stubs.Syntax.Syntax.uu___is_DB @x0))
    :qid typing_FStar.Stubs.Syntax.Syntax.uu___is_DB))
  :named typing_FStar.Stubs.Syntax.Syntax.uu___is_DB))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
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
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Stubs.Syntax.Syntax.subst_elt{DB? _}).
;   (* - Could not prove post-condition *) ~(DB? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__DB__item___0’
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
      (and
       (HasType @x0 Tm_refine_a60c1955d846f28c14f0dccba675d567)
       ;; def=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6); use=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6)
       (not
        ;; def=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6); use=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6)
        (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_DB @x0))))
      label_1)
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

; QUERY ID: (FStar.Stubs.Syntax.Syntax.__proj__DB__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Stubs.Syntax.Syntax.subst_elt{DB? _}).
;   (* - Could not prove post-condition *) ~(DB? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__DB__item___1’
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
      (and
       (HasType @x0 Tm_refine_a60c1955d846f28c14f0dccba675d567)
       ;; def=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6); use=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6)
       (not
        ;; def=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6); use=FStar.Stubs.Syntax.Syntax.fsti(6,4-6,6)
        (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_DB @x0))))
      label_1)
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

; QUERY ID: (FStar.Stubs.Syntax.Syntax.__proj__DB__item___1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Stubs.Syntax.Syntax.uu___is_DT (Term) Term)
(declare-fun Tm_refine_ae77d74f5b6921008dc31af9e75a50f5 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.uu___is_DT; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6); use=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.uu___is_DT @x0) (BoxBool (is-FStar.Stubs.Syntax.Syntax.DT @x0)))
    :pattern ((FStar.Stubs.Syntax.Syntax.uu___is_DT @x0))
    :qid disc_equation_FStar.Stubs.Syntax.Syntax.DT))
  :named disc_equation_FStar.Stubs.Syntax.Syntax.DT))
; haseq for Tm_refine_ae77d74f5b6921008dc31af9e75a50f5
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__DT__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_ae77d74f5b6921008dc31af9e75a50f5))
   (Valid (Prims.hasEq U_zero FStar.Stubs.Syntax.Syntax.subst_elt)))
  :named haseqTm_refine_ae77d74f5b6921008dc31af9e75a50f5))
; refinement_interpretation
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__DT__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6); use=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_ae77d74f5b6921008dc31af9e75a50f5)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Syntax.Syntax.subst_elt)
      ;; def=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6); use=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6)
      (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_DT @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_ae77d74f5b6921008dc31af9e75a50f5))
    :qid refinement_interpretation_Tm_refine_ae77d74f5b6921008dc31af9e75a50f5))
  :named refinement_interpretation_Tm_refine_ae77d74f5b6921008dc31af9e75a50f5))
; refinement kinding
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__DT__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (HasType Tm_refine_ae77d74f5b6921008dc31af9e75a50f5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_ae77d74f5b6921008dc31af9e75a50f5))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.uu___is_DT; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6); use=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Syntax.Syntax.subst_elt)
     (HasType (FStar.Stubs.Syntax.Syntax.uu___is_DT @x0) Prims.bool))
    :pattern ((FStar.Stubs.Syntax.Syntax.uu___is_DT @x0))
    :qid typing_FStar.Stubs.Syntax.Syntax.uu___is_DT))
  :named typing_FStar.Stubs.Syntax.Syntax.uu___is_DT))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Stubs.Syntax.Syntax.subst_elt{DT? _}).
;   (* - Could not prove post-condition *) ~(DT? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__DT__item___0’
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
      (and
       (HasType @x0 Tm_refine_ae77d74f5b6921008dc31af9e75a50f5)
       ;; def=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6); use=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6)
       (not
        ;; def=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6); use=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6)
        (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_DT @x0))))
      label_1)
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

; QUERY ID: (FStar.Stubs.Syntax.Syntax.__proj__DT__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Stubs.Syntax.Syntax.subst_elt{DT? _}).
;   (* - Could not prove post-condition *) ~(DT? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__DT__item___1’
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
      (and
       (HasType @x0 Tm_refine_ae77d74f5b6921008dc31af9e75a50f5)
       ;; def=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6); use=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6)
       (not
        ;; def=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6); use=FStar.Stubs.Syntax.Syntax.fsti(7,4-7,6)
        (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_DT @x0))))
      label_1)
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

; QUERY ID: (FStar.Stubs.Syntax.Syntax.__proj__DT__item___1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Stubs.Syntax.Syntax.uu___is_NM (Term) Term)
(declare-fun Tm_refine_0267269f45d6fd12cdc74fb6d004d04b () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.uu___is_NM; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6); use=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.uu___is_NM @x0) (BoxBool (is-FStar.Stubs.Syntax.Syntax.NM @x0)))
    :pattern ((FStar.Stubs.Syntax.Syntax.uu___is_NM @x0))
    :qid disc_equation_FStar.Stubs.Syntax.Syntax.NM))
  :named disc_equation_FStar.Stubs.Syntax.Syntax.NM))
; haseq for Tm_refine_0267269f45d6fd12cdc74fb6d004d04b
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__NM__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0267269f45d6fd12cdc74fb6d004d04b))
   (Valid (Prims.hasEq U_zero FStar.Stubs.Syntax.Syntax.subst_elt)))
  :named haseqTm_refine_0267269f45d6fd12cdc74fb6d004d04b))
; refinement_interpretation
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__NM__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6); use=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0267269f45d6fd12cdc74fb6d004d04b)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Syntax.Syntax.subst_elt)
      ;; def=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6); use=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6)
      (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_NM @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0267269f45d6fd12cdc74fb6d004d04b))
    :qid refinement_interpretation_Tm_refine_0267269f45d6fd12cdc74fb6d004d04b))
  :named refinement_interpretation_Tm_refine_0267269f45d6fd12cdc74fb6d004d04b))
; refinement kinding
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__NM__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (HasType Tm_refine_0267269f45d6fd12cdc74fb6d004d04b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0267269f45d6fd12cdc74fb6d004d04b))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.uu___is_NM; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6); use=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Syntax.Syntax.subst_elt)
     (HasType (FStar.Stubs.Syntax.Syntax.uu___is_NM @x0) Prims.bool))
    :pattern ((FStar.Stubs.Syntax.Syntax.uu___is_NM @x0))
    :qid typing_FStar.Stubs.Syntax.Syntax.uu___is_NM))
  :named typing_FStar.Stubs.Syntax.Syntax.uu___is_NM))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Stubs.Syntax.Syntax.subst_elt{NM? _}).
;   (* - Could not prove post-condition *) ~(NM? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__NM__item___0’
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
      (and
       (HasType @x0 Tm_refine_0267269f45d6fd12cdc74fb6d004d04b)
       ;; def=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6); use=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6)
       (not
        ;; def=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6); use=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6)
        (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_NM @x0))))
      label_1)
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

; QUERY ID: (FStar.Stubs.Syntax.Syntax.__proj__NM__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Stubs.Syntax.Syntax.subst_elt{NM? _}).
;   (* - Could not prove post-condition *) ~(NM? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__NM__item___1’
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
      (and
       (HasType @x0 Tm_refine_0267269f45d6fd12cdc74fb6d004d04b)
       ;; def=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6); use=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6)
       (not
        ;; def=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6); use=FStar.Stubs.Syntax.Syntax.fsti(8,4-8,6)
        (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_NM @x0))))
      label_1)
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

; QUERY ID: (FStar.Stubs.Syntax.Syntax.__proj__NM__item___1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Stubs.Syntax.Syntax.uu___is_NT (Term) Term)
(declare-fun Tm_refine_99c151968ce40534e3fb9a4c963b1a19 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.uu___is_NT; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6); use=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.uu___is_NT @x0) (BoxBool (is-FStar.Stubs.Syntax.Syntax.NT @x0)))
    :pattern ((FStar.Stubs.Syntax.Syntax.uu___is_NT @x0))
    :qid disc_equation_FStar.Stubs.Syntax.Syntax.NT))
  :named disc_equation_FStar.Stubs.Syntax.Syntax.NT))
; haseq for Tm_refine_99c151968ce40534e3fb9a4c963b1a19
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__NT__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_99c151968ce40534e3fb9a4c963b1a19))
   (Valid (Prims.hasEq U_zero FStar.Stubs.Syntax.Syntax.subst_elt)))
  :named haseqTm_refine_99c151968ce40534e3fb9a4c963b1a19))
; refinement_interpretation
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__NT__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6); use=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_99c151968ce40534e3fb9a4c963b1a19)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Syntax.Syntax.subst_elt)
      ;; def=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6); use=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6)
      (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_NT @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_99c151968ce40534e3fb9a4c963b1a19))
    :qid refinement_interpretation_Tm_refine_99c151968ce40534e3fb9a4c963b1a19))
  :named refinement_interpretation_Tm_refine_99c151968ce40534e3fb9a4c963b1a19))
; refinement kinding
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__NT__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (HasType Tm_refine_99c151968ce40534e3fb9a4c963b1a19 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_99c151968ce40534e3fb9a4c963b1a19))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.uu___is_NT; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6); use=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Syntax.Syntax.subst_elt)
     (HasType (FStar.Stubs.Syntax.Syntax.uu___is_NT @x0) Prims.bool))
    :pattern ((FStar.Stubs.Syntax.Syntax.uu___is_NT @x0))
    :qid typing_FStar.Stubs.Syntax.Syntax.uu___is_NT))
  :named typing_FStar.Stubs.Syntax.Syntax.uu___is_NT))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Stubs.Syntax.Syntax.subst_elt{NT? _}).
;   (* - Could not prove post-condition *) ~(NT? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__NT__item___0’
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
      (and
       (HasType @x0 Tm_refine_99c151968ce40534e3fb9a4c963b1a19)
       ;; def=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6); use=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6)
       (not
        ;; def=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6); use=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6)
        (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_NT @x0))))
      label_1)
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

; QUERY ID: (FStar.Stubs.Syntax.Syntax.__proj__NT__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Stubs.Syntax.Syntax.subst_elt{NT? _}).
;   (* - Could not prove post-condition *) ~(NT? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__NT__item___1’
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
      (and
       (HasType @x0 Tm_refine_99c151968ce40534e3fb9a4c963b1a19)
       ;; def=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6); use=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6)
       (not
        ;; def=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6); use=FStar.Stubs.Syntax.Syntax.fsti(9,4-9,6)
        (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_NT @x0))))
      label_1)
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

; QUERY ID: (FStar.Stubs.Syntax.Syntax.__proj__NT__item___1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Stubs.Syntax.Syntax.uu___is_UN (Term) Term)
(declare-fun Tm_refine_7f643c5eb6d5b9ca17fe4c5e0fdbe65e () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.uu___is_UN; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6); use=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.uu___is_UN @x0) (BoxBool (is-FStar.Stubs.Syntax.Syntax.UN @x0)))
    :pattern ((FStar.Stubs.Syntax.Syntax.uu___is_UN @x0))
    :qid disc_equation_FStar.Stubs.Syntax.Syntax.UN))
  :named disc_equation_FStar.Stubs.Syntax.Syntax.UN))
; haseq for Tm_refine_7f643c5eb6d5b9ca17fe4c5e0fdbe65e
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__UN__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_7f643c5eb6d5b9ca17fe4c5e0fdbe65e))
   (Valid (Prims.hasEq U_zero FStar.Stubs.Syntax.Syntax.subst_elt)))
  :named haseqTm_refine_7f643c5eb6d5b9ca17fe4c5e0fdbe65e))
; refinement_interpretation
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__UN__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6); use=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_7f643c5eb6d5b9ca17fe4c5e0fdbe65e)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Syntax.Syntax.subst_elt)
      ;; def=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6); use=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6)
      (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_UN @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_7f643c5eb6d5b9ca17fe4c5e0fdbe65e))
    :qid refinement_interpretation_Tm_refine_7f643c5eb6d5b9ca17fe4c5e0fdbe65e))
  :named refinement_interpretation_Tm_refine_7f643c5eb6d5b9ca17fe4c5e0fdbe65e))
; refinement kinding
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__UN__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (HasType Tm_refine_7f643c5eb6d5b9ca17fe4c5e0fdbe65e (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_7f643c5eb6d5b9ca17fe4c5e0fdbe65e))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.uu___is_UN; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6); use=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Syntax.Syntax.subst_elt)
     (HasType (FStar.Stubs.Syntax.Syntax.uu___is_UN @x0) Prims.bool))
    :pattern ((FStar.Stubs.Syntax.Syntax.uu___is_UN @x0))
    :qid typing_FStar.Stubs.Syntax.Syntax.uu___is_UN))
  :named typing_FStar.Stubs.Syntax.Syntax.uu___is_UN))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Stubs.Syntax.Syntax.subst_elt{UN? _}).
;   (* - Could not prove post-condition *) ~(UN? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__UN__item___0’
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
      (and
       (HasType @x0 Tm_refine_7f643c5eb6d5b9ca17fe4c5e0fdbe65e)
       ;; def=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6); use=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6)
       (not
        ;; def=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6); use=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6)
        (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_UN @x0))))
      label_1)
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

; QUERY ID: (FStar.Stubs.Syntax.Syntax.__proj__UN__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Stubs.Syntax.Syntax.subst_elt{UN? _}).
;   (* - Could not prove post-condition *) ~(UN? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__UN__item___1’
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
      (and
       (HasType @x0 Tm_refine_7f643c5eb6d5b9ca17fe4c5e0fdbe65e)
       ;; def=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6); use=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6)
       (not
        ;; def=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6); use=FStar.Stubs.Syntax.Syntax.fsti(10,4-10,6)
        (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_UN @x0))))
      label_1)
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

; QUERY ID: (FStar.Stubs.Syntax.Syntax.__proj__UN__item___1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Stubs.Syntax.Syntax.uu___is_UD (Term) Term)
(declare-fun Tm_refine_c8eb10759a737b8258f5bbb6f7ed1381 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.uu___is_UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6); use=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Syntax.Syntax.uu___is_UD @x0) (BoxBool (is-FStar.Stubs.Syntax.Syntax.UD @x0)))
    :pattern ((FStar.Stubs.Syntax.Syntax.uu___is_UD @x0))
    :qid disc_equation_FStar.Stubs.Syntax.Syntax.UD))
  :named disc_equation_FStar.Stubs.Syntax.Syntax.UD))
; haseq for Tm_refine_c8eb10759a737b8258f5bbb6f7ed1381
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__UD__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_c8eb10759a737b8258f5bbb6f7ed1381))
   (Valid (Prims.hasEq U_zero FStar.Stubs.Syntax.Syntax.subst_elt)))
  :named haseqTm_refine_c8eb10759a737b8258f5bbb6f7ed1381))
; refinement_interpretation
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__UD__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6); use=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_c8eb10759a737b8258f5bbb6f7ed1381)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Syntax.Syntax.subst_elt)
      ;; def=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6); use=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6)
      (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_UD @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_c8eb10759a737b8258f5bbb6f7ed1381))
    :qid refinement_interpretation_Tm_refine_c8eb10759a737b8258f5bbb6f7ed1381))
  :named refinement_interpretation_Tm_refine_c8eb10759a737b8258f5bbb6f7ed1381))
; refinement kinding
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.__proj__UD__item___0; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (HasType Tm_refine_c8eb10759a737b8258f5bbb6f7ed1381 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_c8eb10759a737b8258f5bbb6f7ed1381))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.uu___is_UD; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! ;; def=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6); use=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Syntax.Syntax.subst_elt)
     (HasType (FStar.Stubs.Syntax.Syntax.uu___is_UD @x0) Prims.bool))
    :pattern ((FStar.Stubs.Syntax.Syntax.uu___is_UD @x0))
    :qid typing_FStar.Stubs.Syntax.Syntax.uu___is_UD))
  :named typing_FStar.Stubs.Syntax.Syntax.uu___is_UD))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Stubs.Syntax.Syntax.subst_elt{UD? _}).
;   (* - Could not prove post-condition *) ~(UD? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__UD__item___0’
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
      (and
       (HasType @x0 Tm_refine_c8eb10759a737b8258f5bbb6f7ed1381)
       ;; def=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6); use=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6)
       (not
        ;; def=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6); use=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6)
        (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_UD @x0))))
      label_1)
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

; QUERY ID: (FStar.Stubs.Syntax.Syntax.__proj__UD__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Stubs.Syntax.Syntax.subst_elt{UD? _}).
;   (* - Could not prove post-condition *) ~(UD? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__UD__item___1’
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
      (and
       (HasType @x0 Tm_refine_c8eb10759a737b8258f5bbb6f7ed1381)
       ;; def=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6); use=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6)
       (not
        ;; def=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6); use=FStar.Stubs.Syntax.Syntax.fsti(11,4-11,6)
        (BoxBool_proj_0 (FStar.Stubs.Syntax.Syntax.uu___is_UD @x0))))
      label_1)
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

; QUERY ID: (FStar.Stubs.Syntax.Syntax.__proj__UD__item___1, 1)
; STATUS: unsat
