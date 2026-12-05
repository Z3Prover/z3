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
(declare-fun Prims.Cons (Universe Term Term Term) Term)
; Projector
(declare-fun Prims.Cons_@0 (Term) Universe)
; Projector
(declare-fun Prims.Cons_@a (Term) Term)
; Projector
(declare-fun Prims.Cons_@hd (Term) Term)
; Projector
(declare-fun Prims.Cons_@tl (Term) Term)
; Constructor
(declare-fun Prims.Nil (Universe Term) Term)
; Projector
(declare-fun Prims.Nil_@0 (Term) Universe)
; Projector
(declare-fun Prims.Nil_@a (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
; Discriminator definition
(define-fun is-Prims.Cons ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 346)
  (=
   __@x0
   (Prims.Cons
    (Prims.Cons_@0 __@x0)
    (Prims.Cons_@a __@x0)
    (Prims.Cons_@hd __@x0)
    (Prims.Cons_@tl __@x0)))))
; Discriminator definition
(define-fun is-Prims.Nil ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 341) (= __@x0 (Prims.Nil (Prims.Nil_@0 __@x0) (Prims.Nil_@a __@x0)))))
; Assumption: Prims.list__uu___haseq
;;; Fact-ids: Name Prims.list__uu___haseq; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (Valid (Prims.hasEq @u0 @x1)))
       (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (Prims.list @u0 @x1)))
      :qid assumption_Prims.list__uu___haseq.1))
    :qid assumption_Prims.list__uu___haseq))
  :named assumption_Prims.list__uu___haseq))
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
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 346 (Term_constr_id (Prims.Cons @u0 @x1 @x2 @x3)))
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid constructor_distinct_Prims.Cons))
  :named constructor_distinct_Prims.Cons))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 341 (Term_constr_id (Prims.Nil @u0 @x1)))
    :pattern ((Prims.Nil @u0 @x1))
    :qid constructor_distinct_Prims.Nil))
  :named constructor_distinct_Prims.Nil))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 334 (Term_constr_id (Prims.list @u0 @x1)))
    :pattern ((Prims.list @u0 @x1))
    :qid constructor_distinct_Prims.list))
  :named constructor_distinct_Prims.list))
; data constructor typing elim
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5))
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x5)
      (HasTypeFuel @u0 @x4 (Prims.list @u1 @x5))))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5)))
    :qid data_elim_Prims.Cons))
  :named data_elim_Prims.Cons))
; data constructor typing elim
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Nil @u1 @x2) (Prims.list @u1 @x3))
     (HasTypeFuel @u0 @x3 (Tm_type @u1)))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Nil @u1 @x2) (Prims.list @u1 @x3)))
    :qid data_elim_Prims.Nil))
  :named data_elim_Prims.Nil))
; data constructor typing intro
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (HasTypeFuel @u0 @x4 (Prims.list @u1 @x2)))
     (HasTypeFuel @u0 (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x2)))
    :qid data_typing_intro_Prims.Cons@tok))
  :named data_typing_intro_Prims.Cons@tok))
; data constructor typing intro
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 (Tm_type @u1))
     (HasTypeFuel @u0 (Prims.Nil @u1 @x2) (Prims.list @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (Prims.Nil @u1 @x2) (Prims.list @u1 @x2)))
    :qid data_typing_intro_Prims.Nil@tok))
  :named data_typing_intro_Prims.Nil@tok))
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Cons @u0 @x1 @x2) (BoxBool (is-Prims.Cons @x2)))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid disc_equation_Prims.Cons))
  :named disc_equation_Prims.Cons))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
; inversion axiom
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (Prims.list @u2 @x3))
     (or
      (and (is-Prims.Nil @x1) (= @u2 (Prims.Nil_@0 @x1)) (= @x3 (Prims.Nil_@a @x1)))
      (and (is-Prims.Cons @x1) (= @u2 (Prims.Cons_@0 @x1)) (= @x3 (Prims.Cons_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (Prims.list @u2 @x3)))
    :qid fuel_guarded_inversion_Prims.list))
  :named fuel_guarded_inversion_Prims.list))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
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
; haseq for Tm_refine_f360832bc8ab26c0c0b0547e2b675640
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1))))
    :qid haseqTm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named haseqTm_refine_f360832bc8ab26c0c0b0547e2b675640))
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (and
   ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (Prims.list@tok @u0)) :pattern ((Prims.list@tok @u0)) :qid kinding_Prims.list@tok))
   ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Prims.list @u0 @x1) (Tm_type @u0)))
     :pattern ((Prims.list @u0 @x1))
     :qid kinding_Prims.list@tok.1)))
  :named kinding_Prims.list@tok))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@0 (Prims.Cons @u0 @x1 @x2 @x3)) @u0)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@0))
  :named projection_inverse_Prims.Cons_@0))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@a (Prims.Cons @u0 @x1 @x2 @x3)) @x1)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@a))
  :named projection_inverse_Prims.Cons_@a))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@hd (Prims.Cons @u0 @x1 @x2 @x3)) @x2)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@hd))
  :named projection_inverse_Prims.Cons_@hd))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@tl (Prims.Cons @u0 @x1 @x2 @x3)) @x3)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@tl))
  :named projection_inverse_Prims.Cons_@tl))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.Nil_@0 (Prims.Nil @u0 @x1)) @u0)
    :pattern ((Prims.Nil @u0 @x1))
    :qid projection_inverse_Prims.Nil_@0))
  :named projection_inverse_Prims.Nil_@0))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.Nil_@a (Prims.Nil @u0 @x1)) @x1)
    :pattern ((Prims.Nil @u0 @x1))
    :qid projection_inverse_Prims.Nil_@a))
  :named projection_inverse_Prims.Nil_@a))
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
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_interpretation_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
; subterm ordering
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5))
     (and
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x3 (Prims.Cons @u1 @x2 @x3 @x4)))
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x4 (Prims.Cons @u1 @x2 @x3 @x4)))))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5)))
    :qid subterm_ordering_Prims.Cons))
  :named subterm_ordering_Prims.Cons))
; name-token correspondence
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (Prims.list@tok @u0) @x1) (Prims.list @u0 @x1))
    :pattern ((ApplyTT (Prims.list@tok @u0) @x1))
    :pattern ((Prims.list @u0 @x1))
    :qid token_correspondence_Prims.list@tok))
  :named token_correspondence_Prims.list@tok))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; free var typing
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (Prims.uu___is_Cons @u0 @x1 @x2) Prims.bool))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid typing_Prims.uu___is_Cons))
  :named typing_Prims.uu___is_Cons))
(push) ;; push{1
; universe local constant
(declare-fun uu___18 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall ('a: Type) (_: l: Prims.list 'a {Cons? l}).
;   (* - Could not prove post-condition *) ~(Cons? _) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let hd’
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
       (HasType @x0 (Tm_type uu___18))
       (HasType @x1 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 uu___18 @x0))
       ;; def=FStar.List.Tot.Base.fst(39,9-40,15); use=FStar.List.Tot.Base.fst(39,9-40,15)
       (not
        ;; def=FStar.List.Tot.Base.fst(39,9-40,15); use=FStar.List.Tot.Base.fst(39,9-40,15)
        (BoxBool_proj_0 (Prims.uu___is_Cons uu___18 @x0 @x1))))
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

; QUERY ID: (FStar.List.Tot.Base.hd, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___20 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall ('a: Type) (_: l: Prims.list 'a {Cons? l}).
;   (* - Could not prove post-condition *) ~(Cons? _) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let tail’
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
       (HasType @x0 (Tm_type uu___20))
       (HasType @x1 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 uu___20 @x0))
       ;; def=FStar.List.Tot.Base.fst(46,11-47,15); use=FStar.List.Tot.Base.fst(46,11-47,15)
       (not
        ;; def=FStar.List.Tot.Base.fst(46,11-47,15); use=FStar.List.Tot.Base.fst(46,11-47,15)
        (BoxBool_proj_0 (Prims.uu___is_Cons uu___20 @x0 @x1))))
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

; QUERY ID: (FStar.List.Tot.Base.tail, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.__proj__Cons__item__tl (Universe Term Term) Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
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
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Nil @u0 @x1 @x2) (BoxBool (is-Prims.Nil @x2)))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid disc_equation_Prims.Nil))
  :named disc_equation_Prims.Nil))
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
; Projector equation
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.Cons_@tl @x2))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid proj_equation_Prims.Cons_@tl))
  :named proj_equation_Prims.Cons_@tl))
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
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid typing_Prims.__proj__Cons__item__tl))
  :named typing_Prims.__proj__Cons__item__tl))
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
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (Prims.uu___is_Nil @u0 @x1 @x2) Prims.bool))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid typing_Prims.uu___is_Nil))
  :named typing_Prims.uu___is_Nil))
(push) ;; push{1
; universe local constant
(declare-fun uu___132 () Universe)
; 'a : Type (Type)
(declare-fun x_ef7073d1787a8105254cadf08d1e737d_1 () Term)
; binder_x_ef7073d1787a8105254cadf08d1e737d_1
;;; Fact-ids: 
(assert
 (! (HasType x_ef7073d1787a8105254cadf08d1e737d_1 (Tm_type uu___132))
  :named binder_x_ef7073d1787a8105254cadf08d1e737d_1))
; uu___0 : l: Prims.list 'a {Cons? l} (l: Prims.list 'a {Cons? l})
(declare-fun x_70dc45855dec3daf0751422841e6b3cd_2 () Term)
(declare-fun Tm_refine_62c10581d0be6c45fbded1cfdf0334c7 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(58,10-58,29); use=FStar.List.Tot.Base.fst(59,8-59,12)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_62c10581d0be6c45fbded1cfdf0334c7 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_62c10581d0be6c45fbded1cfdf0334c7 @u0) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_62c10581d0be6c45fbded1cfdf0334c7))
  :named refinement_kinding_Tm_refine_62c10581d0be6c45fbded1cfdf0334c7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(58,10-58,29); use=FStar.List.Tot.Base.fst(59,8-59,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_62c10581d0be6c45fbded1cfdf0334c7 @u2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 x_ef7073d1787a8105254cadf08d1e737d_1))
      ;; def=FStar.List.Tot.Base.fst(58,21-58,28); use=FStar.List.Tot.Base.fst(59,8-59,12)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u2 x_ef7073d1787a8105254cadf08d1e737d_1 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_62c10581d0be6c45fbded1cfdf0334c7 @u2)))
    :qid refinement_interpretation_Tm_refine_62c10581d0be6c45fbded1cfdf0334c7))
  :named refinement_interpretation_Tm_refine_62c10581d0be6c45fbded1cfdf0334c7))
; haseq for Tm_refine_62c10581d0be6c45fbded1cfdf0334c7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(58,10-58,29); use=FStar.List.Tot.Base.fst(59,8-59,12)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_62c10581d0be6c45fbded1cfdf0334c7 @u0)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 x_ef7073d1787a8105254cadf08d1e737d_1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_62c10581d0be6c45fbded1cfdf0334c7 @u0))))
    :qid haseqTm_refine_62c10581d0be6c45fbded1cfdf0334c7))
  :named haseqTm_refine_62c10581d0be6c45fbded1cfdf0334c7))
; binder_x_70dc45855dec3daf0751422841e6b3cd_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_70dc45855dec3daf0751422841e6b3cd_2
   (Tm_refine_62c10581d0be6c45fbded1cfdf0334c7 uu___132))
  :named binder_x_70dc45855dec3daf0751422841e6b3cd_2))
(declare-fun Tm_refine_a4d4c97445b5864c6f286d4cdc43eec9 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(58,10-61,20); use=FStar.List.Tot.Base.fst(58,10-61,20)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_a4d4c97445b5864c6f286d4cdc43eec9 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_a4d4c97445b5864c6f286d4cdc43eec9 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a4d4c97445b5864c6f286d4cdc43eec9))
  :named refinement_kinding_Tm_refine_a4d4c97445b5864c6f286d4cdc43eec9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(58,10-61,20); use=FStar.List.Tot.Base.fst(58,10-61,20)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a4d4c97445b5864c6f286d4cdc43eec9 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(58,21-58,28); use=FStar.List.Tot.Base.fst(59,8-59,12)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u2 @x3 @x1))
      ;; def=FStar.List.Tot.Base.fst(59,15-61,20); use=FStar.List.Tot.Base.fst(59,15-61,20)
      ;; def=FStar.List.Tot.Base.fst(59,15-61,20); use=FStar.List.Tot.Base.fst(59,15-61,20)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(59,15-61,20); use=FStar.List.Tot.Base.fst(59,15-61,20)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_ef7073d1787a8105254cadf08d1e737d_1)
        @x1
        x_70dc45855dec3daf0751422841e6b3cd_2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a4d4c97445b5864c6f286d4cdc43eec9 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_a4d4c97445b5864c6f286d4cdc43eec9))
  :named refinement_interpretation_Tm_refine_a4d4c97445b5864c6f286d4cdc43eec9))
; haseq for Tm_refine_a4d4c97445b5864c6f286d4cdc43eec9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(58,10-61,20); use=FStar.List.Tot.Base.fst(58,10-61,20)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a4d4c97445b5864c6f286d4cdc43eec9 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_a4d4c97445b5864c6f286d4cdc43eec9 @u0 @x1))))
    :qid haseqTm_refine_a4d4c97445b5864c6f286d4cdc43eec9))
  :named haseqTm_refine_a4d4c97445b5864c6f286d4cdc43eec9))
(declare-fun FStar.List.Tot.Base.last (Universe Term Term) Term)

; l: (l: list 'a {Cons? l}){l << _} -> 'a
(declare-fun Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5 (Universe) Term)
; kinding_Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(58,10-61,20); use=FStar.List.Tot.Base.fst(58,10-61,20)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5))
  :named kinding_Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(58,10-61,20); use=FStar.List.Tot.Base.fst(58,10-61,20)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5))
; interpretation_Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(58,10-61,20); use=FStar.List.Tot.Base.fst(58,10-61,20)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(58,10-61,20); use=FStar.List.Tot.Base.fst(58,10-61,20)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_refine_a4d4c97445b5864c6f286d4cdc43eec9 @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(58,10-61,20); use=FStar.List.Tot.Base.fst(58,10-61,20)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5))
(declare-fun FStar.List.Tot.Base.last@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(59,8-59,12); use=FStar.List.Tot.Base.fst(59,8-59,12)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(59,8-59,12); use=FStar.List.Tot.Base.fst(59,8-59,12)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.List.Tot.Base.last@tok @u0) @x1) @x2)
       (FStar.List.Tot.Base.last @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.List.Tot.Base.last@tok @u0) @x1) @x2))
      :pattern ((FStar.List.Tot.Base.last @u0 @x1 @x2))
      :qid token_correspondence_FStar.List.Tot.Base.last.1))
    :pattern ((FStar.List.Tot.Base.last@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.last))
  :named token_correspondence_FStar.List.Tot.Base.last))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(59,8-59,12); use=FStar.List.Tot.Base.fst(59,8-59,12)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.last@tok @u0) (Tm_arrow_c8912962b8ae4d08a3380ba079f86dd5 @u0))
    :pattern ((FStar.List.Tot.Base.last@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.last))
  :named function_token_typing_FStar.List.Tot.Base.last))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(59,8-59,12); use=FStar.List.Tot.Base.fst(59,8-59,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_a4d4c97445b5864c6f286d4cdc43eec9 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.last @u0 @x1 @x2) @x1))
    :pattern ((FStar.List.Tot.Base.last @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.last))
  :named typing_FStar.List.Tot.Base.last))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post 'a).
;   (forall (x: 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Cons? _ && Nil? _.tl) /\ ~(Cons? _) ==> Prims.l_False) /\
;   (~(Cons? _ && Nil? _.tl) ==>
;     (forall (b: 'a) (b: Prims.list 'a). _ == b :: b ==> Cons? b /\ b << _))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec last’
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
       (HasType @x0 (Prims.pure_post uu___132 x_ef7073d1787a8105254cadf08d1e737d_1))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(59,15-61,20)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(59,15-61,20)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(59,15-61,20)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(59,15-61,20)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(59,15-61,20); use=FStar.List.Tot.Base.fst(59,15-61,20)
        (and
         ;; def=FStar.List.Tot.Base.fst(59,15-61,20); use=FStar.List.Tot.Base.fst(59,15-61,20)
         (not
          ;; def=FStar.List.Tot.Base.fst(59,15-61,20); use=FStar.List.Tot.Base.fst(59,15-61,20)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___132
             x_ef7073d1787a8105254cadf08d1e737d_1
             x_70dc45855dec3daf0751422841e6b3cd_2))
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___132
             x_ef7073d1787a8105254cadf08d1e737d_1
             (Prims.__proj__Cons__item__tl
              uu___132
              x_ef7073d1787a8105254cadf08d1e737d_1
              x_70dc45855dec3daf0751422841e6b3cd_2)))))
         ;; def=FStar.List.Tot.Base.fst(59,15-61,20); use=FStar.List.Tot.Base.fst(59,15-61,20)
         (not
          ;; def=FStar.List.Tot.Base.fst(59,15-61,20); use=FStar.List.Tot.Base.fst(59,15-61,20)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___132
            x_ef7073d1787a8105254cadf08d1e737d_1
            x_70dc45855dec3daf0751422841e6b3cd_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(59,15-61,20)
        (not
         ;; def=FStar.List.Tot.Base.fst(59,15-61,20); use=FStar.List.Tot.Base.fst(59,15-61,20)
         (and
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___132
            x_ef7073d1787a8105254cadf08d1e737d_1
            x_70dc45855dec3daf0751422841e6b3cd_2))
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___132
            x_ef7073d1787a8105254cadf08d1e737d_1
            (Prims.__proj__Cons__item__tl
             uu___132
             x_ef7073d1787a8105254cadf08d1e737d_1
             x_70dc45855dec3daf0751422841e6b3cd_2)))))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(59,15-61,20)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_ef7073d1787a8105254cadf08d1e737d_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(59,15-61,20)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___132 x_ef7073d1787a8105254cadf08d1e737d_1))
               ;; def=FStar.List.Tot.Base.fst(59,15-61,20); use=FStar.List.Tot.Base.fst(59,15-61,20)
               (=
                x_70dc45855dec3daf0751422841e6b3cd_2
                (Prims.Cons uu___132 x_ef7073d1787a8105254cadf08d1e737d_1 @x1 @x2)))
              ;; def=FStar.List.Tot.Base.fst(58,21-61,20); use=FStar.List.Tot.Base.fst(61,18-61,20)
              (and
               ;; def=FStar.List.Tot.Base.fst(58,21-58,28); use=FStar.List.Tot.Base.fst(61,18-61,20)
               (or
                label_2
                ;; def=FStar.List.Tot.Base.fst(58,21-58,28); use=FStar.List.Tot.Base.fst(61,18-61,20)
                (BoxBool_proj_0
                 (Prims.uu___is_Cons uu___132 x_ef7073d1787a8105254cadf08d1e737d_1 @x2)))
               ;; def=FStar.List.Tot.Base.fst(59,15-61,20); use=FStar.List.Tot.Base.fst(61,18-61,20)
               (or
                label_3
                ;; def=FStar.List.Tot.Base.fst(59,15-61,20); use=FStar.List.Tot.Base.fst(61,18-61,20)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(59,15-61,20); use=FStar.List.Tot.Base.fst(61,18-61,20)
                 (Prims.precedes
                  uu___132
                  uu___132
                  (Prims.list uu___132 x_ef7073d1787a8105254cadf08d1e737d_1)
                  (Prims.list uu___132 x_ef7073d1787a8105254cadf08d1e737d_1)
                  @x2
                  x_70dc45855dec3daf0751422841e6b3cd_2)))))
             :qid @query.3)))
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

; QUERY ID: (FStar.List.Tot.Base.last, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___148 () Universe)
; 'a : Type (Type)
(declare-fun x_245301a8fd966cd95a9843a3cacb1fc1_1 () Term)
; binder_x_245301a8fd966cd95a9843a3cacb1fc1_1
;;; Fact-ids: 
(assert
 (! (HasType x_245301a8fd966cd95a9843a3cacb1fc1_1 (Tm_type uu___148))
  :named binder_x_245301a8fd966cd95a9843a3cacb1fc1_1))
; uu___0 : l: Prims.list 'a {Cons? l} (l: Prims.list 'a {Cons? l})
(declare-fun x_cacdda121368d9b1f4627a8d552ab624_2 () Term)
(declare-fun Tm_refine_21fedf68eb8ca45b06c6f2f30d3cedde (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(66,10-66,29); use=FStar.List.Tot.Base.fst(67,8-67,12)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_21fedf68eb8ca45b06c6f2f30d3cedde @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_21fedf68eb8ca45b06c6f2f30d3cedde @u0) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_21fedf68eb8ca45b06c6f2f30d3cedde))
  :named refinement_kinding_Tm_refine_21fedf68eb8ca45b06c6f2f30d3cedde))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(66,10-66,29); use=FStar.List.Tot.Base.fst(67,8-67,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_21fedf68eb8ca45b06c6f2f30d3cedde @u2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 x_245301a8fd966cd95a9843a3cacb1fc1_1))
      ;; def=FStar.List.Tot.Base.fst(66,21-66,28); use=FStar.List.Tot.Base.fst(67,8-67,12)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u2 x_245301a8fd966cd95a9843a3cacb1fc1_1 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_21fedf68eb8ca45b06c6f2f30d3cedde @u2)))
    :qid refinement_interpretation_Tm_refine_21fedf68eb8ca45b06c6f2f30d3cedde))
  :named refinement_interpretation_Tm_refine_21fedf68eb8ca45b06c6f2f30d3cedde))
; haseq for Tm_refine_21fedf68eb8ca45b06c6f2f30d3cedde
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(66,10-66,29); use=FStar.List.Tot.Base.fst(67,8-67,12)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_21fedf68eb8ca45b06c6f2f30d3cedde @u0)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 x_245301a8fd966cd95a9843a3cacb1fc1_1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_21fedf68eb8ca45b06c6f2f30d3cedde @u0))))
    :qid haseqTm_refine_21fedf68eb8ca45b06c6f2f30d3cedde))
  :named haseqTm_refine_21fedf68eb8ca45b06c6f2f30d3cedde))
; binder_x_cacdda121368d9b1f4627a8d552ab624_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_cacdda121368d9b1f4627a8d552ab624_2
   (Tm_refine_21fedf68eb8ca45b06c6f2f30d3cedde uu___148))
  :named binder_x_cacdda121368d9b1f4627a8d552ab624_2))
(declare-fun Tm_refine_f8711cd73ae561fe34a77b488668cde7 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(66,10-69,27); use=FStar.List.Tot.Base.fst(66,10-69,27)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f8711cd73ae561fe34a77b488668cde7 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f8711cd73ae561fe34a77b488668cde7 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f8711cd73ae561fe34a77b488668cde7))
  :named refinement_kinding_Tm_refine_f8711cd73ae561fe34a77b488668cde7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(66,10-69,27); use=FStar.List.Tot.Base.fst(66,10-69,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f8711cd73ae561fe34a77b488668cde7 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(66,21-66,28); use=FStar.List.Tot.Base.fst(67,8-67,12)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u2 @x3 @x1))
      ;; def=FStar.List.Tot.Base.fst(67,15-69,27); use=FStar.List.Tot.Base.fst(67,15-69,27)
      ;; def=FStar.List.Tot.Base.fst(67,15-69,27); use=FStar.List.Tot.Base.fst(67,15-69,27)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(67,15-69,27); use=FStar.List.Tot.Base.fst(67,15-69,27)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_245301a8fd966cd95a9843a3cacb1fc1_1)
        @x1
        x_cacdda121368d9b1f4627a8d552ab624_2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f8711cd73ae561fe34a77b488668cde7 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_f8711cd73ae561fe34a77b488668cde7))
  :named refinement_interpretation_Tm_refine_f8711cd73ae561fe34a77b488668cde7))
; haseq for Tm_refine_f8711cd73ae561fe34a77b488668cde7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(66,10-69,27); use=FStar.List.Tot.Base.fst(66,10-69,27)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f8711cd73ae561fe34a77b488668cde7 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_f8711cd73ae561fe34a77b488668cde7 @u0 @x1))))
    :qid haseqTm_refine_f8711cd73ae561fe34a77b488668cde7))
  :named haseqTm_refine_f8711cd73ae561fe34a77b488668cde7))
(declare-fun FStar.List.Tot.Base.init (Universe Term Term) Term)

; l: (l: list 'a {Cons? l}){l << _} -> list 'a
(declare-fun Tm_arrow_780ab8f5f1edc15acbe0284168bab738 (Universe) Term)
; kinding_Tm_arrow_780ab8f5f1edc15acbe0284168bab738
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(66,10-69,27); use=FStar.List.Tot.Base.fst(66,10-69,27)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_780ab8f5f1edc15acbe0284168bab738 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_780ab8f5f1edc15acbe0284168bab738 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_780ab8f5f1edc15acbe0284168bab738))
  :named kinding_Tm_arrow_780ab8f5f1edc15acbe0284168bab738))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(66,10-69,27); use=FStar.List.Tot.Base.fst(66,10-69,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_780ab8f5f1edc15acbe0284168bab738 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_780ab8f5f1edc15acbe0284168bab738 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_780ab8f5f1edc15acbe0284168bab738))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_780ab8f5f1edc15acbe0284168bab738))
; interpretation_Tm_arrow_780ab8f5f1edc15acbe0284168bab738
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(66,10-69,27); use=FStar.List.Tot.Base.fst(66,10-69,27)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_780ab8f5f1edc15acbe0284168bab738 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(66,10-69,27); use=FStar.List.Tot.Base.fst(66,10-69,27)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_refine_f8711cd73ae561fe34a77b488668cde7 @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (Prims.list @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_780ab8f5f1edc15acbe0284168bab738.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(66,10-69,27); use=FStar.List.Tot.Base.fst(66,10-69,27)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_780ab8f5f1edc15acbe0284168bab738.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_780ab8f5f1edc15acbe0284168bab738 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_780ab8f5f1edc15acbe0284168bab738))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_780ab8f5f1edc15acbe0284168bab738))
(declare-fun FStar.List.Tot.Base.init@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(67,8-67,12); use=FStar.List.Tot.Base.fst(67,8-67,12)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(67,8-67,12); use=FStar.List.Tot.Base.fst(67,8-67,12)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.List.Tot.Base.init@tok @u0) @x1) @x2)
       (FStar.List.Tot.Base.init @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.List.Tot.Base.init@tok @u0) @x1) @x2))
      :pattern ((FStar.List.Tot.Base.init @u0 @x1 @x2))
      :qid token_correspondence_FStar.List.Tot.Base.init.1))
    :pattern ((FStar.List.Tot.Base.init@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.init))
  :named token_correspondence_FStar.List.Tot.Base.init))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(67,8-67,12); use=FStar.List.Tot.Base.fst(67,8-67,12)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.init@tok @u0) (Tm_arrow_780ab8f5f1edc15acbe0284168bab738 @u0))
    :pattern ((FStar.List.Tot.Base.init@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.init))
  :named function_token_typing_FStar.List.Tot.Base.init))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(67,8-67,12); use=FStar.List.Tot.Base.fst(67,8-67,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f8711cd73ae561fe34a77b488668cde7 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.init @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.init @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.init))
  :named typing_FStar.List.Tot.Base.init))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list 'a)).
;   (forall (x: Prims.list 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Cons? _ && Nil? _.tl) /\ ~(Cons? _) ==> Prims.l_False) /\
;   (~(Cons? _ && Nil? _.tl) ==>
;     (forall (b: 'a) (b: Prims.list 'a). _ == b :: b ==> Cons? b /\ b << _))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec init’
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
       (HasType
        @x0
        (Prims.pure_post uu___148 (Prims.list uu___148 x_245301a8fd966cd95a9843a3cacb1fc1_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(67,15-69,27)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(67,15-69,27)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(67,15-69,27)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(67,15-69,27)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(67,15-69,27); use=FStar.List.Tot.Base.fst(67,15-69,27)
        (and
         ;; def=FStar.List.Tot.Base.fst(67,15-69,27); use=FStar.List.Tot.Base.fst(67,15-69,27)
         (not
          ;; def=FStar.List.Tot.Base.fst(67,15-69,27); use=FStar.List.Tot.Base.fst(67,15-69,27)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___148
             x_245301a8fd966cd95a9843a3cacb1fc1_1
             x_cacdda121368d9b1f4627a8d552ab624_2))
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___148
             x_245301a8fd966cd95a9843a3cacb1fc1_1
             (Prims.__proj__Cons__item__tl
              uu___148
              x_245301a8fd966cd95a9843a3cacb1fc1_1
              x_cacdda121368d9b1f4627a8d552ab624_2)))))
         ;; def=FStar.List.Tot.Base.fst(67,15-69,27); use=FStar.List.Tot.Base.fst(67,15-69,27)
         (not
          ;; def=FStar.List.Tot.Base.fst(67,15-69,27); use=FStar.List.Tot.Base.fst(67,15-69,27)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___148
            x_245301a8fd966cd95a9843a3cacb1fc1_1
            x_cacdda121368d9b1f4627a8d552ab624_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(67,15-69,27)
        (not
         ;; def=FStar.List.Tot.Base.fst(67,15-69,27); use=FStar.List.Tot.Base.fst(67,15-69,27)
         (and
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___148
            x_245301a8fd966cd95a9843a3cacb1fc1_1
            x_cacdda121368d9b1f4627a8d552ab624_2))
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___148
            x_245301a8fd966cd95a9843a3cacb1fc1_1
            (Prims.__proj__Cons__item__tl
             uu___148
             x_245301a8fd966cd95a9843a3cacb1fc1_1
             x_cacdda121368d9b1f4627a8d552ab624_2)))))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(67,15-69,27)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_245301a8fd966cd95a9843a3cacb1fc1_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(67,15-69,27)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___148 x_245301a8fd966cd95a9843a3cacb1fc1_1))
               ;; def=FStar.List.Tot.Base.fst(67,15-69,27); use=FStar.List.Tot.Base.fst(67,15-69,27)
               (=
                x_cacdda121368d9b1f4627a8d552ab624_2
                (Prims.Cons uu___148 x_245301a8fd966cd95a9843a3cacb1fc1_1 @x1 @x2)))
              ;; def=FStar.List.Tot.Base.fst(66,21-69,27); use=FStar.List.Tot.Base.fst(69,24-69,26)
              (and
               ;; def=FStar.List.Tot.Base.fst(66,21-66,28); use=FStar.List.Tot.Base.fst(69,24-69,26)
               (or
                label_2
                ;; def=FStar.List.Tot.Base.fst(66,21-66,28); use=FStar.List.Tot.Base.fst(69,24-69,26)
                (BoxBool_proj_0
                 (Prims.uu___is_Cons uu___148 x_245301a8fd966cd95a9843a3cacb1fc1_1 @x2)))
               ;; def=FStar.List.Tot.Base.fst(67,15-69,27); use=FStar.List.Tot.Base.fst(69,24-69,26)
               (or
                label_3
                ;; def=FStar.List.Tot.Base.fst(67,15-69,27); use=FStar.List.Tot.Base.fst(69,24-69,26)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(67,15-69,27); use=FStar.List.Tot.Base.fst(69,24-69,26)
                 (Prims.precedes
                  uu___148
                  uu___148
                  (Prims.list uu___148 x_245301a8fd966cd95a9843a3cacb1fc1_1)
                  (Prims.list uu___148 x_245301a8fd966cd95a9843a3cacb1fc1_1)
                  @x2
                  x_cacdda121368d9b1f4627a8d552ab624_2)))))
             :qid @query.3)))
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

; QUERY ID: (FStar.List.Tot.Base.init, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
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
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; free var typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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
(declare-fun uu___104 () Universe)
; 'a : Type (Type)
(declare-fun x_b0d03e5d3f720faaab9d9d84e45d9bd7_1 () Term)
; binder_x_b0d03e5d3f720faaab9d9d84e45d9bd7_1
;;; Fact-ids: 
(assert
 (! (HasType x_b0d03e5d3f720faaab9d9d84e45d9bd7_1 (Tm_type uu___104))
  :named binder_x_b0d03e5d3f720faaab9d9d84e45d9bd7_1))
; uu___0 : Prims.list 'a (Prims.list 'a)
(declare-fun x_21efd2ef58f2b0459045b3b057ff2cb9_2 () Term)
; binder_x_21efd2ef58f2b0459045b3b057ff2cb9_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_21efd2ef58f2b0459045b3b057ff2cb9_2
   (Prims.list uu___104 x_b0d03e5d3f720faaab9d9d84e45d9bd7_1))
  :named binder_x_21efd2ef58f2b0459045b3b057ff2cb9_2))
(declare-fun Tm_refine_06ef362ff216419f34bc814b853debae (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(74,17-76,26)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_06ef362ff216419f34bc814b853debae @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_06ef362ff216419f34bc814b853debae @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_06ef362ff216419f34bc814b853debae))
  :named refinement_kinding_Tm_refine_06ef362ff216419f34bc814b853debae))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(74,17-76,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_06ef362ff216419f34bc814b853debae @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(74,17-76,26)
      ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(74,17-76,26)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(74,17-76,26)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_b0d03e5d3f720faaab9d9d84e45d9bd7_1)
        @x1
        x_21efd2ef58f2b0459045b3b057ff2cb9_2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_06ef362ff216419f34bc814b853debae @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_06ef362ff216419f34bc814b853debae))
  :named refinement_interpretation_Tm_refine_06ef362ff216419f34bc814b853debae))
; haseq for Tm_refine_06ef362ff216419f34bc814b853debae
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(74,17-76,26)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_06ef362ff216419f34bc814b853debae @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_06ef362ff216419f34bc814b853debae @u0 @x1))))
    :qid haseqTm_refine_06ef362ff216419f34bc814b853debae))
  :named haseqTm_refine_06ef362ff216419f34bc814b853debae))
(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)

; _: _: list 'a {_ << _} -> nat
(declare-fun Tm_arrow_af55667ce3d15eab27d1712bd752d083 (Universe) Term)
; kinding_Tm_arrow_af55667ce3d15eab27d1712bd752d083
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(73,17-76,26); use=FStar.List.Tot.Base.fst(74,8-76,26)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_af55667ce3d15eab27d1712bd752d083 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_af55667ce3d15eab27d1712bd752d083 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_af55667ce3d15eab27d1712bd752d083))
  :named kinding_Tm_arrow_af55667ce3d15eab27d1712bd752d083))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(73,17-76,26); use=FStar.List.Tot.Base.fst(74,8-76,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_af55667ce3d15eab27d1712bd752d083 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_af55667ce3d15eab27d1712bd752d083 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_af55667ce3d15eab27d1712bd752d083))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_af55667ce3d15eab27d1712bd752d083))
; interpretation_Tm_arrow_af55667ce3d15eab27d1712bd752d083
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(73,17-76,26); use=FStar.List.Tot.Base.fst(74,8-76,26)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_af55667ce3d15eab27d1712bd752d083 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(73,17-76,26); use=FStar.List.Tot.Base.fst(74,8-76,26)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_refine_06ef362ff216419f34bc814b853debae @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.nat))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_af55667ce3d15eab27d1712bd752d083.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(73,17-76,26); use=FStar.List.Tot.Base.fst(74,8-76,26)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_af55667ce3d15eab27d1712bd752d083.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_af55667ce3d15eab27d1712bd752d083 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_af55667ce3d15eab27d1712bd752d083))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_af55667ce3d15eab27d1712bd752d083))
(declare-fun FStar.List.Tot.Base.length@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.List.Tot.Base.length@tok @u0) @x1) @x2)
       (FStar.List.Tot.Base.length @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.List.Tot.Base.length@tok @u0) @x1) @x2))
      :pattern ((FStar.List.Tot.Base.length @u0 @x1 @x2))
      :qid token_correspondence_FStar.List.Tot.Base.length.1))
    :pattern ((FStar.List.Tot.Base.length@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.length))
  :named token_correspondence_FStar.List.Tot.Base.length))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.length@tok @u0) (Tm_arrow_af55667ce3d15eab27d1712bd752d083 @u0))
    :pattern ((FStar.List.Tot.Base.length@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.length))
  :named function_token_typing_FStar.List.Tot.Base.length))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_06ef362ff216419f34bc814b853debae @u0 @x1)))
     (HasType (FStar.List.Tot.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.List.Tot.Base.length @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.length))
  :named typing_FStar.List.Tot.Base.length))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.nat).
;   (forall (x: Prims.nat). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? _) /\ ~(Cons? _) ==> Prims.l_False) /\
;   (~(Nil? _) ==>
;     (forall (b: 'a) (b: Prims.list 'a).
;         _ == b :: b ==>
;         b << _ /\
;         (forall (any_result: Prims.list 'a).
;             b == any_result ==>
;             (forall (any_result: Prims.nat).
;                 FStar.List.Tot.Base.length b == any_result ==>
;                 (forall (return_val: Prims.nat).
;                     return_val == FStar.List.Tot.Base.length b ==>
;                     FStar.List.Tot.Base.length b == return_val ==>
;                     (forall (any_result: Prims.int).
;                         1 + FStar.List.Tot.Base.length b == any_result ==>
;                         1 + FStar.List.Tot.Base.length b >= 0))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec length’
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
       (HasType @x0 (Prims.pure_post U_zero Prims.nat))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(74,17-76,26)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(74,17-76,26)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(74,17-76,26)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(74,17-76,26)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(74,17-76,26)
        (and
         ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(74,17-76,26)
         (not
          ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(74,17-76,26)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___104
            x_b0d03e5d3f720faaab9d9d84e45d9bd7_1
            x_21efd2ef58f2b0459045b3b057ff2cb9_2)))
         ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(74,17-76,26)
         (not
          ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(74,17-76,26)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___104
            x_b0d03e5d3f720faaab9d9d84e45d9bd7_1
            x_21efd2ef58f2b0459045b3b057ff2cb9_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(74,17-76,26)
        (not
         ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(74,17-76,26)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___104
           x_b0d03e5d3f720faaab9d9d84e45d9bd7_1
           x_21efd2ef58f2b0459045b3b057ff2cb9_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(74,17-76,26)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_b0d03e5d3f720faaab9d9d84e45d9bd7_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(74,17-76,26)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___104 x_b0d03e5d3f720faaab9d9d84e45d9bd7_1))
               ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(74,17-76,26)
               (=
                x_21efd2ef58f2b0459045b3b057ff2cb9_2
                (Prims.Cons uu___104 x_b0d03e5d3f720faaab9d9d84e45d9bd7_1 @x1 @x2)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(74,17-76,26)
              (and
               ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(76,24-76,26)
               (or
                label_2
                ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(76,24-76,26)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(76,24-76,26)
                 (Prims.precedes
                  uu___104
                  uu___104
                  (Prims.list uu___104 x_b0d03e5d3f720faaab9d9d84e45d9bd7_1)
                  (Prims.list uu___104 x_b0d03e5d3f720faaab9d9d84e45d9bd7_1)
                  @x2
                  x_21efd2ef58f2b0459045b3b057ff2cb9_2)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(74,17-76,26)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list uu___104 x_b0d03e5d3f720faaab9d9d84e45d9bd7_1))
                   ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(74,17-76,26)
                   (= @x2 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(74,17-76,26)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 Prims.nat)
                      ;; def=FStar.List.Tot.Base.fst(73,27-76,26); use=FStar.List.Tot.Base.fst(76,17-76,26)
                      (=
                       (FStar.List.Tot.Base.length uu___104 x_b0d03e5d3f720faaab9d9d84e45d9bd7_1 @x2)
                       @x4))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.List.Tot.Base.fst(74,17-76,26)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.nat)
                         ;; def=Prims.fst(322,26-322,41); use=FStar.List.Tot.Base.fst(74,17-76,26)
                         (=
                          @x5
                          (FStar.List.Tot.Base.length
                           uu___104
                           x_b0d03e5d3f720faaab9d9d84e45d9bd7_1
                           @x2))
                         ;; def=FStar.List.Tot.Base.fst(74,17-76,26); use=FStar.List.Tot.Base.fst(74,17-76,26)
                         (=
                          (FStar.List.Tot.Base.length
                           uu___104
                           x_b0d03e5d3f720faaab9d9d84e45d9bd7_1
                           @x2)
                          @x5))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(74,17-76,26)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.int)
                            ;; def=FStar.List.Tot.Base.fst(73,27-76,26); use=FStar.List.Tot.Base.fst(74,17-76,26)
                            (=
                             (Prims.op_Addition
                              (BoxInt 1)
                              (FStar.List.Tot.Base.length
                               uu___104
                               x_b0d03e5d3f720faaab9d9d84e45d9bd7_1
                               @x2))
                             @x6))
                           ;; def=Prims.fst(642,18-642,24); use=FStar.List.Tot.Base.fst(76,13-76,26)
                           (or
                            label_3
                            ;; def=Prims.fst(642,18-642,24); use=FStar.List.Tot.Base.fst(76,13-76,26)
                            (>=
                             (BoxInt_proj_0
                              (Prims.op_Addition
                               (BoxInt 1)
                               (FStar.List.Tot.Base.length
                                uu___104
                                x_b0d03e5d3f720faaab9d9d84e45d9bd7_1
                                @x2)))
                             (BoxInt_proj_0 (BoxInt 0)))))
                          :qid @query.7)))
                       :qid @query.6)))
                    :qid @query.5)))
                 :qid @query.4))))
             :qid @query.3)))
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

; QUERY ID: (FStar.List.Tot.Base.length, 1)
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
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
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
; Equation for Prims.op_Equals_Equals_Equals
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4)
     (Prims.l_and (Prims.eq2 (U_succ @u0) (Tm_type @u0) @x1 @x2) (Prims.eq2 @u0 @x1 @x3 @x4)))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_Prims.op_Equals_Equals_Equals))
  :named defn_equation_Prims.op_Equals_Equals_Equals))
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for Prims.op_Equals_Equals_Equals
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
     ;; def=Prims.fst(466,49-466,65); use=Prims.fst(466,49-466,65)
     (and
      ;; def=Prims.fst(466,49-466,55); use=Prims.fst(466,49-466,55)
      (= @x1 @x2)
      ;; def=Prims.fst(466,59-466,65); use=Prims.fst(466,59-466,65)
      (= @x3 @x4)))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid equation_Prims.op_Equals_Equals_Equals))
  :named equation_Prims.op_Equals_Equals_Equals))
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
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
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 @x1)
      (HasType @x4 @x2))
     (HasType (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid typing_Prims.op_Equals_Equals_Equals))
  :named typing_Prims.op_Equals_Equals_Equals))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___180 () Universe)
; 'a : Type (Type)
(declare-fun x_aff9c43f4855d1015c5902116f9fe24a_1 () Term)
; binder_x_aff9c43f4855d1015c5902116f9fe24a_1
;;; Fact-ids: 
(assert
 (! (HasType x_aff9c43f4855d1015c5902116f9fe24a_1 (Tm_type uu___180))
  :named binder_x_aff9c43f4855d1015c5902116f9fe24a_1))
; l : Prims.list 'a (Prims.list 'a)
(declare-fun x_b51ff458bfe212fe67a3bf8478ba60fe_2 () Term)
; binder_x_b51ff458bfe212fe67a3bf8478ba60fe_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_b51ff458bfe212fe67a3bf8478ba60fe_2
   (Prims.list uu___180 x_aff9c43f4855d1015c5902116f9fe24a_1))
  :named binder_x_b51ff458bfe212fe67a3bf8478ba60fe_2))
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_3 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_3
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_3 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_3))
(declare-fun Tm_refine_7a1ad08532b1e43396b3eb86e530f000 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(82,12-84,55); use=FStar.List.Tot.Base.fst(82,12-84,55)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7a1ad08532b1e43396b3eb86e530f000 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7a1ad08532b1e43396b3eb86e530f000 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7a1ad08532b1e43396b3eb86e530f000))
  :named refinement_kinding_Tm_refine_7a1ad08532b1e43396b3eb86e530f000))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(82,12-84,55); use=FStar.List.Tot.Base.fst(82,12-84,55)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7a1ad08532b1e43396b3eb86e530f000 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(82,12-84,55); use=FStar.List.Tot.Base.fst(82,12-84,55)
      ;; def=FStar.List.Tot.Base.fst(82,12-84,55); use=FStar.List.Tot.Base.fst(82,12-84,55)
      (or
       ;; def=FStar.List.Tot.Base.fst(82,18-84,55); use=FStar.List.Tot.Base.fst(82,18-84,55)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(82,18-84,55); use=FStar.List.Tot.Base.fst(82,18-84,55)
        (Prims.precedes
         @u2
         @u2
         (Prims.list @u2 @x3)
         (Prims.list @u2 x_aff9c43f4855d1015c5902116f9fe24a_1)
         @x4
         x_b51ff458bfe212fe67a3bf8478ba60fe_2))
       ;; def=FStar.List.Tot.Base.fst(82,12-84,55); use=FStar.List.Tot.Base.fst(82,12-84,55)
       (and
        ;; def=FStar.List.Tot.Base.fst(82,12-82,13); use=FStar.List.Tot.Base.fst(82,12-82,13)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(82,12-82,13); use=FStar.List.Tot.Base.fst(82,12-82,13)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Prims.list @u2 @x3)
          (Prims.list @u2 x_aff9c43f4855d1015c5902116f9fe24a_1)
          @x4
          x_b51ff458bfe212fe67a3bf8478ba60fe_2))
        ;; def=FStar.List.Tot.Base.fst(82,18-84,55); use=FStar.List.Tot.Base.fst(82,18-84,55)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(82,18-84,55); use=FStar.List.Tot.Base.fst(82,18-84,55)
         (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 x_bb4e1c9af0265270f8e7a5f250f730e2_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7a1ad08532b1e43396b3eb86e530f000 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7a1ad08532b1e43396b3eb86e530f000))
  :named refinement_interpretation_Tm_refine_7a1ad08532b1e43396b3eb86e530f000))
; haseq for Tm_refine_7a1ad08532b1e43396b3eb86e530f000
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(82,12-84,55); use=FStar.List.Tot.Base.fst(82,12-84,55)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7a1ad08532b1e43396b3eb86e530f000 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7a1ad08532b1e43396b3eb86e530f000 @u0 @x1 @x2))))
    :qid haseqTm_refine_7a1ad08532b1e43396b3eb86e530f000))
  :named haseqTm_refine_7a1ad08532b1e43396b3eb86e530f000))
(declare-fun FStar.List.Tot.Base.nth (Universe Term Term Term) Term)

; _: list 'a -> _: _: nat{_ << l \/ _ === l /\ _ << n} -> option 'a
(declare-fun Tm_arrow_34438738c0dae90d40430da0b2a1ca0b (Universe) Term)
; kinding_Tm_arrow_34438738c0dae90d40430da0b2a1ca0b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(81,9-84,55); use=FStar.List.Tot.Base.fst(82,8-84,55)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_34438738c0dae90d40430da0b2a1ca0b @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_34438738c0dae90d40430da0b2a1ca0b @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_34438738c0dae90d40430da0b2a1ca0b))
  :named kinding_Tm_arrow_34438738c0dae90d40430da0b2a1ca0b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(81,9-84,55); use=FStar.List.Tot.Base.fst(82,8-84,55)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_34438738c0dae90d40430da0b2a1ca0b @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_34438738c0dae90d40430da0b2a1ca0b @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_34438738c0dae90d40430da0b2a1ca0b))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_34438738c0dae90d40430da0b2a1ca0b))
; interpretation_Tm_arrow_34438738c0dae90d40430da0b2a1ca0b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(81,9-84,55); use=FStar.List.Tot.Base.fst(82,8-84,55)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_34438738c0dae90d40430da0b2a1ca0b @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(81,9-84,55); use=FStar.List.Tot.Base.fst(82,8-84,55)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Prims.list @u1 @x2))
          (HasType @x4 (Tm_refine_7a1ad08532b1e43396b3eb86e530f000 @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (FStar.Pervasives.Native.option @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_34438738c0dae90d40430da0b2a1ca0b.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(81,9-84,55); use=FStar.List.Tot.Base.fst(82,8-84,55)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_34438738c0dae90d40430da0b2a1ca0b.2))
      ;; def=FStar.List.Tot.Base.fst(81,9-84,55); use=FStar.List.Tot.Base.fst(82,8-84,55)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_34438738c0dae90d40430da0b2a1ca0b.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_34438738c0dae90d40430da0b2a1ca0b @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_34438738c0dae90d40430da0b2a1ca0b))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_34438738c0dae90d40430da0b2a1ca0b))
(declare-fun FStar.List.Tot.Base.nth@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(82,8-82,11); use=FStar.List.Tot.Base.fst(82,8-82,11)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(82,8-82,11); use=FStar.List.Tot.Base.fst(82,8-82,11)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.nth@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.nth @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.nth@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.nth @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.nth.1))
    :pattern ((FStar.List.Tot.Base.nth@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.nth))
  :named token_correspondence_FStar.List.Tot.Base.nth))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(82,8-82,11); use=FStar.List.Tot.Base.fst(82,8-82,11)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.nth@tok @u0) (Tm_arrow_34438738c0dae90d40430da0b2a1ca0b @u0))
    :pattern ((FStar.List.Tot.Base.nth@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.nth))
  :named function_token_typing_FStar.List.Tot.Base.nth))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(82,8-82,11); use=FStar.List.Tot.Base.fst(82,8-82,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Tm_refine_7a1ad08532b1e43396b3eb86e530f000 @u0 @x1 @x2)))
     (HasType (FStar.List.Tot.Base.nth @u0 @x1 @x2 @x3) (FStar.Pervasives.Native.option @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.nth @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.nth))
  :named typing_FStar.List.Tot.Base.nth))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.Pervasives.Native.option 'a)).
;   (forall (x: FStar.Pervasives.Native.option 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: 'a) (b: Prims.list 'a).
;         l == b :: b ==>
;         (forall (k: Prims.pure_post (FStar.Pervasives.Native.option 'a)).
;             (forall (x: FStar.Pervasives.Native.option 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;             ~(n = 0 = true) ==>
;             (forall (b: Prims.bool). n = 0 == b ==> n - 1 >= 0 /\ (b << l \/ b === l /\ n - 1 << n))
;         )))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec nth’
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
       (HasType
        @x0
        (Prims.pure_post
         uu___180
         (FStar.Pervasives.Native.option uu___180 x_aff9c43f4855d1015c5902116f9fe24a_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(82,18-84,55)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(82,18-84,55)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(82,18-84,55)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(82,18-84,55)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(82,12-82,13); use=FStar.List.Tot.Base.fst(82,24-82,25)
        (and
         ;; def=FStar.List.Tot.Base.fst(82,12-82,13); use=FStar.List.Tot.Base.fst(82,24-82,25)
         (not
          ;; def=FStar.List.Tot.Base.fst(82,12-82,13); use=FStar.List.Tot.Base.fst(82,24-82,25)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___180
            x_aff9c43f4855d1015c5902116f9fe24a_1
            x_b51ff458bfe212fe67a3bf8478ba60fe_2)))
         ;; def=FStar.List.Tot.Base.fst(82,12-82,13); use=FStar.List.Tot.Base.fst(82,24-82,25)
         (not
          ;; def=FStar.List.Tot.Base.fst(82,12-82,13); use=FStar.List.Tot.Base.fst(82,24-82,25)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___180
            x_aff9c43f4855d1015c5902116f9fe24a_1
            x_b51ff458bfe212fe67a3bf8478ba60fe_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(82,18-84,55)
        (not
         ;; def=FStar.List.Tot.Base.fst(82,12-82,13); use=FStar.List.Tot.Base.fst(82,24-82,25)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___180
           x_aff9c43f4855d1015c5902116f9fe24a_1
           x_b51ff458bfe212fe67a3bf8478ba60fe_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(82,18-84,55)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_aff9c43f4855d1015c5902116f9fe24a_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(82,18-84,55)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___180 x_aff9c43f4855d1015c5902116f9fe24a_1))
               ;; def=FStar.List.Tot.Base.fst(82,12-84,10); use=FStar.List.Tot.Base.fst(82,24-84,10)
               (=
                x_b51ff458bfe212fe67a3bf8478ba60fe_2
                (Prims.Cons uu___180 x_aff9c43f4855d1015c5902116f9fe24a_1 @x1 @x2)))
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Prims.pure_post
                    uu___180
                    (FStar.Pervasives.Native.option uu___180 x_aff9c43f4855d1015c5902116f9fe24a_1)))
                  ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(82,18-84,55)
                  (forall ((@x4 Term))
                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(82,18-84,55)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(82,18-84,55)
                     (ApplyTT @x3 @x4))
                    :pattern ((ApplyTT @x3 @x4))
                    :qid @query.5))
                  ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(82,18-84,55)
                  (not
                   ;; def=FStar.List.Tot.Base.fst(84,17-84,22); use=FStar.List.Tot.Base.fst(84,17-84,22)
                   (=
                    (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_3 (BoxInt 0))
                    (BoxBool true))))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(82,18-84,55)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.bool)
                     ;; def=FStar.List.Tot.Base.fst(84,17-84,55); use=FStar.List.Tot.Base.fst(84,17-84,55)
                     (=
                      (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_3 (BoxInt 0))
                      @x4))
                    ;; def=FStar.List.Tot.Base.fst(82,12-84,55); use=FStar.List.Tot.Base.fst(84,48-84,55)
                    (and
                     ;; def=Prims.fst(642,18-642,24); use=FStar.List.Tot.Base.fst(84,48-84,55)
                     (or
                      label_2
                      ;; def=Prims.fst(642,18-642,24); use=FStar.List.Tot.Base.fst(84,48-84,55)
                      (>=
                       (BoxInt_proj_0
                        (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_3 (BoxInt 1)))
                       (BoxInt_proj_0 (BoxInt 0))))
                     ;; def=FStar.List.Tot.Base.fst(82,12-84,55); use=FStar.List.Tot.Base.fst(84,48-84,55)
                     (or
                      label_3
                      ;; def=FStar.List.Tot.Base.fst(82,18-84,55); use=FStar.List.Tot.Base.fst(84,48-84,55)
                      (Valid
                       ;; def=FStar.List.Tot.Base.fst(82,18-84,55); use=FStar.List.Tot.Base.fst(84,48-84,55)
                       (Prims.precedes
                        uu___180
                        uu___180
                        (Prims.list uu___180 x_aff9c43f4855d1015c5902116f9fe24a_1)
                        (Prims.list uu___180 x_aff9c43f4855d1015c5902116f9fe24a_1)
                        @x2
                        x_b51ff458bfe212fe67a3bf8478ba60fe_2))
                      ;; def=FStar.List.Tot.Base.fst(82,12-84,55); use=FStar.List.Tot.Base.fst(84,48-84,55)
                      (and
                       ;; def=FStar.List.Tot.Base.fst(82,12-82,13); use=FStar.List.Tot.Base.fst(84,48-84,55)
                       (Valid
                        ;; def=FStar.List.Tot.Base.fst(82,12-82,13); use=FStar.List.Tot.Base.fst(84,48-84,55)
                        (Prims.op_Equals_Equals_Equals
                         uu___180
                         (Prims.list uu___180 x_aff9c43f4855d1015c5902116f9fe24a_1)
                         (Prims.list uu___180 x_aff9c43f4855d1015c5902116f9fe24a_1)
                         @x2
                         x_b51ff458bfe212fe67a3bf8478ba60fe_2))
                       ;; def=FStar.List.Tot.Base.fst(82,18-84,55); use=FStar.List.Tot.Base.fst(84,48-84,55)
                       (Valid
                        ;; def=FStar.List.Tot.Base.fst(82,18-84,55); use=FStar.List.Tot.Base.fst(84,48-84,55)
                        (Prims.precedes
                         U_zero
                         U_zero
                         Prims.nat
                         Prims.nat
                         (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_3 (BoxInt 1))
                         x_bb4e1c9af0265270f8e7a5f250f730e2_3))))))
                   :qid @query.6)))
                :qid @query.4)))
             :qid @query.3)))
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

; QUERY ID: (FStar.List.Tot.Base.nth, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.tail (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.tl (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.length @u0 @x1 @x2)
     (FStar.List.Tot.Base.length.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.length @u0 @x1 @x2))
    :qid @fuel_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.length.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.length.fuel_instrumented))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for FStar.List.Tot.Base.tail
;;; Fact-ids: Name FStar.List.Tot.Base.tail; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(46,4-46,8); use=FStar.List.Tot.Base.fst(46,4-46,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.tail @u0 @x1 @x2)
     (let ((@lb3 @x2)) (ite (is-Prims.Cons @lb3) (Prims.Cons_@tl @lb3) Tm_unit)))
    :pattern ((FStar.List.Tot.Base.tail @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.tail))
  :named equation_FStar.List.Tot.Base.tail))
; Equation for FStar.List.Tot.Base.tl
;;; Fact-ids: Name FStar.List.Tot.Base.tl; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(53,4-53,6); use=FStar.List.Tot.Base.fst(53,4-53,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.List.Tot.Base.tl @u0 @x1 @x2) (FStar.List.Tot.Base.tail @u0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.tl @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.tl))
  :named equation_FStar.List.Tot.Base.tl))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.length
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (BoxInt 0)
        (ite
         (is-Prims.Cons @lb4)
         (Prims.op_Addition
          (BoxInt 1)
          (FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb4)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_FStar.List.Tot.Base.length.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.length.fuel_instrumented))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (HasType (FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 @x3) Prims.nat))
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.List.Tot.Base.length @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.length))
  :named typing_FStar.List.Tot.Base.length))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.tail; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(46,4-46,8); use=FStar.List.Tot.Base.fst(46,4-46,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.tail @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.tail @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.tail))
  :named typing_FStar.List.Tot.Base.tail))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.tl; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(53,4-53,6); use=FStar.List.Tot.Base.fst(53,4-53,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.tl @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.tl @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.tl))
  :named typing_FStar.List.Tot.Base.tl))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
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
; universe local constant
(declare-fun uu___164 () Universe)
; a : Type (Type)
(declare-fun x_68f3b3d048174eef1ca27b0f8b4f43bc_1 () Term)
; binder_x_68f3b3d048174eef1ca27b0f8b4f43bc_1
;;; Fact-ids: 
(assert
 (! (HasType x_68f3b3d048174eef1ca27b0f8b4f43bc_1 (Tm_type uu___164))
  :named binder_x_68f3b3d048174eef1ca27b0f8b4f43bc_1))
; l : Prims.list a (Prims.list a)
(declare-fun x_96a1219534c35a96a5e2bb1f69255648_2 () Term)
; binder_x_96a1219534c35a96a5e2bb1f69255648_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_96a1219534c35a96a5e2bb1f69255648_2
   (Prims.list uu___164 x_68f3b3d048174eef1ca27b0f8b4f43bc_1))
  :named binder_x_96a1219534c35a96a5e2bb1f69255648_2))
; i : i: Prims.nat{i < FStar.List.Tot.Base.length l} (i: Prims.nat{i < FStar.List.Tot.Base.length l})
(declare-fun x_62c5ba058bf7af368e49e08536d68224_3 () Term)
(declare-fun Tm_refine_0baafc815a9289f6c4d2995e2d461ae6 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,29-90,50); use=FStar.List.Tot.Base.fst(90,29-90,50)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_0baafc815a9289f6c4d2995e2d461ae6 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0baafc815a9289f6c4d2995e2d461ae6 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0baafc815a9289f6c4d2995e2d461ae6))
  :named refinement_kinding_Tm_refine_0baafc815a9289f6c4d2995e2d461ae6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,29-90,50); use=FStar.List.Tot.Base.fst(90,29-90,50)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0baafc815a9289f6c4d2995e2d461ae6 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(90,36-90,48); use=FStar.List.Tot.Base.fst(90,36-90,48)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.List.Tot.Base.length
         @u2
         x_68f3b3d048174eef1ca27b0f8b4f43bc_1
         x_96a1219534c35a96a5e2bb1f69255648_2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0baafc815a9289f6c4d2995e2d461ae6 @u2)))
    :qid refinement_interpretation_Tm_refine_0baafc815a9289f6c4d2995e2d461ae6))
  :named refinement_interpretation_Tm_refine_0baafc815a9289f6c4d2995e2d461ae6))
; haseq for Tm_refine_0baafc815a9289f6c4d2995e2d461ae6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,29-90,50); use=FStar.List.Tot.Base.fst(90,29-90,50)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0baafc815a9289f6c4d2995e2d461ae6 @u0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0baafc815a9289f6c4d2995e2d461ae6 @u0))))
    :qid haseqTm_refine_0baafc815a9289f6c4d2995e2d461ae6))
  :named haseqTm_refine_0baafc815a9289f6c4d2995e2d461ae6))
; binder_x_62c5ba058bf7af368e49e08536d68224_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_62c5ba058bf7af368e49e08536d68224_3
   (Tm_refine_0baafc815a9289f6c4d2995e2d461ae6 uu___164))
  :named binder_x_62c5ba058bf7af368e49e08536d68224_3))
(declare-fun Tm_refine_4420c5e317e226863cf373a595e49b3f (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-94,24); use=FStar.List.Tot.Base.fst(89,34-94,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4420c5e317e226863cf373a595e49b3f @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4420c5e317e226863cf373a595e49b3f @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4420c5e317e226863cf373a595e49b3f))
  :named refinement_kinding_Tm_refine_4420c5e317e226863cf373a595e49b3f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-94,24); use=FStar.List.Tot.Base.fst(89,34-94,24)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4420c5e317e226863cf373a595e49b3f @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(90,8-90,13)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x3 @x4)))
      ;; def=FStar.List.Tot.Base.fst(91,2-94,24); use=FStar.List.Tot.Base.fst(91,2-94,24)
      ;; def=FStar.List.Tot.Base.fst(91,2-94,24); use=FStar.List.Tot.Base.fst(91,2-94,24)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(91,2-94,24); use=FStar.List.Tot.Base.fst(91,2-94,24)
       (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 x_62c5ba058bf7af368e49e08536d68224_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4420c5e317e226863cf373a595e49b3f @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4420c5e317e226863cf373a595e49b3f))
  :named refinement_interpretation_Tm_refine_4420c5e317e226863cf373a595e49b3f))
; haseq for Tm_refine_4420c5e317e226863cf373a595e49b3f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,34-94,24); use=FStar.List.Tot.Base.fst(89,34-94,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4420c5e317e226863cf373a595e49b3f @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4420c5e317e226863cf373a595e49b3f @u0 @x1 @x2))))
    :qid haseqTm_refine_4420c5e317e226863cf373a595e49b3f))
  :named haseqTm_refine_4420c5e317e226863cf373a595e49b3f))
(declare-fun FStar.List.Tot.Base.index (Universe Term Term Term) Term)

; l: list a -> i: (i: nat{i < length l}){i << i} -> Tot a
(declare-fun Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36 (Universe) Term)
; kinding_Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,12-94,24); use=FStar.List.Tot.Base.fst(89,34-94,24)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36))
  :named kinding_Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,12-94,24); use=FStar.List.Tot.Base.fst(89,34-94,24)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36))
; interpretation_Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(89,12-94,24); use=FStar.List.Tot.Base.fst(89,34-94,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(89,12-94,24); use=FStar.List.Tot.Base.fst(89,34-94,24)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Prims.list @u1 @x2))
          (HasType @x4 (Tm_refine_4420c5e317e226863cf373a595e49b3f @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x2))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(89,12-94,24); use=FStar.List.Tot.Base.fst(89,34-94,24)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36.2))
      ;; def=FStar.List.Tot.Base.fst(89,12-94,24); use=FStar.List.Tot.Base.fst(89,34-94,24)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36))
(declare-fun FStar.List.Tot.Base.index@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,8-90,13); use=FStar.List.Tot.Base.fst(90,8-90,13)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(90,8-90,13); use=FStar.List.Tot.Base.fst(90,8-90,13)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.index@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.index @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.index@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.index @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.index.1))
    :pattern ((FStar.List.Tot.Base.index@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.index))
  :named token_correspondence_FStar.List.Tot.Base.index))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,8-90,13); use=FStar.List.Tot.Base.fst(90,8-90,13)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.index@tok @u0) (Tm_arrow_bb11621b7d99a2a6a5b40dfc99a4bb36 @u0))
    :pattern ((FStar.List.Tot.Base.index@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.index))
  :named function_token_typing_FStar.List.Tot.Base.index))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,8-90,13); use=FStar.List.Tot.Base.fst(90,8-90,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Tm_refine_4420c5e317e226863cf373a595e49b3f @u0 @x1 @x2)))
     (HasType (FStar.List.Tot.Base.index @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.List.Tot.Base.index @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.index))
  :named typing_FStar.List.Tot.Base.index))
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post a).
;   (forall (x: a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (i = 0 == true ==> Cons? l) /\
;   (~(i = 0 = true) ==>
;     (forall (b: Prims.bool).
;         i = 0 == b ==>
;         Cons? l /\
;         (forall (any_result: Prims.list a).
;             l == any_result ==>
;             (forall (any_result: Prims.list a).
;                 FStar.List.Tot.Base.tl l == any_result ==>
;                 i - 1 >= 0 /\ i - 1 < FStar.List.Tot.Base.length (FStar.List.Tot.Base.tl l) /\
;                 i - 1 << i))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec index’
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
       (HasType @x0 (Prims.pure_post uu___164 x_68f3b3d048174eef1ca27b0f8b4f43bc_1))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(91,2-94,24)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(91,2-94,24)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(91,2-94,24)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(355,2-355,39); use=FStar.List.Tot.Base.fst(91,2-94,24)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(91,5-91,10); use=FStar.List.Tot.Base.fst(91,5-91,10)
        (=
         (Prims.op_Equality Prims.int x_62c5ba058bf7af368e49e08536d68224_3 (BoxInt 0))
         (BoxBool true))
        ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.List.Tot.Base.fst(92,7-92,8)
        (or
         label_1
         ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.List.Tot.Base.fst(92,7-92,8)
         (BoxBool_proj_0
          (Prims.uu___is_Cons
           uu___164
           x_68f3b3d048174eef1ca27b0f8b4f43bc_1
           x_96a1219534c35a96a5e2bb1f69255648_2))))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(91,2-94,24)
        (not
         ;; def=FStar.List.Tot.Base.fst(91,5-91,10); use=FStar.List.Tot.Base.fst(91,5-91,10)
         (=
          (Prims.op_Equality Prims.int x_62c5ba058bf7af368e49e08536d68224_3 (BoxInt 0))
          (BoxBool true)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(91,2-94,24)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 Prims.bool)
            ;; def=FStar.List.Tot.Base.fst(91,5-94,24); use=FStar.List.Tot.Base.fst(91,5-94,24)
            (= (Prims.op_Equality Prims.int x_62c5ba058bf7af368e49e08536d68224_3 (BoxInt 0)) @x1))
           ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(91,2-94,24)
           (and
            ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Tot.Base.fst(94,14-94,15)
            (or
             label_2
             ;; def=FStar.List.Tot.Base.fst(52,19-52,26); use=FStar.List.Tot.Base.fst(94,14-94,15)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___164
               x_68f3b3d048174eef1ca27b0f8b4f43bc_1
               x_96a1219534c35a96a5e2bb1f69255648_2)))
            ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(91,2-94,24)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 (Prims.list uu___164 x_68f3b3d048174eef1ca27b0f8b4f43bc_1))
                ;; def=FStar.List.Tot.Base.fst(52,8-90,19); use=FStar.List.Tot.Base.fst(91,2-94,24)
                (= x_96a1219534c35a96a5e2bb1f69255648_2 @x2))
               ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(91,2-94,24)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list uu___164 x_68f3b3d048174eef1ca27b0f8b4f43bc_1))
                   ;; def=FStar.List.Tot.Base.fst(89,22-94,16); use=FStar.List.Tot.Base.fst(91,2-94,24)
                   (=
                    (FStar.List.Tot.Base.tl
                     uu___164
                     x_68f3b3d048174eef1ca27b0f8b4f43bc_1
                     x_96a1219534c35a96a5e2bb1f69255648_2)
                    @x3))
                  ;; def=FStar.List.Tot.Base.fst(89,40-94,24); use=FStar.List.Tot.Base.fst(94,17-94,24)
                  (and
                   ;; def=Prims.fst(642,18-642,24); use=FStar.List.Tot.Base.fst(94,17-94,24)
                   (or
                    label_3
                    ;; def=Prims.fst(642,18-642,24); use=FStar.List.Tot.Base.fst(94,17-94,24)
                    (>=
                     (BoxInt_proj_0
                      (Prims.op_Subtraction x_62c5ba058bf7af368e49e08536d68224_3 (BoxInt 1)))
                     (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(94,17-94,24)
                   (or
                    label_4
                    ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.List.Tot.Base.fst(94,17-94,24)
                    (<
                     (BoxInt_proj_0
                      (Prims.op_Subtraction x_62c5ba058bf7af368e49e08536d68224_3 (BoxInt 1)))
                     (BoxInt_proj_0
                      (FStar.List.Tot.Base.length
                       uu___164
                       x_68f3b3d048174eef1ca27b0f8b4f43bc_1
                       (FStar.List.Tot.Base.tl
                        uu___164
                        x_68f3b3d048174eef1ca27b0f8b4f43bc_1
                        x_96a1219534c35a96a5e2bb1f69255648_2)))))
                   ;; def=FStar.List.Tot.Base.fst(91,2-94,24); use=FStar.List.Tot.Base.fst(94,17-94,24)
                   (or
                    label_5
                    ;; def=FStar.List.Tot.Base.fst(91,2-94,24); use=FStar.List.Tot.Base.fst(94,17-94,24)
                    (Valid
                     ;; def=FStar.List.Tot.Base.fst(91,2-94,24); use=FStar.List.Tot.Base.fst(94,17-94,24)
                     (Prims.precedes
                      U_zero
                      U_zero
                      Prims.nat
                      Prims.nat
                      (Prims.op_Subtraction x_62c5ba058bf7af368e49e08536d68224_3 (BoxInt 1))
                      x_62c5ba058bf7af368e49e08536d68224_3)))))
                 :qid @query.4)))
              :qid @query.3))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.index, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; x : a (a)
(declare-fun x_157b99e815dc43d99415725267e9c452_1 () Term)
; binder_x_157b99e815dc43d99415725267e9c452_1
;;; Fact-ids: 
(assert
 (! (HasType x_157b99e815dc43d99415725267e9c452_1 x_9cd1733a5204f989dbb2f01d5984df93_0)
  :named binder_x_157b99e815dc43d99415725267e9c452_1))
; uu___2 : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_2 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_2
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_2))
(declare-fun Tm_refine_7d4b3951e58f454890032a3530101aa2 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(99,12-102,57); use=FStar.List.Tot.Base.fst(99,12-102,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7d4b3951e58f454890032a3530101aa2))
  :named refinement_kinding_Tm_refine_7d4b3951e58f454890032a3530101aa2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(99,12-102,57); use=FStar.List.Tot.Base.fst(99,12-102,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.List.Tot.Base.fst(99,12-102,57); use=FStar.List.Tot.Base.fst(99,12-102,57)
      ;; def=FStar.List.Tot.Base.fst(99,12-102,57); use=FStar.List.Tot.Base.fst(99,12-102,57)
      (or
       ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(100,21-102,57)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(100,21-102,57)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.List.Tot.Base.fst(99,12-102,57); use=FStar.List.Tot.Base.fst(99,12-102,57)
       (and
        ;; def=FStar.List.Tot.Base.fst(99,12-100,16); use=FStar.List.Tot.Base.fst(99,12-100,16)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(99,12-100,16); use=FStar.List.Tot.Base.fst(99,12-100,16)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.List.Tot.Base.fst(100,17-102,57); use=FStar.List.Tot.Base.fst(100,17-102,57)
        (or
         ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(100,21-102,57)
         (Valid
          ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(100,21-102,57)
          (Prims.precedes
           U_zero
           U_zero
           @x2
           x_9cd1733a5204f989dbb2f01d5984df93_0
           @x3
           x_157b99e815dc43d99415725267e9c452_1))
         ;; def=FStar.List.Tot.Base.fst(100,17-102,57); use=FStar.List.Tot.Base.fst(100,17-102,57)
         (and
          ;; def=FStar.List.Tot.Base.fst(100,17-100,18); use=FStar.List.Tot.Base.fst(100,17-100,18)
          (Valid
           ;; def=FStar.List.Tot.Base.fst(100,17-100,18); use=FStar.List.Tot.Base.fst(100,17-100,18)
           (Prims.op_Equals_Equals_Equals
            U_zero
            @x2
            x_9cd1733a5204f989dbb2f01d5984df93_0
            @x3
            x_157b99e815dc43d99415725267e9c452_1))
          ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(100,21-102,57)
          (Valid
           ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(100,21-102,57)
           (Prims.precedes
            U_zero
            U_zero
            (Prims.list U_zero @x2)
            (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x1
            x_b7e5de572d8603e64ece0cd9fa03750b_2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_7d4b3951e58f454890032a3530101aa2))
  :named refinement_interpretation_Tm_refine_7d4b3951e58f454890032a3530101aa2))
; haseq for Tm_refine_7d4b3951e58f454890032a3530101aa2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(99,12-102,57); use=FStar.List.Tot.Base.fst(99,12-102,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x0 @x1))))
    :qid haseqTm_refine_7d4b3951e58f454890032a3530101aa2))
  :named haseqTm_refine_7d4b3951e58f454890032a3530101aa2))
(declare-fun FStar.List.Tot.Base.count (Term Term Term) Term)

; _: a -> _: _: list a {a << a \/ a === a /\ (_ << x \/ _ === x /\ _ << _)} -> nat
(declare-fun Tm_arrow_e75040d270fd3640d9117e1cc2d18106 () Term)
; kinding_Tm_arrow_e75040d270fd3640d9117e1cc2d18106
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_e75040d270fd3640d9117e1cc2d18106 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_e75040d270fd3640d9117e1cc2d18106))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(99,12-102,57); use=FStar.List.Tot.Base.fst(99,12-102,57)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_e75040d270fd3640d9117e1cc2d18106)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_e75040d270fd3640d9117e1cc2d18106))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_e75040d270fd3640d9117e1cc2d18106))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_e75040d270fd3640d9117e1cc2d18106))
; interpretation_Tm_arrow_e75040d270fd3640d9117e1cc2d18106
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(99,12-102,57); use=FStar.List.Tot.Base.fst(99,12-102,57)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_e75040d270fd3640d9117e1cc2d18106)
     (and
      ;; def=FStar.List.Tot.Base.fst(99,12-102,57); use=FStar.List.Tot.Base.fst(99,12-102,57)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 @x1)
          (HasType @x3 (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) Prims.nat))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e75040d270fd3640d9117e1cc2d18106.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(99,12-102,57); use=FStar.List.Tot.Base.fst(99,12-102,57)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e75040d270fd3640d9117e1cc2d18106.2))
      ;; def=FStar.List.Tot.Base.fst(99,12-102,57); use=FStar.List.Tot.Base.fst(99,12-102,57)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e75040d270fd3640d9117e1cc2d18106.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_e75040d270fd3640d9117e1cc2d18106))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e75040d270fd3640d9117e1cc2d18106))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_e75040d270fd3640d9117e1cc2d18106))
(declare-fun FStar.List.Tot.Base.count@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(100,8-100,13); use=FStar.List.Tot.Base.fst(100,8-100,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.count@tok @x0) @x1) @x2)
     (FStar.List.Tot.Base.count @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.count@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.List.Tot.Base.count))
  :named token_correspondence_FStar.List.Tot.Base.count))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(100,8-100,13); use=FStar.List.Tot.Base.fst(100,8-100,13)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.List.Tot.Base.count@tok Tm_arrow_e75040d270fd3640d9117e1cc2d18106))
     ;; def=FStar.List.Tot.Base.fst(100,8-100,13); use=FStar.List.Tot.Base.fst(100,8-100,13)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.count@tok @x1) @x2) @x3)
        (FStar.List.Tot.Base.count @x1 @x2 @x3))
       :pattern ((FStar.List.Tot.Base.count @x1 @x2 @x3))
       :qid function_token_typing_FStar.List.Tot.Base.count.1)))
    :pattern ((ApplyTT @x0 FStar.List.Tot.Base.count@tok))
    :qid function_token_typing_FStar.List.Tot.Base.count))
  :named function_token_typing_FStar.List.Tot.Base.count))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(100,8-100,13); use=FStar.List.Tot.Base.fst(100,8-100,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x0 @x1)))
     (HasType (FStar.List.Tot.Base.count @x0 @x1 @x2) Prims.nat))
    :pattern ((FStar.List.Tot.Base.count @x0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.count))
  :named typing_FStar.List.Tot.Base.count))
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.nat).
;   (forall (x: Prims.nat). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? _) /\ ~(Cons? _) ==> Prims.l_False) /\
;   (~(Nil? _) ==>
;     (forall (b: a) (b: Prims.list a).
;         _ == b :: b ==>
;         (forall (k: Prims.pure_post Prims.nat).
;             (forall (x: Prims.nat). {:pattern Prims.guard_free (k x)} k x) ==>
;             (x = b == true ==>
;               (a << a \/ (x << x \/ b << _)) /\
;               (forall (any_result: Prims.list a).
;                   b == any_result ==>
;                   (forall (any_result: Prims.nat).
;                       FStar.List.Tot.Base.count x b == any_result ==>
;                       (forall (return_val: Prims.nat).
;                           return_val == FStar.List.Tot.Base.count x b ==>
;                           FStar.List.Tot.Base.count x b == return_val ==>
;                           (forall (any_result: Prims.int).
;                               1 + FStar.List.Tot.Base.count x b == any_result ==>
;                               1 + FStar.List.Tot.Base.count x b >= 0))))) /\
;             (~(x = b = true) ==>
;               (forall (b: Prims.bool). x = b == b ==> a << a \/ (x << x \/ b << _))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec count’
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
       (HasType @x0 (Prims.pure_post U_zero Prims.nat))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(100,21-102,57)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(100,21-102,57)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(100,21-102,57)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(100,21-102,57)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(100,21-102,57)
        (and
         ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(100,21-102,57)
         (not
          ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(100,21-102,57)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_2)))
         ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(100,21-102,57)
         (not
          ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(100,21-102,57)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(100,21-102,57)
        (not
         ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(100,21-102,57)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_b7e5de572d8603e64ece0cd9fa03750b_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(100,21-102,57)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(100,21-102,57)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(100,21-102,57)
               (=
                x_b7e5de572d8603e64ece0cd9fa03750b_2
                (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)))
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.pure_post U_zero Prims.nat))
                  ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(100,21-102,57)
                  (forall ((@x4 Term))
                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(100,21-102,57)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(100,21-102,57)
                     (ApplyTT @x3 @x4))
                    :pattern ((ApplyTT @x3 @x4))
                    :qid @query.5)))
                 ;; def=Prims.fst(355,2-355,39); use=FStar.List.Tot.Base.fst(100,21-102,57)
                 (and
                  (implies
                   ;; def=FStar.List.Tot.Base.fst(102,17-102,21); use=FStar.List.Tot.Base.fst(102,17-102,21)
                   (=
                    (Prims.op_Equality
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_157b99e815dc43d99415725267e9c452_1
                     @x1)
                    (BoxBool true))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(100,21-102,57)
                   (and
                    ;; def=FStar.List.Tot.Base.fst(99,12-102,57); use=FStar.List.Tot.Base.fst(102,39-102,41)
                    (or
                     label_2
                     ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(102,39-102,41)
                     (Valid
                      ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(102,39-102,41)
                      (Prims.precedes
                       (U_succ U_zero)
                       (U_succ U_zero)
                       Prims.eqtype
                       Prims.eqtype
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_9cd1733a5204f989dbb2f01d5984df93_0))
                     ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(102,39-102,41)
                     (Valid
                      ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(102,39-102,41)
                      (Prims.precedes
                       U_zero
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_157b99e815dc43d99415725267e9c452_1
                       x_157b99e815dc43d99415725267e9c452_1))
                     ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(102,39-102,41)
                     (Valid
                      ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(102,39-102,41)
                      (Prims.precedes
                       U_zero
                       U_zero
                       (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                       (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                       @x2
                       x_b7e5de572d8603e64ece0cd9fa03750b_2)))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(100,21-102,57)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                        ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(100,21-102,57)
                        (= @x2 @x4))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(100,21-102,57)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.nat)
                           ;; def=FStar.List.Tot.Base.fst(99,43-102,41); use=FStar.List.Tot.Base.fst(102,31-102,41)
                           (=
                            (FStar.List.Tot.Base.count
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             x_157b99e815dc43d99415725267e9c452_1
                             @x2)
                            @x5))
                          ;; def=Prims.fst(322,2-322,58); use=FStar.List.Tot.Base.fst(100,21-102,57)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.nat)
                              ;; def=Prims.fst(322,26-322,41); use=FStar.List.Tot.Base.fst(100,21-102,57)
                              (=
                               @x6
                               (FStar.List.Tot.Base.count
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                x_157b99e815dc43d99415725267e9c452_1
                                @x2))
                              ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(100,21-102,57)
                              (=
                               (FStar.List.Tot.Base.count
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                x_157b99e815dc43d99415725267e9c452_1
                                @x2)
                               @x6))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(100,21-102,57)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType @x7 Prims.int)
                                 ;; def=FStar.List.Tot.Base.fst(99,43-102,41); use=FStar.List.Tot.Base.fst(100,21-102,57)
                                 (=
                                  (Prims.op_Addition
                                   (BoxInt 1)
                                   (FStar.List.Tot.Base.count
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_157b99e815dc43d99415725267e9c452_1
                                    @x2))
                                  @x7))
                                ;; def=Prims.fst(642,18-642,24); use=FStar.List.Tot.Base.fst(102,27-102,41)
                                (or
                                 label_3
                                 ;; def=Prims.fst(642,18-642,24); use=FStar.List.Tot.Base.fst(102,27-102,41)
                                 (>=
                                  (BoxInt_proj_0
                                   (Prims.op_Addition
                                    (BoxInt 1)
                                    (FStar.List.Tot.Base.count
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_157b99e815dc43d99415725267e9c452_1
                                     @x2)))
                                  (BoxInt_proj_0 (BoxInt 0)))))
                               :qid @query.9)))
                            :qid @query.8)))
                         :qid @query.7)))
                      :qid @query.6))))
                  (implies
                   ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(100,21-102,57)
                   (not
                    ;; def=FStar.List.Tot.Base.fst(102,17-102,21); use=FStar.List.Tot.Base.fst(102,17-102,21)
                    (=
                     (Prims.op_Equality
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_157b99e815dc43d99415725267e9c452_1
                      @x1)
                     (BoxBool true)))
                   ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(100,21-102,57)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.bool)
                       ;; def=FStar.List.Tot.Base.fst(102,17-102,57); use=FStar.List.Tot.Base.fst(102,17-102,57)
                       (=
                        (Prims.op_Equality
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         x_157b99e815dc43d99415725267e9c452_1
                         @x1)
                        @x4))
                      ;; def=FStar.List.Tot.Base.fst(99,12-102,57); use=FStar.List.Tot.Base.fst(102,55-102,57)
                      (or
                       label_4
                       ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(102,55-102,57)
                       (Valid
                        ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(102,55-102,57)
                        (Prims.precedes
                         (U_succ U_zero)
                         (U_succ U_zero)
                         Prims.eqtype
                         Prims.eqtype
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         x_9cd1733a5204f989dbb2f01d5984df93_0))
                       ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(102,55-102,57)
                       (Valid
                        ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(102,55-102,57)
                        (Prims.precedes
                         U_zero
                         U_zero
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         x_157b99e815dc43d99415725267e9c452_1
                         x_157b99e815dc43d99415725267e9c452_1))
                       ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(102,55-102,57)
                       (Valid
                        ;; def=FStar.List.Tot.Base.fst(100,21-102,57); use=FStar.List.Tot.Base.fst(102,55-102,57)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                         (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                         @x2
                         x_b7e5de572d8603e64ece0cd9fa03750b_2))))
                     :qid @query.10)))))
                :qid @query.4)))
             :qid @query.3)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.count, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___155 () Universe)
; 'a : Type (Type)
(declare-fun x_b2e2c356e929c908d4b0dbba3e5b6947_1 () Term)
; binder_x_b2e2c356e929c908d4b0dbba3e5b6947_1
;;; Fact-ids: 
(assert
 (! (HasType x_b2e2c356e929c908d4b0dbba3e5b6947_1 (Tm_type uu___155))
  :named binder_x_b2e2c356e929c908d4b0dbba3e5b6947_1))
; l : Prims.list 'a (Prims.list 'a)
(declare-fun x_71de46776693a05680ee891e2bbd0581_2 () Term)
; binder_x_71de46776693a05680ee891e2bbd0581_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_71de46776693a05680ee891e2bbd0581_2
   (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1))
  :named binder_x_71de46776693a05680ee891e2bbd0581_2))
; acc : Prims.list 'a (Prims.list 'a)
(declare-fun x_71de46776693a05680ee891e2bbd0581_3 () Term)
; binder_x_71de46776693a05680ee891e2bbd0581_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_71de46776693a05680ee891e2bbd0581_3
   (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1))
  :named binder_x_71de46776693a05680ee891e2bbd0581_3))
(declare-fun Tm_refine_4605620a3e24770a99d9b732346d928a (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(108,16-110,36); use=FStar.List.Tot.Base.fst(108,16-110,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4605620a3e24770a99d9b732346d928a @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_4605620a3e24770a99d9b732346d928a @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4605620a3e24770a99d9b732346d928a))
  :named refinement_kinding_Tm_refine_4605620a3e24770a99d9b732346d928a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(108,16-110,36); use=FStar.List.Tot.Base.fst(108,16-110,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4605620a3e24770a99d9b732346d928a @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(108,16-110,36); use=FStar.List.Tot.Base.fst(108,16-110,36)
      ;; def=FStar.List.Tot.Base.fst(108,16-110,36); use=FStar.List.Tot.Base.fst(108,16-110,36)
      (or
       ;; def=FStar.List.Tot.Base.fst(108,24-110,36); use=FStar.List.Tot.Base.fst(108,24-110,36)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(108,24-110,36); use=FStar.List.Tot.Base.fst(108,24-110,36)
        (Prims.precedes
         @u2
         @u2
         (Prims.list @u2 @x3)
         (Prims.list @u2 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
         @x4
         x_71de46776693a05680ee891e2bbd0581_2))
       ;; def=FStar.List.Tot.Base.fst(108,16-110,36); use=FStar.List.Tot.Base.fst(108,16-110,36)
       (and
        ;; def=FStar.List.Tot.Base.fst(108,16-108,17); use=FStar.List.Tot.Base.fst(108,16-108,17)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(108,16-108,17); use=FStar.List.Tot.Base.fst(108,16-108,17)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Prims.list @u2 @x3)
          (Prims.list @u2 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
          @x4
          x_71de46776693a05680ee891e2bbd0581_2))
        ;; def=FStar.List.Tot.Base.fst(108,24-110,36); use=FStar.List.Tot.Base.fst(108,24-110,36)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(108,24-110,36); use=FStar.List.Tot.Base.fst(108,24-110,36)
         (Prims.precedes
          @u2
          @u2
          (Prims.list @u2 @x3)
          (Prims.list @u2 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
          @x1
          x_71de46776693a05680ee891e2bbd0581_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4605620a3e24770a99d9b732346d928a @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4605620a3e24770a99d9b732346d928a))
  :named refinement_interpretation_Tm_refine_4605620a3e24770a99d9b732346d928a))
; haseq for Tm_refine_4605620a3e24770a99d9b732346d928a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(108,16-110,36); use=FStar.List.Tot.Base.fst(108,16-110,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_4605620a3e24770a99d9b732346d928a @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_4605620a3e24770a99d9b732346d928a @u0 @x1 @x2))))
    :qid haseqTm_refine_4605620a3e24770a99d9b732346d928a))
  :named haseqTm_refine_4605620a3e24770a99d9b732346d928a))
(declare-fun FStar.List.Tot.Base.rev_acc (Universe Term Term Term) Term)

; _: list 'a -> _: _: list 'a {_ << l \/ _ === l /\ _ << acc} -> list 'a
(declare-fun Tm_arrow_10e578b21a937b2316b6e8ab75d4646c (Universe) Term)
; kinding_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(107,13-110,36); use=FStar.List.Tot.Base.fst(108,8-110,36)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_10e578b21a937b2316b6e8ab75d4646c @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_10e578b21a937b2316b6e8ab75d4646c @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c))
  :named kinding_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(107,13-110,36); use=FStar.List.Tot.Base.fst(108,8-110,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_10e578b21a937b2316b6e8ab75d4646c @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_10e578b21a937b2316b6e8ab75d4646c @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c))
; interpretation_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(107,13-110,36); use=FStar.List.Tot.Base.fst(108,8-110,36)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_10e578b21a937b2316b6e8ab75d4646c @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(107,13-110,36); use=FStar.List.Tot.Base.fst(108,8-110,36)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Prims.list @u1 @x2))
          (HasType @x4 (Tm_refine_4605620a3e24770a99d9b732346d928a @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) (Prims.list @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(107,13-110,36); use=FStar.List.Tot.Base.fst(108,8-110,36)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c.2))
      ;; def=FStar.List.Tot.Base.fst(107,13-110,36); use=FStar.List.Tot.Base.fst(108,8-110,36)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_10e578b21a937b2316b6e8ab75d4646c @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c))
(declare-fun FStar.List.Tot.Base.rev_acc@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(108,8-108,15); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(108,8-108,15); use=FStar.List.Tot.Base.fst(108,8-108,15)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.rev_acc@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.rev_acc @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.rev_acc@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.rev_acc @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.rev_acc.1))
    :pattern ((FStar.List.Tot.Base.rev_acc@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.rev_acc))
  :named token_correspondence_FStar.List.Tot.Base.rev_acc))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(108,8-108,15); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.rev_acc@tok @u0) (Tm_arrow_10e578b21a937b2316b6e8ab75d4646c @u0))
    :pattern ((FStar.List.Tot.Base.rev_acc@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.rev_acc))
  :named function_token_typing_FStar.List.Tot.Base.rev_acc))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(108,8-108,15); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Tm_refine_4605620a3e24770a99d9b732346d928a @u0 @x1 @x2)))
     (HasType (FStar.List.Tot.Base.rev_acc @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.rev_acc @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.rev_acc))
  :named typing_FStar.List.Tot.Base.rev_acc))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list 'a)).
;   (forall (x: Prims.list 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: 'a) (b: Prims.list 'a). l == b :: b ==> b << l \/ b === l /\ b :: acc << acc))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec rev_acc’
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
       (HasType
        @x0
        (Prims.pure_post uu___155 (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(108,24-110,36)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(108,24-110,36)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(108,24-110,36)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(108,24-110,36)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(108,16-108,17); use=FStar.List.Tot.Base.fst(108,30-108,31)
        (and
         ;; def=FStar.List.Tot.Base.fst(108,16-108,17); use=FStar.List.Tot.Base.fst(108,30-108,31)
         (not
          ;; def=FStar.List.Tot.Base.fst(108,16-108,17); use=FStar.List.Tot.Base.fst(108,30-108,31)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___155
            x_b2e2c356e929c908d4b0dbba3e5b6947_1
            x_71de46776693a05680ee891e2bbd0581_2)))
         ;; def=FStar.List.Tot.Base.fst(108,16-108,17); use=FStar.List.Tot.Base.fst(108,30-108,31)
         (not
          ;; def=FStar.List.Tot.Base.fst(108,16-108,17); use=FStar.List.Tot.Base.fst(108,30-108,31)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___155
            x_b2e2c356e929c908d4b0dbba3e5b6947_1
            x_71de46776693a05680ee891e2bbd0581_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(108,24-110,36)
        (not
         ;; def=FStar.List.Tot.Base.fst(108,16-108,17); use=FStar.List.Tot.Base.fst(108,30-108,31)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___155
           x_b2e2c356e929c908d4b0dbba3e5b6947_1
           x_71de46776693a05680ee891e2bbd0581_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(108,24-110,36)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(108,24-110,36)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1))
               ;; def=FStar.List.Tot.Base.fst(108,16-110,12); use=FStar.List.Tot.Base.fst(108,30-110,12)
               (=
                x_71de46776693a05680ee891e2bbd0581_2
                (Prims.Cons uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1 @x1 @x2)))
              ;; def=FStar.List.Tot.Base.fst(108,16-110,36); use=FStar.List.Tot.Base.fst(110,27-110,36)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(108,24-110,36); use=FStar.List.Tot.Base.fst(110,27-110,36)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(108,24-110,36); use=FStar.List.Tot.Base.fst(110,27-110,36)
                (Prims.precedes
                 uu___155
                 uu___155
                 (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
                 (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
                 @x2
                 x_71de46776693a05680ee891e2bbd0581_2))
               ;; def=FStar.List.Tot.Base.fst(108,16-110,36); use=FStar.List.Tot.Base.fst(110,27-110,36)
               (and
                ;; def=FStar.List.Tot.Base.fst(108,16-108,17); use=FStar.List.Tot.Base.fst(110,27-110,36)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(108,16-108,17); use=FStar.List.Tot.Base.fst(110,27-110,36)
                 (Prims.op_Equals_Equals_Equals
                  uu___155
                  (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
                  (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
                  @x2
                  x_71de46776693a05680ee891e2bbd0581_2))
                ;; def=FStar.List.Tot.Base.fst(108,24-110,36); use=FStar.List.Tot.Base.fst(110,27-110,36)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(108,24-110,36); use=FStar.List.Tot.Base.fst(110,27-110,36)
                 (Prims.precedes
                  uu___155
                  uu___155
                  (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
                  (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
                  (Prims.Cons
                   uu___155
                   x_b2e2c356e929c908d4b0dbba3e5b6947_1
                   @x1
                   x_71de46776693a05680ee891e2bbd0581_3)
                  x_71de46776693a05680ee891e2bbd0581_3)))))
             :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.rev_acc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___155 () Universe)
; 'a : Type (Type)
(declare-fun x_b2e2c356e929c908d4b0dbba3e5b6947_1 () Term)
; binder_x_b2e2c356e929c908d4b0dbba3e5b6947_1
;;; Fact-ids: 
(assert
 (! (HasType x_b2e2c356e929c908d4b0dbba3e5b6947_1 (Tm_type uu___155))
  :named binder_x_b2e2c356e929c908d4b0dbba3e5b6947_1))
; x : Prims.list 'a (Prims.list 'a)
(declare-fun x_71de46776693a05680ee891e2bbd0581_2 () Term)
; binder_x_71de46776693a05680ee891e2bbd0581_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_71de46776693a05680ee891e2bbd0581_2
   (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1))
  :named binder_x_71de46776693a05680ee891e2bbd0581_2))
; y : Prims.list 'a (Prims.list 'a)
(declare-fun x_71de46776693a05680ee891e2bbd0581_3 () Term)
; binder_x_71de46776693a05680ee891e2bbd0581_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_71de46776693a05680ee891e2bbd0581_3
   (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1))
  :named binder_x_71de46776693a05680ee891e2bbd0581_3))
(declare-fun Tm_refine_4605620a3e24770a99d9b732346d928a (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,15-121,27); use=FStar.List.Tot.Base.fst(119,15-121,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4605620a3e24770a99d9b732346d928a @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_4605620a3e24770a99d9b732346d928a @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4605620a3e24770a99d9b732346d928a))
  :named refinement_kinding_Tm_refine_4605620a3e24770a99d9b732346d928a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,15-121,27); use=FStar.List.Tot.Base.fst(119,15-121,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4605620a3e24770a99d9b732346d928a @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(119,15-121,27); use=FStar.List.Tot.Base.fst(119,15-121,27)
      ;; def=FStar.List.Tot.Base.fst(119,15-121,27); use=FStar.List.Tot.Base.fst(119,15-121,27)
      (or
       ;; def=FStar.List.Tot.Base.fst(119,21-121,27); use=FStar.List.Tot.Base.fst(119,21-121,27)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(119,21-121,27); use=FStar.List.Tot.Base.fst(119,21-121,27)
        (Prims.precedes
         @u2
         @u2
         (Prims.list @u2 @x3)
         (Prims.list @u2 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
         @x4
         x_71de46776693a05680ee891e2bbd0581_2))
       ;; def=FStar.List.Tot.Base.fst(119,15-121,27); use=FStar.List.Tot.Base.fst(119,15-121,27)
       (and
        ;; def=FStar.List.Tot.Base.fst(119,15-119,16); use=FStar.List.Tot.Base.fst(119,15-119,16)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(119,15-119,16); use=FStar.List.Tot.Base.fst(119,15-119,16)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Prims.list @u2 @x3)
          (Prims.list @u2 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
          @x4
          x_71de46776693a05680ee891e2bbd0581_2))
        ;; def=FStar.List.Tot.Base.fst(119,21-121,27); use=FStar.List.Tot.Base.fst(119,21-121,27)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(119,21-121,27); use=FStar.List.Tot.Base.fst(119,21-121,27)
         (Prims.precedes
          @u2
          @u2
          (Prims.list @u2 @x3)
          (Prims.list @u2 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
          @x1
          x_71de46776693a05680ee891e2bbd0581_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4605620a3e24770a99d9b732346d928a @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4605620a3e24770a99d9b732346d928a))
  :named refinement_interpretation_Tm_refine_4605620a3e24770a99d9b732346d928a))
; haseq for Tm_refine_4605620a3e24770a99d9b732346d928a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,15-121,27); use=FStar.List.Tot.Base.fst(119,15-121,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_4605620a3e24770a99d9b732346d928a @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_4605620a3e24770a99d9b732346d928a @u0 @x1 @x2))))
    :qid haseqTm_refine_4605620a3e24770a99d9b732346d928a))
  :named haseqTm_refine_4605620a3e24770a99d9b732346d928a))
(declare-fun FStar.List.Tot.Base.append (Universe Term Term Term) Term)

; _: list 'a -> _: _: list 'a {_ << x \/ _ === x /\ _ << y} -> list 'a
(declare-fun Tm_arrow_10e578b21a937b2316b6e8ab75d4646c (Universe) Term)
; kinding_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(118,12-121,27); use=FStar.List.Tot.Base.fst(119,8-121,27)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_10e578b21a937b2316b6e8ab75d4646c @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_10e578b21a937b2316b6e8ab75d4646c @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c))
  :named kinding_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(118,12-121,27); use=FStar.List.Tot.Base.fst(119,8-121,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_10e578b21a937b2316b6e8ab75d4646c @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_10e578b21a937b2316b6e8ab75d4646c @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c))
; interpretation_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(118,12-121,27); use=FStar.List.Tot.Base.fst(119,8-121,27)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_10e578b21a937b2316b6e8ab75d4646c @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(118,12-121,27); use=FStar.List.Tot.Base.fst(119,8-121,27)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Prims.list @u1 @x2))
          (HasType @x4 (Tm_refine_4605620a3e24770a99d9b732346d928a @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) (Prims.list @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(118,12-121,27); use=FStar.List.Tot.Base.fst(119,8-121,27)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c.2))
      ;; def=FStar.List.Tot.Base.fst(118,12-121,27); use=FStar.List.Tot.Base.fst(119,8-121,27)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_10e578b21a937b2316b6e8ab75d4646c @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_10e578b21a937b2316b6e8ab75d4646c))
(declare-fun FStar.List.Tot.Base.append@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.append@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.append@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.append.1))
    :pattern ((FStar.List.Tot.Base.append@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.append))
  :named token_correspondence_FStar.List.Tot.Base.append))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.append@tok @u0) (Tm_arrow_10e578b21a937b2316b6e8ab75d4646c @u0))
    :pattern ((FStar.List.Tot.Base.append@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.append))
  :named function_token_typing_FStar.List.Tot.Base.append))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Tm_refine_4605620a3e24770a99d9b732346d928a @u0 @x1 @x2)))
     (HasType (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.append))
  :named typing_FStar.List.Tot.Base.append))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list 'a)).
;   (forall (x: Prims.list 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? x) /\ ~(Cons? x) ==> Prims.l_False) /\
;   (~(Nil? x) ==> (forall (b: 'a) (b: Prims.list 'a). x == b :: b ==> b << x \/ b === x /\ y << y))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec append’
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
       (HasType
        @x0
        (Prims.pure_post uu___155 (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(119,21-121,27)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(119,21-121,27)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(119,21-121,27)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(119,21-121,27)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(119,15-119,16); use=FStar.List.Tot.Base.fst(119,27-119,28)
        (and
         ;; def=FStar.List.Tot.Base.fst(119,15-119,16); use=FStar.List.Tot.Base.fst(119,27-119,28)
         (not
          ;; def=FStar.List.Tot.Base.fst(119,15-119,16); use=FStar.List.Tot.Base.fst(119,27-119,28)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___155
            x_b2e2c356e929c908d4b0dbba3e5b6947_1
            x_71de46776693a05680ee891e2bbd0581_2)))
         ;; def=FStar.List.Tot.Base.fst(119,15-119,16); use=FStar.List.Tot.Base.fst(119,27-119,28)
         (not
          ;; def=FStar.List.Tot.Base.fst(119,15-119,16); use=FStar.List.Tot.Base.fst(119,27-119,28)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___155
            x_b2e2c356e929c908d4b0dbba3e5b6947_1
            x_71de46776693a05680ee891e2bbd0581_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(119,21-121,27)
        (not
         ;; def=FStar.List.Tot.Base.fst(119,15-119,16); use=FStar.List.Tot.Base.fst(119,27-119,28)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___155
           x_b2e2c356e929c908d4b0dbba3e5b6947_1
           x_71de46776693a05680ee891e2bbd0581_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(119,21-121,27)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(119,21-121,27)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1))
               ;; def=FStar.List.Tot.Base.fst(119,15-121,9); use=FStar.List.Tot.Base.fst(119,27-121,9)
               (=
                x_71de46776693a05680ee891e2bbd0581_2
                (Prims.Cons uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1 @x1 @x2)))
              ;; def=FStar.List.Tot.Base.fst(119,15-121,27); use=FStar.List.Tot.Base.fst(121,26-121,27)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(119,21-121,27); use=FStar.List.Tot.Base.fst(121,26-121,27)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(119,21-121,27); use=FStar.List.Tot.Base.fst(121,26-121,27)
                (Prims.precedes
                 uu___155
                 uu___155
                 (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
                 (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
                 @x2
                 x_71de46776693a05680ee891e2bbd0581_2))
               ;; def=FStar.List.Tot.Base.fst(119,15-121,27); use=FStar.List.Tot.Base.fst(121,26-121,27)
               (and
                ;; def=FStar.List.Tot.Base.fst(119,15-119,16); use=FStar.List.Tot.Base.fst(121,26-121,27)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(119,15-119,16); use=FStar.List.Tot.Base.fst(121,26-121,27)
                 (Prims.op_Equals_Equals_Equals
                  uu___155
                  (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
                  (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
                  @x2
                  x_71de46776693a05680ee891e2bbd0581_2))
                ;; def=FStar.List.Tot.Base.fst(119,21-121,27); use=FStar.List.Tot.Base.fst(121,26-121,27)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(119,21-121,27); use=FStar.List.Tot.Base.fst(121,26-121,27)
                 (Prims.precedes
                  uu___155
                  uu___155
                  (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
                  (Prims.list uu___155 x_b2e2c356e929c908d4b0dbba3e5b6947_1)
                  x_71de46776693a05680ee891e2bbd0581_3
                  x_71de46776693a05680ee891e2bbd0581_3)))))
             :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.append, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___118 () Universe)
; 'a : Type (Type)
(declare-fun x_f57dff11963dddd9879e90386e710fa5_1 () Term)
; binder_x_f57dff11963dddd9879e90386e710fa5_1
;;; Fact-ids: 
(assert
 (! (HasType x_f57dff11963dddd9879e90386e710fa5_1 (Tm_type uu___118))
  :named binder_x_f57dff11963dddd9879e90386e710fa5_1))
; l : Prims.list (Prims.list 'a) (Prims.list (Prims.list 'a))
(declare-fun x_58b2721f59377798e1b40a019b44e030_2 () Term)
; binder_x_58b2721f59377798e1b40a019b44e030_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_58b2721f59377798e1b40a019b44e030_2
   (Prims.list uu___118 (Prims.list uu___118 x_f57dff11963dddd9879e90386e710fa5_1)))
  :named binder_x_58b2721f59377798e1b40a019b44e030_2))
(declare-fun Tm_refine_789569b31f6afc42e54157d70c803453 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(143,20-145,38); use=FStar.List.Tot.Base.fst(143,20-145,38)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_789569b31f6afc42e54157d70c803453 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_789569b31f6afc42e54157d70c803453 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_789569b31f6afc42e54157d70c803453))
  :named refinement_kinding_Tm_refine_789569b31f6afc42e54157d70c803453))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(143,20-145,38); use=FStar.List.Tot.Base.fst(143,20-145,38)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_789569b31f6afc42e54157d70c803453 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 (Prims.list @u2 @x3)))
      ;; def=FStar.List.Tot.Base.fst(143,20-145,38); use=FStar.List.Tot.Base.fst(143,20-145,38)
      ;; def=FStar.List.Tot.Base.fst(143,20-145,38); use=FStar.List.Tot.Base.fst(143,20-145,38)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(143,20-145,38); use=FStar.List.Tot.Base.fst(143,20-145,38)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 (Prims.list @u2 @x3))
        (Prims.list @u2 (Prims.list @u2 x_f57dff11963dddd9879e90386e710fa5_1))
        @x1
        x_58b2721f59377798e1b40a019b44e030_2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_789569b31f6afc42e54157d70c803453 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_789569b31f6afc42e54157d70c803453))
  :named refinement_interpretation_Tm_refine_789569b31f6afc42e54157d70c803453))
; haseq for Tm_refine_789569b31f6afc42e54157d70c803453
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(143,20-145,38); use=FStar.List.Tot.Base.fst(143,20-145,38)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_789569b31f6afc42e54157d70c803453 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 (Prims.list @u0 @x1)))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_789569b31f6afc42e54157d70c803453 @u0 @x1))))
    :qid haseqTm_refine_789569b31f6afc42e54157d70c803453))
  :named haseqTm_refine_789569b31f6afc42e54157d70c803453))
(declare-fun FStar.List.Tot.Base.flatten (Universe Term Term) Term)

; _: _: list (list 'a) {_ << l} -> list 'a
(declare-fun Tm_arrow_84b3c1bae8a473778c6a590c8f73550b (Universe) Term)
; kinding_Tm_arrow_84b3c1bae8a473778c6a590c8f73550b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(142,35-145,38); use=FStar.List.Tot.Base.fst(143,8-145,38)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_84b3c1bae8a473778c6a590c8f73550b @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_84b3c1bae8a473778c6a590c8f73550b @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_84b3c1bae8a473778c6a590c8f73550b))
  :named kinding_Tm_arrow_84b3c1bae8a473778c6a590c8f73550b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(142,35-145,38); use=FStar.List.Tot.Base.fst(143,8-145,38)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_84b3c1bae8a473778c6a590c8f73550b @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_84b3c1bae8a473778c6a590c8f73550b @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_84b3c1bae8a473778c6a590c8f73550b))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_84b3c1bae8a473778c6a590c8f73550b))
; interpretation_Tm_arrow_84b3c1bae8a473778c6a590c8f73550b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(142,35-145,38); use=FStar.List.Tot.Base.fst(143,8-145,38)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_84b3c1bae8a473778c6a590c8f73550b @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(142,35-145,38); use=FStar.List.Tot.Base.fst(143,8-145,38)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_refine_789569b31f6afc42e54157d70c803453 @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (Prims.list @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_84b3c1bae8a473778c6a590c8f73550b.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(142,35-145,38); use=FStar.List.Tot.Base.fst(143,8-145,38)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_84b3c1bae8a473778c6a590c8f73550b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_84b3c1bae8a473778c6a590c8f73550b @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_84b3c1bae8a473778c6a590c8f73550b))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_84b3c1bae8a473778c6a590c8f73550b))
(declare-fun FStar.List.Tot.Base.flatten@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(143,8-143,15); use=FStar.List.Tot.Base.fst(143,8-143,15)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(143,8-143,15); use=FStar.List.Tot.Base.fst(143,8-143,15)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.List.Tot.Base.flatten@tok @u0) @x1) @x2)
       (FStar.List.Tot.Base.flatten @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.List.Tot.Base.flatten@tok @u0) @x1) @x2))
      :pattern ((FStar.List.Tot.Base.flatten @u0 @x1 @x2))
      :qid token_correspondence_FStar.List.Tot.Base.flatten.1))
    :pattern ((FStar.List.Tot.Base.flatten@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.flatten))
  :named token_correspondence_FStar.List.Tot.Base.flatten))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(143,8-143,15); use=FStar.List.Tot.Base.fst(143,8-143,15)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.flatten@tok @u0) (Tm_arrow_84b3c1bae8a473778c6a590c8f73550b @u0))
    :pattern ((FStar.List.Tot.Base.flatten@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.flatten))
  :named function_token_typing_FStar.List.Tot.Base.flatten))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(143,8-143,15); use=FStar.List.Tot.Base.fst(143,8-143,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_789569b31f6afc42e54157d70c803453 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.flatten @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.flatten @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.flatten))
  :named typing_FStar.List.Tot.Base.flatten))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list 'a)).
;   (forall (x: Prims.list 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==> (forall (b: Prims.list 'a) (b: Prims.list (Prims.list 'a)). l == b :: b ==> b << l)
;   )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec flatten’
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
       (HasType
        @x0
        (Prims.pure_post uu___118 (Prims.list uu___118 x_f57dff11963dddd9879e90386e710fa5_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(143,20-145,38)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(143,20-145,38)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(143,20-145,38)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(143,20-145,38)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(143,16-143,17); use=FStar.List.Tot.Base.fst(143,26-143,27)
        (and
         ;; def=FStar.List.Tot.Base.fst(143,16-143,17); use=FStar.List.Tot.Base.fst(143,26-143,27)
         (not
          ;; def=FStar.List.Tot.Base.fst(143,16-143,17); use=FStar.List.Tot.Base.fst(143,26-143,27)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___118
            (Prims.list uu___118 x_f57dff11963dddd9879e90386e710fa5_1)
            x_58b2721f59377798e1b40a019b44e030_2)))
         ;; def=FStar.List.Tot.Base.fst(143,16-143,17); use=FStar.List.Tot.Base.fst(143,26-143,27)
         (not
          ;; def=FStar.List.Tot.Base.fst(143,16-143,17); use=FStar.List.Tot.Base.fst(143,26-143,27)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___118
            (Prims.list uu___118 x_f57dff11963dddd9879e90386e710fa5_1)
            x_58b2721f59377798e1b40a019b44e030_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(143,20-145,38)
        (not
         ;; def=FStar.List.Tot.Base.fst(143,16-143,17); use=FStar.List.Tot.Base.fst(143,26-143,27)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___118
           (Prims.list uu___118 x_f57dff11963dddd9879e90386e710fa5_1)
           x_58b2721f59377798e1b40a019b44e030_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(143,20-145,38)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (Prims.list uu___118 x_f57dff11963dddd9879e90386e710fa5_1))
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(143,20-145,38)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType
                @x2
                (Prims.list uu___118 (Prims.list uu___118 x_f57dff11963dddd9879e90386e710fa5_1)))
               ;; def=FStar.List.Tot.Base.fst(143,16-145,12); use=FStar.List.Tot.Base.fst(143,26-145,12)
               (=
                x_58b2721f59377798e1b40a019b44e030_2
                (Prims.Cons
                 uu___118
                 (Prims.list uu___118 x_f57dff11963dddd9879e90386e710fa5_1)
                 @x1
                 @x2)))
              ;; def=FStar.List.Tot.Base.fst(143,20-145,38); use=FStar.List.Tot.Base.fst(145,35-145,37)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(143,20-145,38); use=FStar.List.Tot.Base.fst(145,35-145,37)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(143,20-145,38); use=FStar.List.Tot.Base.fst(145,35-145,37)
                (Prims.precedes
                 uu___118
                 uu___118
                 (Prims.list uu___118 (Prims.list uu___118 x_f57dff11963dddd9879e90386e710fa5_1))
                 (Prims.list uu___118 (Prims.list uu___118 x_f57dff11963dddd9879e90386e710fa5_1))
                 @x2
                 x_58b2721f59377798e1b40a019b44e030_2))))
             :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.flatten, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___153 () Universe)
; universe local constant
(declare-fun uu___152 () Universe)
; 'a : Type (Type)
(declare-fun x_1cba9383f4de5e001addf053ad56b9ed_2 () Term)
; binder_x_1cba9383f4de5e001addf053ad56b9ed_2
;;; Fact-ids: 
(assert
 (! (HasType x_1cba9383f4de5e001addf053ad56b9ed_2 (Tm_type uu___153))
  :named binder_x_1cba9383f4de5e001addf053ad56b9ed_2))
; 'b : Type (Type)
(declare-fun x_cba4eb04cb97f5244850b67ce0f70089_3 () Term)
; binder_x_cba4eb04cb97f5244850b67ce0f70089_3
;;; Fact-ids: 
(assert
 (! (HasType x_cba4eb04cb97f5244850b67ce0f70089_3 (Tm_type uu___152))
  :named binder_x_cba4eb04cb97f5244850b67ce0f70089_3))
; f : _: 'a -> 'b (_: 'a -> 'b)
(declare-fun x_bc80e1d82cbabe2db9471d673e993db6_4 () Term)
; _: 'a -> 'b
(declare-fun Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b (Universe Universe) Term)
; kinding_Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,12-151,13); use=FStar.List.Tot.Base.fst(151,12-151,13)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b @u0 @u1) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b @u0 @u1) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b))
  :named kinding_Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,12-151,13); use=FStar.List.Tot.Base.fst(151,12-151,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b))
; interpretation_Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,12-151,13); use=FStar.List.Tot.Base.fst(151,12-151,13)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(151,12-151,13); use=FStar.List.Tot.Base.fst(151,12-151,13)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_1cba9383f4de5e001addf053ad56b9ed_2)
         (HasType (ApplyTT @x0 @x3) x_cba4eb04cb97f5244850b67ce0f70089_3))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b))
; binder_x_bc80e1d82cbabe2db9471d673e993db6_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_bc80e1d82cbabe2db9471d673e993db6_4
   (Tm_arrow_fd244ecacbe6991e7f805bfae7f4312b uu___153 uu___152))
  :named binder_x_bc80e1d82cbabe2db9471d673e993db6_4))
; x : Prims.list 'a (Prims.list 'a)
(declare-fun x_7e67a856a5695675fb4d266c78db97c3_5 () Term)
; binder_x_7e67a856a5695675fb4d266c78db97c3_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_7e67a856a5695675fb4d266c78db97c3_5
   (Prims.list uu___153 x_1cba9383f4de5e001addf053ad56b9ed_2))
  :named binder_x_7e67a856a5695675fb4d266c78db97c3_5))
; _: 'a -> 'b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
; kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(150,32-150,50); use=FStar.List.Tot.Base.fst(150,10-150,22)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(150,32-150,50); use=FStar.List.Tot.Base.fst(150,10-150,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u4 @u5)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(150,32-150,50); use=FStar.List.Tot.Base.fst(150,10-150,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(150,32-150,50); use=FStar.List.Tot.Base.fst(150,10-150,22)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
(declare-fun Tm_refine_c732f09b37e44e1ac31684a9d875f59e (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,18-153,26); use=FStar.List.Tot.Base.fst(151,18-153,26)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_c732f09b37e44e1ac31684a9d875f59e @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_c732f09b37e44e1ac31684a9d875f59e @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c732f09b37e44e1ac31684a9d875f59e))
  :named refinement_kinding_Tm_refine_c732f09b37e44e1ac31684a9d875f59e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,18-153,26); use=FStar.List.Tot.Base.fst(151,18-153,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c732f09b37e44e1ac31684a9d875f59e @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(151,18-153,26); use=FStar.List.Tot.Base.fst(151,18-153,26)
      ;; def=FStar.List.Tot.Base.fst(151,18-153,26); use=FStar.List.Tot.Base.fst(151,18-153,26)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(151,18-153,26); use=FStar.List.Tot.Base.fst(151,18-153,26)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_1cba9383f4de5e001addf053ad56b9ed_2)
        @x1
        x_7e67a856a5695675fb4d266c78db97c3_5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c732f09b37e44e1ac31684a9d875f59e @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_c732f09b37e44e1ac31684a9d875f59e))
  :named refinement_interpretation_Tm_refine_c732f09b37e44e1ac31684a9d875f59e))
; haseq for Tm_refine_c732f09b37e44e1ac31684a9d875f59e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,18-153,26); use=FStar.List.Tot.Base.fst(151,18-153,26)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c732f09b37e44e1ac31684a9d875f59e @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_c732f09b37e44e1ac31684a9d875f59e @u0 @x1))))
    :qid haseqTm_refine_c732f09b37e44e1ac31684a9d875f59e))
  :named haseqTm_refine_c732f09b37e44e1ac31684a9d875f59e))
(declare-fun FStar.List.Tot.Base.map (Universe Universe Term Term Term Term) Term)


; _: (_: 'a -> 'b) -> _: _: list 'a {_ << x} -> list 'b
(declare-fun Tm_arrow_23371fe43959620222d5f57487e6e0e4 (Universe Universe) Term)
; kinding_Tm_arrow_23371fe43959620222d5f57487e6e0e4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(150,32-153,26); use=FStar.List.Tot.Base.fst(150,10-153,26)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_23371fe43959620222d5f57487e6e0e4 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_23371fe43959620222d5f57487e6e0e4 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_23371fe43959620222d5f57487e6e0e4))
  :named kinding_Tm_arrow_23371fe43959620222d5f57487e6e0e4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(150,32-153,26); use=FStar.List.Tot.Base.fst(150,10-153,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_23371fe43959620222d5f57487e6e0e4 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_23371fe43959620222d5f57487e6e0e4 @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_23371fe43959620222d5f57487e6e0e4))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_23371fe43959620222d5f57487e6e0e4))
; interpretation_Tm_arrow_23371fe43959620222d5f57487e6e0e4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(150,32-153,26); use=FStar.List.Tot.Base.fst(150,10-153,26)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_23371fe43959620222d5f57487e6e0e4 @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(150,32-153,26); use=FStar.List.Tot.Base.fst(150,10-153,26)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x3 @x4 @u1 @u2))
          (HasType @x6 (Tm_refine_c732f09b37e44e1ac31684a9d875f59e @u1 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) (Prims.list @u2 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_23371fe43959620222d5f57487e6e0e4.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(150,32-153,26); use=FStar.List.Tot.Base.fst(150,10-153,26)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_23371fe43959620222d5f57487e6e0e4.2))
      ;; def=FStar.List.Tot.Base.fst(150,32-153,26); use=FStar.List.Tot.Base.fst(150,10-153,26)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_23371fe43959620222d5f57487e6e0e4.3))
      ;; def=FStar.List.Tot.Base.fst(150,32-153,26); use=FStar.List.Tot.Base.fst(150,10-153,26)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x3 @x4 @u1 @u2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_23371fe43959620222d5f57487e6e0e4.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_23371fe43959620222d5f57487e6e0e4 @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_23371fe43959620222d5f57487e6e0e4))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_23371fe43959620222d5f57487e6e0e4))
(declare-fun FStar.List.Tot.Base.map@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,8-151,11); use=FStar.List.Tot.Base.fst(151,8-151,11)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(151,8-151,11); use=FStar.List.Tot.Base.fst(151,8-151,11)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.map@tok @u0 @u1) @x2) @x3) @x4) @x5)
       (FStar.List.Tot.Base.map @u0 @u1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.map@tok @u0 @u1) @x2) @x3) @x4) @x5))
      :pattern ((FStar.List.Tot.Base.map @u0 @u1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.List.Tot.Base.map.1))
    :pattern ((FStar.List.Tot.Base.map@tok @u0 @u1))
    :qid token_correspondence_FStar.List.Tot.Base.map))
  :named token_correspondence_FStar.List.Tot.Base.map))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,8-151,11); use=FStar.List.Tot.Base.fst(151,8-151,11)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.List.Tot.Base.map@tok @u0 @u1)
     (Tm_arrow_23371fe43959620222d5f57487e6e0e4 @u0 @u1))
    :pattern ((FStar.List.Tot.Base.map@tok @u0 @u1))
    :qid function_token_typing_FStar.List.Tot.Base.map))
  :named function_token_typing_FStar.List.Tot.Base.map))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,8-151,11); use=FStar.List.Tot.Base.fst(151,8-151,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))
      (HasType @x5 (Tm_refine_c732f09b37e44e1ac31684a9d875f59e @u0 @x2)))
     (HasType (FStar.List.Tot.Base.map @u0 @u1 @x2 @x3 @x4 @x5) (Prims.list @u1 @x3)))
    :pattern ((FStar.List.Tot.Base.map @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.List.Tot.Base.map))
  :named typing_FStar.List.Tot.Base.map))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list 'b)).
;   (forall (x: Prims.list 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? x) /\ ~(Cons? x) ==> Prims.l_False) /\
;   (~(Nil? x) ==> (forall (b: 'a) (b: Prims.list 'a). x == b :: b ==> b << x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec map’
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
       (HasType
        @x0
        (Prims.pure_post uu___152 (Prims.list uu___152 x_cba4eb04cb97f5244850b67ce0f70089_3)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(151,18-153,26)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(151,18-153,26)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(151,18-153,26)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(151,18-153,26)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(151,14-151,15); use=FStar.List.Tot.Base.fst(151,24-151,25)
        (and
         ;; def=FStar.List.Tot.Base.fst(151,14-151,15); use=FStar.List.Tot.Base.fst(151,24-151,25)
         (not
          ;; def=FStar.List.Tot.Base.fst(151,14-151,15); use=FStar.List.Tot.Base.fst(151,24-151,25)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___153
            x_1cba9383f4de5e001addf053ad56b9ed_2
            x_7e67a856a5695675fb4d266c78db97c3_5)))
         ;; def=FStar.List.Tot.Base.fst(151,14-151,15); use=FStar.List.Tot.Base.fst(151,24-151,25)
         (not
          ;; def=FStar.List.Tot.Base.fst(151,14-151,15); use=FStar.List.Tot.Base.fst(151,24-151,25)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___153
            x_1cba9383f4de5e001addf053ad56b9ed_2
            x_7e67a856a5695675fb4d266c78db97c3_5))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(151,18-153,26)
        (not
         ;; def=FStar.List.Tot.Base.fst(151,14-151,15); use=FStar.List.Tot.Base.fst(151,24-151,25)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___153
           x_1cba9383f4de5e001addf053ad56b9ed_2
           x_7e67a856a5695675fb4d266c78db97c3_5)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(151,18-153,26)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_1cba9383f4de5e001addf053ad56b9ed_2)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(151,18-153,26)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___153 x_1cba9383f4de5e001addf053ad56b9ed_2))
               ;; def=FStar.List.Tot.Base.fst(151,14-153,9); use=FStar.List.Tot.Base.fst(151,24-153,9)
               (=
                x_7e67a856a5695675fb4d266c78db97c3_5
                (Prims.Cons uu___153 x_1cba9383f4de5e001addf053ad56b9ed_2 @x1 @x2)))
              ;; def=FStar.List.Tot.Base.fst(151,18-153,26); use=FStar.List.Tot.Base.fst(153,24-153,26)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(151,18-153,26); use=FStar.List.Tot.Base.fst(153,24-153,26)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(151,18-153,26); use=FStar.List.Tot.Base.fst(153,24-153,26)
                (Prims.precedes
                 uu___153
                 uu___153
                 (Prims.list uu___153 x_1cba9383f4de5e001addf053ad56b9ed_2)
                 (Prims.list uu___153 x_1cba9383f4de5e001addf053ad56b9ed_2)
                 @x2
                 x_7e67a856a5695675fb4d266c78db97c3_5))))
             :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.map, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___220 () Universe)
; universe local constant
(declare-fun uu___219 () Universe)
; 'a : Type (Type)
(declare-fun x_31389893ccea5ce063570b89ec3ed2c0_2 () Term)
; binder_x_31389893ccea5ce063570b89ec3ed2c0_2
;;; Fact-ids: 
(assert
 (! (HasType x_31389893ccea5ce063570b89ec3ed2c0_2 (Tm_type uu___220))
  :named binder_x_31389893ccea5ce063570b89ec3ed2c0_2))
; 'b : Type (Type)
(declare-fun x_9a873a4688554b63dec3e51546227e72_3 () Term)
; binder_x_9a873a4688554b63dec3e51546227e72_3
;;; Fact-ids: 
(assert
 (! (HasType x_9a873a4688554b63dec3e51546227e72_3 (Tm_type uu___219))
  :named binder_x_9a873a4688554b63dec3e51546227e72_3))
; f : _: Prims.int -> _: 'a -> 'b (_: Prims.int -> _: 'a -> 'b)
(declare-fun x_c70ff87184ace34641bbb219f7189f62_4 () Term)
; _: int -> _: 'a -> 'b
(declare-fun Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52 (Universe Universe) Term)
; kinding_Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(159,16-160,19); use=FStar.List.Tot.Base.fst(160,8-160,19)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52 @u0 @u1) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52 @u0 @u1) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52))
  :named kinding_Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(159,16-160,19); use=FStar.List.Tot.Base.fst(160,8-160,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52 @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52))
; interpretation_Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(159,16-160,19); use=FStar.List.Tot.Base.fst(160,8-160,19)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52 @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(159,16-160,19); use=FStar.List.Tot.Base.fst(160,8-160,19)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 Prims.int) (HasType @x4 x_31389893ccea5ce063570b89ec3ed2c0_2))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) x_9a873a4688554b63dec3e51546227e72_3))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(159,16-160,19); use=FStar.List.Tot.Base.fst(160,8-160,19)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 Prims.int) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52 @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52))
; binder_x_c70ff87184ace34641bbb219f7189f62_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_c70ff87184ace34641bbb219f7189f62_4
   (Tm_arrow_9e4f43c1302cf0a56facd51096bb0d52 uu___220 uu___219))
  :named binder_x_c70ff87184ace34641bbb219f7189f62_4))
; l : Prims.list 'a (Prims.list 'a)
(declare-fun x_9f471671e02a98671d2b0f32a7757020_5 () Term)
; binder_x_9f471671e02a98671d2b0f32a7757020_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_9f471671e02a98671d2b0f32a7757020_5
   (Prims.list uu___220 x_31389893ccea5ce063570b89ec3ed2c0_2))
  :named binder_x_9f471671e02a98671d2b0f32a7757020_5))
; i : Prims.int (Prims.int)
(declare-fun x_ae567c2fb75be05905677af440075565_6 () Term)
; binder_x_ae567c2fb75be05905677af440075565_6
;;; Fact-ids: 
(assert
 (! (HasType x_ae567c2fb75be05905677af440075565_6 Prims.int)
  :named binder_x_ae567c2fb75be05905677af440075565_6))
; _: int -> _: 'a -> 'b
(declare-fun Tm_arrow_07b40f9653254d51153735cdd43620e2 (Term Term Universe Universe) Term)
; kinding_Tm_arrow_07b40f9653254d51153735cdd43620e2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(159,16-159,70); use=FStar.List.Tot.Base.fst(159,23-160,17)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_07b40f9653254d51153735cdd43620e2 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_07b40f9653254d51153735cdd43620e2 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_07b40f9653254d51153735cdd43620e2))
  :named kinding_Tm_arrow_07b40f9653254d51153735cdd43620e2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(159,16-159,70); use=FStar.List.Tot.Base.fst(159,23-160,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_07b40f9653254d51153735cdd43620e2 @x2 @x3 @u4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_07b40f9653254d51153735cdd43620e2 @x2 @x3 @u4 @u5)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_07b40f9653254d51153735cdd43620e2))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_07b40f9653254d51153735cdd43620e2))
; interpretation_Tm_arrow_07b40f9653254d51153735cdd43620e2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(159,16-159,70); use=FStar.List.Tot.Base.fst(159,23-160,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_07b40f9653254d51153735cdd43620e2 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(159,16-159,70); use=FStar.List.Tot.Base.fst(159,23-160,17)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 Prims.int) (HasType @x6 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_07b40f9653254d51153735cdd43620e2.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(159,16-159,70); use=FStar.List.Tot.Base.fst(159,23-160,17)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 Prims.int) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_07b40f9653254d51153735cdd43620e2.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_07b40f9653254d51153735cdd43620e2 @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_07b40f9653254d51153735cdd43620e2))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_07b40f9653254d51153735cdd43620e2))
(declare-fun Tm_refine_cfe0dd652489f82ac9fb2388857c38f6 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(160,20-162,48); use=FStar.List.Tot.Base.fst(160,20-162,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_cfe0dd652489f82ac9fb2388857c38f6 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cfe0dd652489f82ac9fb2388857c38f6 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cfe0dd652489f82ac9fb2388857c38f6))
  :named refinement_kinding_Tm_refine_cfe0dd652489f82ac9fb2388857c38f6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(160,20-162,48); use=FStar.List.Tot.Base.fst(160,20-162,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cfe0dd652489f82ac9fb2388857c38f6 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.List.Tot.Base.fst(160,20-162,48); use=FStar.List.Tot.Base.fst(160,20-162,48)
      ;; def=FStar.List.Tot.Base.fst(160,20-162,48); use=FStar.List.Tot.Base.fst(160,20-162,48)
      (or
       ;; def=FStar.List.Tot.Base.fst(160,26-162,48); use=FStar.List.Tot.Base.fst(160,26-162,48)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(160,26-162,48); use=FStar.List.Tot.Base.fst(160,26-162,48)
        (Prims.precedes
         @u2
         @u2
         (Prims.list @u2 @x3)
         (Prims.list @u2 x_31389893ccea5ce063570b89ec3ed2c0_2)
         @x4
         x_9f471671e02a98671d2b0f32a7757020_5))
       ;; def=FStar.List.Tot.Base.fst(160,20-162,48); use=FStar.List.Tot.Base.fst(160,20-162,48)
       (and
        ;; def=FStar.List.Tot.Base.fst(160,20-160,21); use=FStar.List.Tot.Base.fst(160,20-160,21)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(160,20-160,21); use=FStar.List.Tot.Base.fst(160,20-160,21)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Prims.list @u2 @x3)
          (Prims.list @u2 x_31389893ccea5ce063570b89ec3ed2c0_2)
          @x4
          x_9f471671e02a98671d2b0f32a7757020_5))
        ;; def=FStar.List.Tot.Base.fst(160,26-162,48); use=FStar.List.Tot.Base.fst(160,26-162,48)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(160,26-162,48); use=FStar.List.Tot.Base.fst(160,26-162,48)
         (Prims.precedes U_zero U_zero Prims.int Prims.int @x1 x_ae567c2fb75be05905677af440075565_6))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cfe0dd652489f82ac9fb2388857c38f6 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_cfe0dd652489f82ac9fb2388857c38f6))
  :named refinement_interpretation_Tm_refine_cfe0dd652489f82ac9fb2388857c38f6))
; haseq for Tm_refine_cfe0dd652489f82ac9fb2388857c38f6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(160,20-162,48); use=FStar.List.Tot.Base.fst(160,20-162,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cfe0dd652489f82ac9fb2388857c38f6 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cfe0dd652489f82ac9fb2388857c38f6 @u0 @x1 @x2))))
    :qid haseqTm_refine_cfe0dd652489f82ac9fb2388857c38f6))
  :named haseqTm_refine_cfe0dd652489f82ac9fb2388857c38f6))
(declare-fun FStar.List.Tot.Base.mapi_init (Universe Universe Term Term Term Term Term) Term)


; _: (_: int -> _: 'a -> 'b) -> _: list 'a -> _: _: int{_ << l \/ _ === l /\ _ << i} -> list 'b
(declare-fun Tm_arrow_45c9f3eee7e314d0052a95341b3318bf (Universe Universe) Term)
; kinding_Tm_arrow_45c9f3eee7e314d0052a95341b3318bf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(159,16-162,48); use=FStar.List.Tot.Base.fst(159,23-162,48)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_45c9f3eee7e314d0052a95341b3318bf @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_45c9f3eee7e314d0052a95341b3318bf @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_45c9f3eee7e314d0052a95341b3318bf))
  :named kinding_Tm_arrow_45c9f3eee7e314d0052a95341b3318bf))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(159,16-162,48); use=FStar.List.Tot.Base.fst(159,23-162,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_45c9f3eee7e314d0052a95341b3318bf @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_45c9f3eee7e314d0052a95341b3318bf @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_45c9f3eee7e314d0052a95341b3318bf))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_45c9f3eee7e314d0052a95341b3318bf))
; interpretation_Tm_arrow_45c9f3eee7e314d0052a95341b3318bf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(159,16-162,48); use=FStar.List.Tot.Base.fst(159,23-162,48)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_45c9f3eee7e314d0052a95341b3318bf @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(159,16-162,48); use=FStar.List.Tot.Base.fst(159,23-162,48)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_07b40f9653254d51153735cdd43620e2 @x3 @x4 @u1 @u2))
          (HasType @x6 (Prims.list @u1 @x3))
          (HasType @x7 (Tm_refine_cfe0dd652489f82ac9fb2388857c38f6 @u1 @x3 @x6)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7)
          (Prims.list @u2 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_45c9f3eee7e314d0052a95341b3318bf.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(159,16-162,48); use=FStar.List.Tot.Base.fst(159,23-162,48)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_45c9f3eee7e314d0052a95341b3318bf.2))
      ;; def=FStar.List.Tot.Base.fst(159,16-162,48); use=FStar.List.Tot.Base.fst(159,23-162,48)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_45c9f3eee7e314d0052a95341b3318bf.3))
      ;; def=FStar.List.Tot.Base.fst(159,16-162,48); use=FStar.List.Tot.Base.fst(159,23-162,48)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_07b40f9653254d51153735cdd43620e2 @x3 @x4 @u1 @u2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_45c9f3eee7e314d0052a95341b3318bf.4))
      ;; def=FStar.List.Tot.Base.fst(159,16-162,48); use=FStar.List.Tot.Base.fst(159,23-162,48)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_07b40f9653254d51153735cdd43620e2 @x3 @x4 @u1 @u2))
          (HasType @x6 (Prims.list @u1 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_45c9f3eee7e314d0052a95341b3318bf.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_45c9f3eee7e314d0052a95341b3318bf @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_45c9f3eee7e314d0052a95341b3318bf))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_45c9f3eee7e314d0052a95341b3318bf))
(declare-fun FStar.List.Tot.Base.mapi_init@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(160,8-160,17); use=FStar.List.Tot.Base.fst(160,8-160,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(160,8-160,17); use=FStar.List.Tot.Base.fst(160,8-160,17)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.mapi_init@tok @u0 @u1) @x2) @x3) @x4)
         @x5)
        @x6)
       (FStar.List.Tot.Base.mapi_init @u0 @u1 @x2 @x3 @x4 @x5 @x6))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.mapi_init@tok @u0 @u1) @x2) @x3) @x4)
          @x5)
         @x6))
      :pattern ((FStar.List.Tot.Base.mapi_init @u0 @u1 @x2 @x3 @x4 @x5 @x6))
      :qid token_correspondence_FStar.List.Tot.Base.mapi_init.1))
    :pattern ((FStar.List.Tot.Base.mapi_init@tok @u0 @u1))
    :qid token_correspondence_FStar.List.Tot.Base.mapi_init))
  :named token_correspondence_FStar.List.Tot.Base.mapi_init))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(160,8-160,17); use=FStar.List.Tot.Base.fst(160,8-160,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.List.Tot.Base.mapi_init@tok @u0 @u1)
     (Tm_arrow_45c9f3eee7e314d0052a95341b3318bf @u0 @u1))
    :pattern ((FStar.List.Tot.Base.mapi_init@tok @u0 @u1))
    :qid function_token_typing_FStar.List.Tot.Base.mapi_init))
  :named function_token_typing_FStar.List.Tot.Base.mapi_init))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(160,8-160,17); use=FStar.List.Tot.Base.fst(160,8-160,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_07b40f9653254d51153735cdd43620e2 @x2 @x3 @u0 @u1))
      (HasType @x5 (Prims.list @u0 @x2))
      (HasType @x6 (Tm_refine_cfe0dd652489f82ac9fb2388857c38f6 @u0 @x2 @x5)))
     (HasType (FStar.List.Tot.Base.mapi_init @u0 @u1 @x2 @x3 @x4 @x5 @x6) (Prims.list @u1 @x3)))
    :pattern ((FStar.List.Tot.Base.mapi_init @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.List.Tot.Base.mapi_init))
  :named typing_FStar.List.Tot.Base.mapi_init))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list 'b)).
;   (forall (x: Prims.list 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: 'a) (b: Prims.list 'a). l == b :: b ==> b << l \/ b === l /\ i + 1 << i))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec mapi_init’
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
       (HasType
        @x0
        (Prims.pure_post uu___219 (Prims.list uu___219 x_9a873a4688554b63dec3e51546227e72_3)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(160,26-162,48)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(160,26-162,48)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(160,26-162,48)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(160,26-162,48)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(160,20-160,21); use=FStar.List.Tot.Base.fst(160,32-160,33)
        (and
         ;; def=FStar.List.Tot.Base.fst(160,20-160,21); use=FStar.List.Tot.Base.fst(160,32-160,33)
         (not
          ;; def=FStar.List.Tot.Base.fst(160,20-160,21); use=FStar.List.Tot.Base.fst(160,32-160,33)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___220
            x_31389893ccea5ce063570b89ec3ed2c0_2
            x_9f471671e02a98671d2b0f32a7757020_5)))
         ;; def=FStar.List.Tot.Base.fst(160,20-160,21); use=FStar.List.Tot.Base.fst(160,32-160,33)
         (not
          ;; def=FStar.List.Tot.Base.fst(160,20-160,21); use=FStar.List.Tot.Base.fst(160,32-160,33)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___220
            x_31389893ccea5ce063570b89ec3ed2c0_2
            x_9f471671e02a98671d2b0f32a7757020_5))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(160,26-162,48)
        (not
         ;; def=FStar.List.Tot.Base.fst(160,20-160,21); use=FStar.List.Tot.Base.fst(160,32-160,33)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___220
           x_31389893ccea5ce063570b89ec3ed2c0_2
           x_9f471671e02a98671d2b0f32a7757020_5)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(160,26-162,48)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_31389893ccea5ce063570b89ec3ed2c0_2)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(160,26-162,48)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___220 x_31389893ccea5ce063570b89ec3ed2c0_2))
               ;; def=FStar.List.Tot.Base.fst(160,20-162,12); use=FStar.List.Tot.Base.fst(160,32-162,12)
               (=
                x_9f471671e02a98671d2b0f32a7757020_5
                (Prims.Cons uu___220 x_31389893ccea5ce063570b89ec3ed2c0_2 @x1 @x2)))
              ;; def=FStar.List.Tot.Base.fst(160,20-162,48); use=FStar.List.Tot.Base.fst(162,42-162,47)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(160,26-162,48); use=FStar.List.Tot.Base.fst(162,42-162,47)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(160,26-162,48); use=FStar.List.Tot.Base.fst(162,42-162,47)
                (Prims.precedes
                 uu___220
                 uu___220
                 (Prims.list uu___220 x_31389893ccea5ce063570b89ec3ed2c0_2)
                 (Prims.list uu___220 x_31389893ccea5ce063570b89ec3ed2c0_2)
                 @x2
                 x_9f471671e02a98671d2b0f32a7757020_5))
               ;; def=FStar.List.Tot.Base.fst(160,20-162,48); use=FStar.List.Tot.Base.fst(162,42-162,47)
               (and
                ;; def=FStar.List.Tot.Base.fst(160,20-160,21); use=FStar.List.Tot.Base.fst(162,42-162,47)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(160,20-160,21); use=FStar.List.Tot.Base.fst(162,42-162,47)
                 (Prims.op_Equals_Equals_Equals
                  uu___220
                  (Prims.list uu___220 x_31389893ccea5ce063570b89ec3ed2c0_2)
                  (Prims.list uu___220 x_31389893ccea5ce063570b89ec3ed2c0_2)
                  @x2
                  x_9f471671e02a98671d2b0f32a7757020_5))
                ;; def=FStar.List.Tot.Base.fst(160,26-162,48); use=FStar.List.Tot.Base.fst(162,42-162,47)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(160,26-162,48); use=FStar.List.Tot.Base.fst(162,42-162,47)
                 (Prims.precedes
                  U_zero
                  U_zero
                  Prims.int
                  Prims.int
                  (Prims.op_Addition x_ae567c2fb75be05905677af440075565_6 (BoxInt 1))
                  x_ae567c2fb75be05905677af440075565_6)))))
             :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.mapi_init, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___160 () Universe)
; universe local constant
(declare-fun uu___159 () Universe)
; 'a : Type (Type)
(declare-fun x_adb6ecfde196f3fee08eb34eeefcec4b_2 () Term)
; binder_x_adb6ecfde196f3fee08eb34eeefcec4b_2
;;; Fact-ids: 
(assert
 (! (HasType x_adb6ecfde196f3fee08eb34eeefcec4b_2 (Tm_type uu___160))
  :named binder_x_adb6ecfde196f3fee08eb34eeefcec4b_2))
; 'b : Type (Type)
(declare-fun x_2907881286fc619be683f84df07b8b42_3 () Term)
; binder_x_2907881286fc619be683f84df07b8b42_3
;;; Fact-ids: 
(assert
 (! (HasType x_2907881286fc619be683f84df07b8b42_3 (Tm_type uu___159))
  :named binder_x_2907881286fc619be683f84df07b8b42_3))
; f : _: 'a -> Prims.list 'b (_: 'a -> Prims.list 'b)
(declare-fun x_d51b822557f5fcd229e0a1f0de45939d_4 () Term)
; _: 'a -> list 'b
(declare-fun Tm_arrow_f389bc206841d4e1ad98332e4c48442b (Universe Universe) Term)
; kinding_Tm_arrow_f389bc206841d4e1ad98332e4c48442b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(175,26-176,19); use=FStar.List.Tot.Base.fst(176,8-176,19)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_f389bc206841d4e1ad98332e4c48442b @u0 @u1) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_arrow_f389bc206841d4e1ad98332e4c48442b @u0 @u1) (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_f389bc206841d4e1ad98332e4c48442b))
  :named kinding_Tm_arrow_f389bc206841d4e1ad98332e4c48442b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(175,26-176,19); use=FStar.List.Tot.Base.fst(176,8-176,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f389bc206841d4e1ad98332e4c48442b @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f389bc206841d4e1ad98332e4c48442b @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_f389bc206841d4e1ad98332e4c48442b))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_f389bc206841d4e1ad98332e4c48442b))
; interpretation_Tm_arrow_f389bc206841d4e1ad98332e4c48442b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(175,26-176,19); use=FStar.List.Tot.Base.fst(176,8-176,19)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f389bc206841d4e1ad98332e4c48442b @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(175,26-176,19); use=FStar.List.Tot.Base.fst(176,8-176,19)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_adb6ecfde196f3fee08eb34eeefcec4b_2)
         (HasType (ApplyTT @x0 @x3) (Prims.list @u1 x_2907881286fc619be683f84df07b8b42_3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_f389bc206841d4e1ad98332e4c48442b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f389bc206841d4e1ad98332e4c48442b @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_f389bc206841d4e1ad98332e4c48442b))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_f389bc206841d4e1ad98332e4c48442b))
; binder_x_d51b822557f5fcd229e0a1f0de45939d_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_d51b822557f5fcd229e0a1f0de45939d_4
   (Tm_arrow_f389bc206841d4e1ad98332e4c48442b uu___159 uu___160))
  :named binder_x_d51b822557f5fcd229e0a1f0de45939d_4))
; uu___1 : Prims.list 'a (Prims.list 'a)
(declare-fun x_24beac631dd4b459552578f69a53912a_5 () Term)
; binder_x_24beac631dd4b459552578f69a53912a_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_24beac631dd4b459552578f69a53912a_5
   (Prims.list uu___160 x_adb6ecfde196f3fee08eb34eeefcec4b_2))
  :named binder_x_24beac631dd4b459552578f69a53912a_5))
; _: 'a -> list 'b
(declare-fun Tm_arrow_830e60c453fadc3a1c96c0feaf194486 (Term Universe Term Universe) Term)
; kinding_Tm_arrow_830e60c453fadc3a1c96c0feaf194486
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(175,26-175,47); use=FStar.List.Tot.Base.fst(175,16-176,17)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_830e60c453fadc3a1c96c0feaf194486 @x0 @u1 @x2 @u3) (Tm_type (U_max @u1 @u3)))
    :pattern
     ((HasType (Tm_arrow_830e60c453fadc3a1c96c0feaf194486 @x0 @u1 @x2 @u3) (Tm_type (U_max @u1 @u3))))
    :qid kinding_Tm_arrow_830e60c453fadc3a1c96c0feaf194486))
  :named kinding_Tm_arrow_830e60c453fadc3a1c96c0feaf194486))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(175,26-175,47); use=FStar.List.Tot.Base.fst(175,16-176,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_830e60c453fadc3a1c96c0feaf194486 @x2 @u3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_830e60c453fadc3a1c96c0feaf194486 @x2 @u3 @x4 @u5)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_830e60c453fadc3a1c96c0feaf194486))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_830e60c453fadc3a1c96c0feaf194486))
; interpretation_Tm_arrow_830e60c453fadc3a1c96c0feaf194486
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(175,26-175,47); use=FStar.List.Tot.Base.fst(175,16-176,17)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_830e60c453fadc3a1c96c0feaf194486 @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(175,26-175,47); use=FStar.List.Tot.Base.fst(175,16-176,17)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) (Prims.list @u2 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_830e60c453fadc3a1c96c0feaf194486.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_830e60c453fadc3a1c96c0feaf194486 @x1 @u2 @x3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_830e60c453fadc3a1c96c0feaf194486))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_830e60c453fadc3a1c96c0feaf194486))
(declare-fun Tm_refine_6785ab5528603b31b3a6184a66fcc8fa (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(176,22-181,17); use=FStar.List.Tot.Base.fst(176,22-181,17)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_6785ab5528603b31b3a6184a66fcc8fa @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_6785ab5528603b31b3a6184a66fcc8fa @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6785ab5528603b31b3a6184a66fcc8fa))
  :named refinement_kinding_Tm_refine_6785ab5528603b31b3a6184a66fcc8fa))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(176,22-181,17); use=FStar.List.Tot.Base.fst(176,22-181,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6785ab5528603b31b3a6184a66fcc8fa @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(176,22-181,17); use=FStar.List.Tot.Base.fst(176,22-181,17)
      ;; def=FStar.List.Tot.Base.fst(176,22-181,17); use=FStar.List.Tot.Base.fst(176,22-181,17)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(176,22-181,17); use=FStar.List.Tot.Base.fst(176,22-181,17)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_adb6ecfde196f3fee08eb34eeefcec4b_2)
        @x1
        x_24beac631dd4b459552578f69a53912a_5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6785ab5528603b31b3a6184a66fcc8fa @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_6785ab5528603b31b3a6184a66fcc8fa))
  :named refinement_interpretation_Tm_refine_6785ab5528603b31b3a6184a66fcc8fa))
; haseq for Tm_refine_6785ab5528603b31b3a6184a66fcc8fa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(176,22-181,17); use=FStar.List.Tot.Base.fst(176,22-181,17)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_6785ab5528603b31b3a6184a66fcc8fa @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_6785ab5528603b31b3a6184a66fcc8fa @u0 @x1))))
    :qid haseqTm_refine_6785ab5528603b31b3a6184a66fcc8fa))
  :named haseqTm_refine_6785ab5528603b31b3a6184a66fcc8fa))
(declare-fun FStar.List.Tot.Base.concatMap (Universe Universe Term Term Term Term) Term)


; _: (_: 'a -> list 'b) -> _: _: list 'a {_ << _} -> list 'b
(declare-fun Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b (Universe Universe) Term)
; kinding_Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(175,26-181,17); use=FStar.List.Tot.Base.fst(175,16-181,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b))
  :named kinding_Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(175,26-181,17); use=FStar.List.Tot.Base.fst(175,16-181,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b))
; interpretation_Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(175,26-181,17); use=FStar.List.Tot.Base.fst(175,16-181,17)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(175,26-181,17); use=FStar.List.Tot.Base.fst(175,16-181,17)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_830e60c453fadc3a1c96c0feaf194486 @x3 @u2 @x4 @u1))
          (HasType @x6 (Tm_refine_6785ab5528603b31b3a6184a66fcc8fa @u1 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) (Prims.list @u2 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(175,26-181,17); use=FStar.List.Tot.Base.fst(175,16-181,17)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b.2))
      ;; def=FStar.List.Tot.Base.fst(175,26-181,17); use=FStar.List.Tot.Base.fst(175,16-181,17)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b.3))
      ;; def=FStar.List.Tot.Base.fst(175,26-181,17); use=FStar.List.Tot.Base.fst(175,16-181,17)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_830e60c453fadc3a1c96c0feaf194486 @x3 @u2 @x4 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b))
(declare-fun FStar.List.Tot.Base.concatMap@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(176,8-176,17); use=FStar.List.Tot.Base.fst(176,8-176,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(176,8-176,17); use=FStar.List.Tot.Base.fst(176,8-176,17)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.concatMap@tok @u0 @u1) @x2) @x3) @x4)
        @x5)
       (FStar.List.Tot.Base.concatMap @u0 @u1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.concatMap@tok @u0 @u1) @x2) @x3) @x4)
         @x5))
      :pattern ((FStar.List.Tot.Base.concatMap @u0 @u1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.List.Tot.Base.concatMap.1))
    :pattern ((FStar.List.Tot.Base.concatMap@tok @u0 @u1))
    :qid token_correspondence_FStar.List.Tot.Base.concatMap))
  :named token_correspondence_FStar.List.Tot.Base.concatMap))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(176,8-176,17); use=FStar.List.Tot.Base.fst(176,8-176,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.List.Tot.Base.concatMap@tok @u0 @u1)
     (Tm_arrow_d953f20ba4f29054f7e13d862ce6be8b @u0 @u1))
    :pattern ((FStar.List.Tot.Base.concatMap@tok @u0 @u1))
    :qid function_token_typing_FStar.List.Tot.Base.concatMap))
  :named function_token_typing_FStar.List.Tot.Base.concatMap))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(176,8-176,17); use=FStar.List.Tot.Base.fst(176,8-176,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_830e60c453fadc3a1c96c0feaf194486 @x2 @u1 @x3 @u0))
      (HasType @x5 (Tm_refine_6785ab5528603b31b3a6184a66fcc8fa @u0 @x2)))
     (HasType (FStar.List.Tot.Base.concatMap @u0 @u1 @x2 @x3 @x4 @x5) (Prims.list @u1 @x3)))
    :pattern ((FStar.List.Tot.Base.concatMap @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.List.Tot.Base.concatMap))
  :named typing_FStar.List.Tot.Base.concatMap))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list 'b)).
;   (forall (x: Prims.list 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? _) /\ ~(Cons? _) ==> Prims.l_False) /\
;   (~(Nil? _) ==>
;     (forall (b: 'a) (b: Prims.list 'a).
;         _ == b :: b ==> (forall (b: Prims.list 'b). f b == b ==> b << _)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec concatMap’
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
       (HasType
        @x0
        (Prims.pure_post uu___159 (Prims.list uu___159 x_2907881286fc619be683f84df07b8b42_3)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(176,22-181,17)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(176,22-181,17)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(176,22-181,17)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(176,22-181,17)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(176,22-181,17); use=FStar.List.Tot.Base.fst(176,22-181,17)
        (and
         ;; def=FStar.List.Tot.Base.fst(176,22-181,17); use=FStar.List.Tot.Base.fst(176,22-181,17)
         (not
          ;; def=FStar.List.Tot.Base.fst(176,22-181,17); use=FStar.List.Tot.Base.fst(176,22-181,17)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___160
            x_adb6ecfde196f3fee08eb34eeefcec4b_2
            x_24beac631dd4b459552578f69a53912a_5)))
         ;; def=FStar.List.Tot.Base.fst(176,22-181,17); use=FStar.List.Tot.Base.fst(176,22-181,17)
         (not
          ;; def=FStar.List.Tot.Base.fst(176,22-181,17); use=FStar.List.Tot.Base.fst(176,22-181,17)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___160
            x_adb6ecfde196f3fee08eb34eeefcec4b_2
            x_24beac631dd4b459552578f69a53912a_5))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(176,22-181,17)
        (not
         ;; def=FStar.List.Tot.Base.fst(176,22-181,17); use=FStar.List.Tot.Base.fst(176,22-181,17)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___160
           x_adb6ecfde196f3fee08eb34eeefcec4b_2
           x_24beac631dd4b459552578f69a53912a_5)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(176,22-181,17)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_adb6ecfde196f3fee08eb34eeefcec4b_2)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(176,22-181,17)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___160 x_adb6ecfde196f3fee08eb34eeefcec4b_2))
               ;; def=FStar.List.Tot.Base.fst(176,22-181,17); use=FStar.List.Tot.Base.fst(176,22-181,17)
               (=
                x_24beac631dd4b459552578f69a53912a_5
                (Prims.Cons uu___160 x_adb6ecfde196f3fee08eb34eeefcec4b_2 @x1 @x2)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(176,22-181,17)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___159 x_2907881286fc619be683f84df07b8b42_3))
                  ;; def=FStar.List.Tot.Base.fst(179,8-179,16); use=FStar.List.Tot.Base.fst(179,8-179,16)
                  (= (ApplyTT x_d51b822557f5fcd229e0a1f0de45939d_4 @x1) @x3))
                 ;; def=FStar.List.Tot.Base.fst(176,22-181,17); use=FStar.List.Tot.Base.fst(180,26-180,28)
                 (or
                  label_2
                  ;; def=FStar.List.Tot.Base.fst(176,22-181,17); use=FStar.List.Tot.Base.fst(180,26-180,28)
                  (Valid
                   ;; def=FStar.List.Tot.Base.fst(176,22-181,17); use=FStar.List.Tot.Base.fst(180,26-180,28)
                   (Prims.precedes
                    uu___160
                    uu___160
                    (Prims.list uu___160 x_adb6ecfde196f3fee08eb34eeefcec4b_2)
                    (Prims.list uu___160 x_adb6ecfde196f3fee08eb34eeefcec4b_2)
                    @x2
                    x_24beac631dd4b459552578f69a53912a_5))))
                :qid @query.4)))
             :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.concatMap, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___164 () Universe)
; universe local constant
(declare-fun uu___163 () Universe)
; 'a : Type (Type)
(declare-fun x_68f3b3d048174eef1ca27b0f8b4f43bc_2 () Term)
; binder_x_68f3b3d048174eef1ca27b0f8b4f43bc_2
;;; Fact-ids: 
(assert
 (! (HasType x_68f3b3d048174eef1ca27b0f8b4f43bc_2 (Tm_type uu___164))
  :named binder_x_68f3b3d048174eef1ca27b0f8b4f43bc_2))
; 'b : Type (Type)
(declare-fun x_21922c05356e0680dd9fce44f82c0976_3 () Term)
; binder_x_21922c05356e0680dd9fce44f82c0976_3
;;; Fact-ids: 
(assert
 (! (HasType x_21922c05356e0680dd9fce44f82c0976_3 (Tm_type uu___163))
  :named binder_x_21922c05356e0680dd9fce44f82c0976_3))
; f : _: 'a -> _: 'b -> 'a (_: 'a -> _: 'b -> 'a)
(declare-fun x_a8c0920c0914ce7a2fbab2776307176f_4 () Term)
; _: 'a -> _: 'b -> 'a
(declare-fun Tm_arrow_3896e09a38ee899acd83013fbf94f798 (Universe Universe) Term)
; kinding_Tm_arrow_3896e09a38ee899acd83013fbf94f798
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(187,18-187,19); use=FStar.List.Tot.Base.fst(187,18-187,19)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_3896e09a38ee899acd83013fbf94f798 @u0 @u1) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_3896e09a38ee899acd83013fbf94f798 @u0 @u1) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_3896e09a38ee899acd83013fbf94f798))
  :named kinding_Tm_arrow_3896e09a38ee899acd83013fbf94f798))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(187,18-187,19); use=FStar.List.Tot.Base.fst(187,18-187,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3896e09a38ee899acd83013fbf94f798 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3896e09a38ee899acd83013fbf94f798 @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_3896e09a38ee899acd83013fbf94f798))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_3896e09a38ee899acd83013fbf94f798))
; interpretation_Tm_arrow_3896e09a38ee899acd83013fbf94f798
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(187,18-187,19); use=FStar.List.Tot.Base.fst(187,18-187,19)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3896e09a38ee899acd83013fbf94f798 @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(187,18-187,19); use=FStar.List.Tot.Base.fst(187,18-187,19)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 x_68f3b3d048174eef1ca27b0f8b4f43bc_2)
          (HasType @x4 x_21922c05356e0680dd9fce44f82c0976_3))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) x_68f3b3d048174eef1ca27b0f8b4f43bc_2))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_3896e09a38ee899acd83013fbf94f798.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(187,18-187,19); use=FStar.List.Tot.Base.fst(187,18-187,19)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 x_68f3b3d048174eef1ca27b0f8b4f43bc_2) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_3896e09a38ee899acd83013fbf94f798.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3896e09a38ee899acd83013fbf94f798 @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_3896e09a38ee899acd83013fbf94f798))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_3896e09a38ee899acd83013fbf94f798))
; binder_x_a8c0920c0914ce7a2fbab2776307176f_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_a8c0920c0914ce7a2fbab2776307176f_4
   (Tm_arrow_3896e09a38ee899acd83013fbf94f798 uu___164 uu___163))
  :named binder_x_a8c0920c0914ce7a2fbab2776307176f_4))
; x : 'a ('a)
(declare-fun x_0392cff51f42ad466c9acd0a92bc4b8d_5 () Term)
; binder_x_0392cff51f42ad466c9acd0a92bc4b8d_5
;;; Fact-ids: 
(assert
 (! (HasType x_0392cff51f42ad466c9acd0a92bc4b8d_5 x_68f3b3d048174eef1ca27b0f8b4f43bc_2)
  :named binder_x_0392cff51f42ad466c9acd0a92bc4b8d_5))
; l : Prims.list 'b (Prims.list 'b)
(declare-fun x_e48e5d12675cb51f53e34b380ea24f6b_6 () Term)
; binder_x_e48e5d12675cb51f53e34b380ea24f6b_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_e48e5d12675cb51f53e34b380ea24f6b_6
   (Prims.list uu___163 x_21922c05356e0680dd9fce44f82c0976_3))
  :named binder_x_e48e5d12675cb51f53e34b380ea24f6b_6))
; _: 'a -> _: 'b -> 'a
(declare-fun Tm_arrow_4127e922c3322db56b9f96d6179a3b7f (Term Term Universe Universe) Term)
; kinding_Tm_arrow_4127e922c3322db56b9f96d6179a3b7f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(186,52-186,64); use=FStar.List.Tot.Base.fst(186,16-186,34)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_4127e922c3322db56b9f96d6179a3b7f @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_4127e922c3322db56b9f96d6179a3b7f @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_4127e922c3322db56b9f96d6179a3b7f))
  :named kinding_Tm_arrow_4127e922c3322db56b9f96d6179a3b7f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(186,52-186,64); use=FStar.List.Tot.Base.fst(186,16-186,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_4127e922c3322db56b9f96d6179a3b7f @x2 @x3 @u4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_4127e922c3322db56b9f96d6179a3b7f @x2 @x3 @u4 @u5)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_4127e922c3322db56b9f96d6179a3b7f))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_4127e922c3322db56b9f96d6179a3b7f))
; interpretation_Tm_arrow_4127e922c3322db56b9f96d6179a3b7f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(186,52-186,64); use=FStar.List.Tot.Base.fst(186,16-186,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4127e922c3322db56b9f96d6179a3b7f @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(186,52-186,64); use=FStar.List.Tot.Base.fst(186,16-186,34)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_4127e922c3322db56b9f96d6179a3b7f.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(186,52-186,64); use=FStar.List.Tot.Base.fst(186,16-186,34)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_4127e922c3322db56b9f96d6179a3b7f.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4127e922c3322db56b9f96d6179a3b7f @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_4127e922c3322db56b9f96d6179a3b7f))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_4127e922c3322db56b9f96d6179a3b7f))
(declare-fun Tm_refine_846110c0f2592ee2a4b4acc798b343d0 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(186,45-189,37); use=FStar.List.Tot.Base.fst(186,45-189,37)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_846110c0f2592ee2a4b4acc798b343d0 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_846110c0f2592ee2a4b4acc798b343d0 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_846110c0f2592ee2a4b4acc798b343d0))
  :named refinement_kinding_Tm_refine_846110c0f2592ee2a4b4acc798b343d0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(186,45-189,37); use=FStar.List.Tot.Base.fst(186,45-189,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_846110c0f2592ee2a4b4acc798b343d0 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(187,26-189,37); use=FStar.List.Tot.Base.fst(187,26-189,37)
      ;; def=FStar.List.Tot.Base.fst(187,26-189,37); use=FStar.List.Tot.Base.fst(187,26-189,37)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(187,26-189,37); use=FStar.List.Tot.Base.fst(187,26-189,37)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_21922c05356e0680dd9fce44f82c0976_3)
        @x1
        x_e48e5d12675cb51f53e34b380ea24f6b_6))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_846110c0f2592ee2a4b4acc798b343d0 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_846110c0f2592ee2a4b4acc798b343d0))
  :named refinement_interpretation_Tm_refine_846110c0f2592ee2a4b4acc798b343d0))
; haseq for Tm_refine_846110c0f2592ee2a4b4acc798b343d0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(186,45-189,37); use=FStar.List.Tot.Base.fst(186,45-189,37)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_846110c0f2592ee2a4b4acc798b343d0 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_846110c0f2592ee2a4b4acc798b343d0 @u0 @x1))))
    :qid haseqTm_refine_846110c0f2592ee2a4b4acc798b343d0))
  :named haseqTm_refine_846110c0f2592ee2a4b4acc798b343d0))
(declare-fun FStar.List.Tot.Base.fold_left (Universe Universe Term Term Term Term Term) Term)


; _: (_: 'a -> _: 'b -> 'a) -> _: 'a -> l: list 'b {l << l} -> Tot 'a
(declare-fun Tm_arrow_e8825a46b375ed833a3906e11157e3c2 (Universe Universe) Term)
; kinding_Tm_arrow_e8825a46b375ed833a3906e11157e3c2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(186,45-189,37); use=FStar.List.Tot.Base.fst(186,16-189,37)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_e8825a46b375ed833a3906e11157e3c2 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_e8825a46b375ed833a3906e11157e3c2 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_e8825a46b375ed833a3906e11157e3c2))
  :named kinding_Tm_arrow_e8825a46b375ed833a3906e11157e3c2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(186,45-189,37); use=FStar.List.Tot.Base.fst(186,16-189,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e8825a46b375ed833a3906e11157e3c2 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e8825a46b375ed833a3906e11157e3c2 @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_e8825a46b375ed833a3906e11157e3c2))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_e8825a46b375ed833a3906e11157e3c2))
; interpretation_Tm_arrow_e8825a46b375ed833a3906e11157e3c2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(186,45-189,37); use=FStar.List.Tot.Base.fst(186,16-189,37)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e8825a46b375ed833a3906e11157e3c2 @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(186,45-189,37); use=FStar.List.Tot.Base.fst(186,16-189,37)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_4127e922c3322db56b9f96d6179a3b7f @x3 @x4 @u1 @u2))
          (HasType @x6 @x3)
          (HasType @x7 (Tm_refine_846110c0f2592ee2a4b4acc798b343d0 @u2 @x4)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x3))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e8825a46b375ed833a3906e11157e3c2.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(186,45-189,37); use=FStar.List.Tot.Base.fst(186,16-189,37)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e8825a46b375ed833a3906e11157e3c2.2))
      ;; def=FStar.List.Tot.Base.fst(186,45-189,37); use=FStar.List.Tot.Base.fst(186,16-189,37)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e8825a46b375ed833a3906e11157e3c2.3))
      ;; def=FStar.List.Tot.Base.fst(186,45-189,37); use=FStar.List.Tot.Base.fst(186,16-189,37)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_4127e922c3322db56b9f96d6179a3b7f @x3 @x4 @u1 @u2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e8825a46b375ed833a3906e11157e3c2.4))
      ;; def=FStar.List.Tot.Base.fst(186,45-189,37); use=FStar.List.Tot.Base.fst(186,16-189,37)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_4127e922c3322db56b9f96d6179a3b7f @x3 @x4 @u1 @u2))
          (HasType @x6 @x3))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e8825a46b375ed833a3906e11157e3c2.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e8825a46b375ed833a3906e11157e3c2 @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e8825a46b375ed833a3906e11157e3c2))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_e8825a46b375ed833a3906e11157e3c2))
(declare-fun FStar.List.Tot.Base.fold_left@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(187,8-187,17); use=FStar.List.Tot.Base.fst(187,8-187,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(187,8-187,17); use=FStar.List.Tot.Base.fst(187,8-187,17)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.fold_left@tok @u0 @u1) @x2) @x3) @x4)
         @x5)
        @x6)
       (FStar.List.Tot.Base.fold_left @u0 @u1 @x2 @x3 @x4 @x5 @x6))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.fold_left@tok @u0 @u1) @x2) @x3) @x4)
          @x5)
         @x6))
      :pattern ((FStar.List.Tot.Base.fold_left @u0 @u1 @x2 @x3 @x4 @x5 @x6))
      :qid token_correspondence_FStar.List.Tot.Base.fold_left.1))
    :pattern ((FStar.List.Tot.Base.fold_left@tok @u0 @u1))
    :qid token_correspondence_FStar.List.Tot.Base.fold_left))
  :named token_correspondence_FStar.List.Tot.Base.fold_left))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(187,8-187,17); use=FStar.List.Tot.Base.fst(187,8-187,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.List.Tot.Base.fold_left@tok @u0 @u1)
     (Tm_arrow_e8825a46b375ed833a3906e11157e3c2 @u0 @u1))
    :pattern ((FStar.List.Tot.Base.fold_left@tok @u0 @u1))
    :qid function_token_typing_FStar.List.Tot.Base.fold_left))
  :named function_token_typing_FStar.List.Tot.Base.fold_left))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(187,8-187,17); use=FStar.List.Tot.Base.fst(187,8-187,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_4127e922c3322db56b9f96d6179a3b7f @x2 @x3 @u0 @u1))
      (HasType @x5 @x2)
      (HasType @x6 (Tm_refine_846110c0f2592ee2a4b4acc798b343d0 @u1 @x3)))
     (HasType (FStar.List.Tot.Base.fold_left @u0 @u1 @x2 @x3 @x4 @x5 @x6) @x2))
    :pattern ((FStar.List.Tot.Base.fold_left @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.List.Tot.Base.fold_left))
  :named typing_FStar.List.Tot.Base.fold_left))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post 'a).
;   (forall (x: 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==> (forall (b: 'b) (b: Prims.list 'b). l == b :: b ==> b << l))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold_left’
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
       (HasType @x0 (Prims.pure_post uu___164 x_68f3b3d048174eef1ca27b0f8b4f43bc_2))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(187,26-189,37)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(187,26-189,37)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(187,26-189,37)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(187,26-189,37)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(187,22-187,23); use=FStar.List.Tot.Base.fst(187,32-187,33)
        (and
         ;; def=FStar.List.Tot.Base.fst(187,22-187,23); use=FStar.List.Tot.Base.fst(187,32-187,33)
         (not
          ;; def=FStar.List.Tot.Base.fst(187,22-187,23); use=FStar.List.Tot.Base.fst(187,32-187,33)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___163
            x_21922c05356e0680dd9fce44f82c0976_3
            x_e48e5d12675cb51f53e34b380ea24f6b_6)))
         ;; def=FStar.List.Tot.Base.fst(187,22-187,23); use=FStar.List.Tot.Base.fst(187,32-187,33)
         (not
          ;; def=FStar.List.Tot.Base.fst(187,22-187,23); use=FStar.List.Tot.Base.fst(187,32-187,33)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___163
            x_21922c05356e0680dd9fce44f82c0976_3
            x_e48e5d12675cb51f53e34b380ea24f6b_6))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(187,26-189,37)
        (not
         ;; def=FStar.List.Tot.Base.fst(187,22-187,23); use=FStar.List.Tot.Base.fst(187,32-187,33)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___163
           x_21922c05356e0680dd9fce44f82c0976_3
           x_e48e5d12675cb51f53e34b380ea24f6b_6)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(187,26-189,37)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_21922c05356e0680dd9fce44f82c0976_3)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(187,26-189,37)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___163 x_21922c05356e0680dd9fce44f82c0976_3))
               ;; def=FStar.List.Tot.Base.fst(187,22-189,10); use=FStar.List.Tot.Base.fst(187,32-189,10)
               (=
                x_e48e5d12675cb51f53e34b380ea24f6b_6
                (Prims.Cons uu___163 x_21922c05356e0680dd9fce44f82c0976_3 @x1 @x2)))
              ;; def=FStar.List.Tot.Base.fst(187,26-189,37); use=FStar.List.Tot.Base.fst(189,35-189,37)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(187,26-189,37); use=FStar.List.Tot.Base.fst(189,35-189,37)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(187,26-189,37); use=FStar.List.Tot.Base.fst(189,35-189,37)
                (Prims.precedes
                 uu___163
                 uu___163
                 (Prims.list uu___163 x_21922c05356e0680dd9fce44f82c0976_3)
                 (Prims.list uu___163 x_21922c05356e0680dd9fce44f82c0976_3)
                 @x2
                 x_e48e5d12675cb51f53e34b380ea24f6b_6))))
             :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.fold_left, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___190 () Universe)
; universe local constant
(declare-fun uu___189 () Universe)
; 'a : Type (Type)
(declare-fun x_df1c84791d8f22aab09d149b69897da8_2 () Term)
; binder_x_df1c84791d8f22aab09d149b69897da8_2
;;; Fact-ids: 
(assert
 (! (HasType x_df1c84791d8f22aab09d149b69897da8_2 (Tm_type uu___190))
  :named binder_x_df1c84791d8f22aab09d149b69897da8_2))
; 'b : Type (Type)
(declare-fun x_d3739b466a891c3d736f2b61703575e2_3 () Term)
; binder_x_d3739b466a891c3d736f2b61703575e2_3
;;; Fact-ids: 
(assert
 (! (HasType x_d3739b466a891c3d736f2b61703575e2_3 (Tm_type uu___189))
  :named binder_x_d3739b466a891c3d736f2b61703575e2_3))
; f : _: 'a -> _: 'b -> 'b (_: 'a -> _: 'b -> 'b)
(declare-fun x_5b81285404d8da6fe96d87c4b72e6503_4 () Term)
; _: 'a -> _: 'b -> 'b
(declare-fun Tm_arrow_1432efa710317d39de7a36f2a708cffd (Universe Universe) Term)
; kinding_Tm_arrow_1432efa710317d39de7a36f2a708cffd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_1432efa710317d39de7a36f2a708cffd @u0 @u1) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_1432efa710317d39de7a36f2a708cffd @u0 @u1) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_1432efa710317d39de7a36f2a708cffd))
  :named kinding_Tm_arrow_1432efa710317d39de7a36f2a708cffd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1432efa710317d39de7a36f2a708cffd @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_1432efa710317d39de7a36f2a708cffd @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_1432efa710317d39de7a36f2a708cffd))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_1432efa710317d39de7a36f2a708cffd))
; interpretation_Tm_arrow_1432efa710317d39de7a36f2a708cffd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1432efa710317d39de7a36f2a708cffd @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 x_df1c84791d8f22aab09d149b69897da8_2)
          (HasType @x4 x_d3739b466a891c3d736f2b61703575e2_3))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) x_d3739b466a891c3d736f2b61703575e2_3))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_1432efa710317d39de7a36f2a708cffd.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 x_df1c84791d8f22aab09d149b69897da8_2) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_1432efa710317d39de7a36f2a708cffd.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1432efa710317d39de7a36f2a708cffd @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_1432efa710317d39de7a36f2a708cffd))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_1432efa710317d39de7a36f2a708cffd))
; binder_x_5b81285404d8da6fe96d87c4b72e6503_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_5b81285404d8da6fe96d87c4b72e6503_4
   (Tm_arrow_1432efa710317d39de7a36f2a708cffd uu___190 uu___189))
  :named binder_x_5b81285404d8da6fe96d87c4b72e6503_4))
; l : Prims.list 'a (Prims.list 'a)
(declare-fun x_38f67bae6ce8e13ac0a61ceec3b6a291_5 () Term)
; binder_x_38f67bae6ce8e13ac0a61ceec3b6a291_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_38f67bae6ce8e13ac0a61ceec3b6a291_5
   (Prims.list uu___190 x_df1c84791d8f22aab09d149b69897da8_2))
  :named binder_x_38f67bae6ce8e13ac0a61ceec3b6a291_5))
; x : 'b ('b)
(declare-fun x_392c271dec60b053883aeb765a15be5d_6 () Term)
; binder_x_392c271dec60b053883aeb765a15be5d_6
;;; Fact-ids: 
(assert
 (! (HasType x_392c271dec60b053883aeb765a15be5d_6 x_d3739b466a891c3d736f2b61703575e2_3)
  :named binder_x_392c271dec60b053883aeb765a15be5d_6))
; _: 'a -> _: 'b -> 'b
(declare-fun Tm_arrow_074099188c180d8cce8e7f9a880a4b74 (Term Term Universe Universe) Term)
; kinding_Tm_arrow_074099188c180d8cce8e7f9a880a4b74
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(194,45-194,63); use=FStar.List.Tot.Base.fst(194,17-194,35)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
  :named kinding_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(194,45-194,63); use=FStar.List.Tot.Base.fst(194,17-194,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x2 @x3 @u4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x2 @x3 @u4 @u5)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
; interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(194,45-194,63); use=FStar.List.Tot.Base.fst(194,17-194,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(194,45-194,63); use=FStar.List.Tot.Base.fst(194,17-194,35)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(194,45-194,63); use=FStar.List.Tot.Base.fst(194,17-194,35)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
(declare-fun Tm_refine_f15d4b11fd28951ea06f0c2fc993a33d (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,21-197,38); use=FStar.List.Tot.Base.fst(195,21-197,38)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_f15d4b11fd28951ea06f0c2fc993a33d @u0 @u1 @x2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_refine_f15d4b11fd28951ea06f0c2fc993a33d @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :qid refinement_kinding_Tm_refine_f15d4b11fd28951ea06f0c2fc993a33d))
  :named refinement_kinding_Tm_refine_f15d4b11fd28951ea06f0c2fc993a33d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,21-197,38); use=FStar.List.Tot.Base.fst(195,21-197,38)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f15d4b11fd28951ea06f0c2fc993a33d @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x6)
      ;; def=FStar.List.Tot.Base.fst(195,21-197,38); use=FStar.List.Tot.Base.fst(195,21-197,38)
      ;; def=FStar.List.Tot.Base.fst(195,21-197,38); use=FStar.List.Tot.Base.fst(195,21-197,38)
      (or
       ;; def=FStar.List.Tot.Base.fst(195,27-197,38); use=FStar.List.Tot.Base.fst(195,27-197,38)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(195,27-197,38); use=FStar.List.Tot.Base.fst(195,27-197,38)
        (Prims.precedes
         @u2
         @u2
         (Prims.list @u2 @x4)
         (Prims.list @u2 x_df1c84791d8f22aab09d149b69897da8_2)
         @x5
         x_38f67bae6ce8e13ac0a61ceec3b6a291_5))
       ;; def=FStar.List.Tot.Base.fst(195,21-197,38); use=FStar.List.Tot.Base.fst(195,21-197,38)
       (and
        ;; def=FStar.List.Tot.Base.fst(195,21-195,22); use=FStar.List.Tot.Base.fst(195,21-195,22)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(195,21-195,22); use=FStar.List.Tot.Base.fst(195,21-195,22)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Prims.list @u2 @x4)
          (Prims.list @u2 x_df1c84791d8f22aab09d149b69897da8_2)
          @x5
          x_38f67bae6ce8e13ac0a61ceec3b6a291_5))
        ;; def=FStar.List.Tot.Base.fst(195,27-197,38); use=FStar.List.Tot.Base.fst(195,27-197,38)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(195,27-197,38); use=FStar.List.Tot.Base.fst(195,27-197,38)
         (Prims.precedes
          @u3
          @u3
          @x6
          x_d3739b466a891c3d736f2b61703575e2_3
          @x1
          x_392c271dec60b053883aeb765a15be5d_6))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_f15d4b11fd28951ea06f0c2fc993a33d @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_f15d4b11fd28951ea06f0c2fc993a33d))
  :named refinement_interpretation_Tm_refine_f15d4b11fd28951ea06f0c2fc993a33d))
; haseq for Tm_refine_f15d4b11fd28951ea06f0c2fc993a33d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,21-197,38); use=FStar.List.Tot.Base.fst(195,21-197,38)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u1 (Tm_refine_f15d4b11fd28951ea06f0c2fc993a33d @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u1 @x4)))
    :pattern
     ((Valid (Prims.hasEq @u1 (Tm_refine_f15d4b11fd28951ea06f0c2fc993a33d @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_f15d4b11fd28951ea06f0c2fc993a33d))
  :named haseqTm_refine_f15d4b11fd28951ea06f0c2fc993a33d))
(declare-fun FStar.List.Tot.Base.fold_right (Universe Universe Term Term Term Term Term) Term)


; _: (_: 'a -> _: 'b -> 'b) -> _: list 'a -> _: _: 'b{_ << l \/ _ === l /\ _ << x} -> 'b
(declare-fun Tm_arrow_768c0997420483fe0b992fd7307bf213 (Universe Universe) Term)
; kinding_Tm_arrow_768c0997420483fe0b992fd7307bf213
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(194,40-197,38); use=FStar.List.Tot.Base.fst(194,17-197,38)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_768c0997420483fe0b992fd7307bf213 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_768c0997420483fe0b992fd7307bf213 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_768c0997420483fe0b992fd7307bf213))
  :named kinding_Tm_arrow_768c0997420483fe0b992fd7307bf213))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(194,40-197,38); use=FStar.List.Tot.Base.fst(194,17-197,38)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_768c0997420483fe0b992fd7307bf213 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_768c0997420483fe0b992fd7307bf213 @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_768c0997420483fe0b992fd7307bf213))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_768c0997420483fe0b992fd7307bf213))
; interpretation_Tm_arrow_768c0997420483fe0b992fd7307bf213
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(194,40-197,38); use=FStar.List.Tot.Base.fst(194,17-197,38)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_768c0997420483fe0b992fd7307bf213 @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(194,40-197,38); use=FStar.List.Tot.Base.fst(194,17-197,38)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x3 @x4 @u1 @u2))
          (HasType @x6 (Prims.list @u1 @x3))
          (HasType @x7 (Tm_refine_f15d4b11fd28951ea06f0c2fc993a33d @u1 @u2 @x3 @x6 @x4)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x4))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_768c0997420483fe0b992fd7307bf213.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(194,40-197,38); use=FStar.List.Tot.Base.fst(194,17-197,38)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_768c0997420483fe0b992fd7307bf213.2))
      ;; def=FStar.List.Tot.Base.fst(194,40-197,38); use=FStar.List.Tot.Base.fst(194,17-197,38)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_768c0997420483fe0b992fd7307bf213.3))
      ;; def=FStar.List.Tot.Base.fst(194,40-197,38); use=FStar.List.Tot.Base.fst(194,17-197,38)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x3 @x4 @u1 @u2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_768c0997420483fe0b992fd7307bf213.4))
      ;; def=FStar.List.Tot.Base.fst(194,40-197,38); use=FStar.List.Tot.Base.fst(194,17-197,38)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x3 @x4 @u1 @u2))
          (HasType @x6 (Prims.list @u1 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_768c0997420483fe0b992fd7307bf213.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_768c0997420483fe0b992fd7307bf213 @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_768c0997420483fe0b992fd7307bf213))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_768c0997420483fe0b992fd7307bf213))
(declare-fun FStar.List.Tot.Base.fold_right@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,8-195,18); use=FStar.List.Tot.Base.fst(195,8-195,18)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(195,8-195,18); use=FStar.List.Tot.Base.fst(195,8-195,18)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.fold_right@tok @u0 @u1) @x2) @x3) @x4)
         @x5)
        @x6)
       (FStar.List.Tot.Base.fold_right @u0 @u1 @x2 @x3 @x4 @x5 @x6))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.fold_right@tok @u0 @u1) @x2) @x3) @x4)
          @x5)
         @x6))
      :pattern ((FStar.List.Tot.Base.fold_right @u0 @u1 @x2 @x3 @x4 @x5 @x6))
      :qid token_correspondence_FStar.List.Tot.Base.fold_right.1))
    :pattern ((FStar.List.Tot.Base.fold_right@tok @u0 @u1))
    :qid token_correspondence_FStar.List.Tot.Base.fold_right))
  :named token_correspondence_FStar.List.Tot.Base.fold_right))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,8-195,18); use=FStar.List.Tot.Base.fst(195,8-195,18)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.List.Tot.Base.fold_right@tok @u0 @u1)
     (Tm_arrow_768c0997420483fe0b992fd7307bf213 @u0 @u1))
    :pattern ((FStar.List.Tot.Base.fold_right@tok @u0 @u1))
    :qid function_token_typing_FStar.List.Tot.Base.fold_right))
  :named function_token_typing_FStar.List.Tot.Base.fold_right))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,8-195,18); use=FStar.List.Tot.Base.fst(195,8-195,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x2 @x3 @u0 @u1))
      (HasType @x5 (Prims.list @u0 @x2))
      (HasType @x6 (Tm_refine_f15d4b11fd28951ea06f0c2fc993a33d @u0 @u1 @x2 @x5 @x3)))
     (HasType (FStar.List.Tot.Base.fold_right @u0 @u1 @x2 @x3 @x4 @x5 @x6) @x3))
    :pattern ((FStar.List.Tot.Base.fold_right @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.List.Tot.Base.fold_right))
  :named typing_FStar.List.Tot.Base.fold_right))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post 'b).
;   (forall (x: 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==> (forall (b: 'a) (b: Prims.list 'a). l == b :: b ==> b << l \/ b === l /\ x << x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold_right’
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
       (HasType @x0 (Prims.pure_post uu___189 x_d3739b466a891c3d736f2b61703575e2_3))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(195,27-197,38)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(195,27-197,38)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(195,27-197,38)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(195,27-197,38)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(195,21-195,22); use=FStar.List.Tot.Base.fst(195,33-195,34)
        (and
         ;; def=FStar.List.Tot.Base.fst(195,21-195,22); use=FStar.List.Tot.Base.fst(195,33-195,34)
         (not
          ;; def=FStar.List.Tot.Base.fst(195,21-195,22); use=FStar.List.Tot.Base.fst(195,33-195,34)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___190
            x_df1c84791d8f22aab09d149b69897da8_2
            x_38f67bae6ce8e13ac0a61ceec3b6a291_5)))
         ;; def=FStar.List.Tot.Base.fst(195,21-195,22); use=FStar.List.Tot.Base.fst(195,33-195,34)
         (not
          ;; def=FStar.List.Tot.Base.fst(195,21-195,22); use=FStar.List.Tot.Base.fst(195,33-195,34)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___190
            x_df1c84791d8f22aab09d149b69897da8_2
            x_38f67bae6ce8e13ac0a61ceec3b6a291_5))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(195,27-197,38)
        (not
         ;; def=FStar.List.Tot.Base.fst(195,21-195,22); use=FStar.List.Tot.Base.fst(195,33-195,34)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___190
           x_df1c84791d8f22aab09d149b69897da8_2
           x_38f67bae6ce8e13ac0a61ceec3b6a291_5)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(195,27-197,38)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_df1c84791d8f22aab09d149b69897da8_2)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(195,27-197,38)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___190 x_df1c84791d8f22aab09d149b69897da8_2))
               ;; def=FStar.List.Tot.Base.fst(195,21-197,10); use=FStar.List.Tot.Base.fst(195,33-197,10)
               (=
                x_38f67bae6ce8e13ac0a61ceec3b6a291_5
                (Prims.Cons uu___190 x_df1c84791d8f22aab09d149b69897da8_2 @x1 @x2)))
              ;; def=FStar.List.Tot.Base.fst(195,21-197,38); use=FStar.List.Tot.Base.fst(197,36-197,37)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(195,27-197,38); use=FStar.List.Tot.Base.fst(197,36-197,37)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(195,27-197,38); use=FStar.List.Tot.Base.fst(197,36-197,37)
                (Prims.precedes
                 uu___190
                 uu___190
                 (Prims.list uu___190 x_df1c84791d8f22aab09d149b69897da8_2)
                 (Prims.list uu___190 x_df1c84791d8f22aab09d149b69897da8_2)
                 @x2
                 x_38f67bae6ce8e13ac0a61ceec3b6a291_5))
               ;; def=FStar.List.Tot.Base.fst(195,21-197,38); use=FStar.List.Tot.Base.fst(197,36-197,37)
               (and
                ;; def=FStar.List.Tot.Base.fst(195,21-195,22); use=FStar.List.Tot.Base.fst(197,36-197,37)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(195,21-195,22); use=FStar.List.Tot.Base.fst(197,36-197,37)
                 (Prims.op_Equals_Equals_Equals
                  uu___190
                  (Prims.list uu___190 x_df1c84791d8f22aab09d149b69897da8_2)
                  (Prims.list uu___190 x_df1c84791d8f22aab09d149b69897da8_2)
                  @x2
                  x_38f67bae6ce8e13ac0a61ceec3b6a291_5))
                ;; def=FStar.List.Tot.Base.fst(195,27-197,38); use=FStar.List.Tot.Base.fst(197,36-197,37)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(195,27-197,38); use=FStar.List.Tot.Base.fst(197,36-197,37)
                 (Prims.precedes
                  uu___189
                  uu___189
                  x_d3739b466a891c3d736f2b61703575e2_3
                  x_d3739b466a891c3d736f2b61703575e2_3
                  x_392c271dec60b053883aeb765a15be5d_6
                  x_392c271dec60b053883aeb765a15be5d_6)))))
             :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.fold_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___251 () Universe)
; universe local constant
(declare-fun uu___250 () Universe)
; a : Type (Type)
(declare-fun x_1d82e76ebbe3315024ccc74fbf58a1e2_2 () Term)
; binder_x_1d82e76ebbe3315024ccc74fbf58a1e2_2
;;; Fact-ids: 
(assert
 (! (HasType x_1d82e76ebbe3315024ccc74fbf58a1e2_2 (Tm_type uu___251))
  :named binder_x_1d82e76ebbe3315024ccc74fbf58a1e2_2))
; b : Type (Type)
(declare-fun x_a8ce047eb8243e8d30f01183608ee78d_3 () Term)
; binder_x_a8ce047eb8243e8d30f01183608ee78d_3
;;; Fact-ids: 
(assert
 (! (HasType x_a8ce047eb8243e8d30f01183608ee78d_3 (Tm_type uu___250))
  :named binder_x_a8ce047eb8243e8d30f01183608ee78d_3))
; l : Prims.list a (Prims.list a)
(declare-fun x_527d357e1610bdd0ff8ae3ac67b67977_4 () Term)
; binder_x_527d357e1610bdd0ff8ae3ac67b67977_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_527d357e1610bdd0ff8ae3ac67b67977_4
   (Prims.list uu___251 x_1d82e76ebbe3315024ccc74fbf58a1e2_2))
  :named binder_x_527d357e1610bdd0ff8ae3ac67b67977_4))
; f : _: a -> _: b -> Prims.GTot b (_: a -> _: b -> Prims.GTot b)
(declare-fun x_adcc6d77e191d71365c183f620e208ce_5 () Term)
; _: a -> _: b -> Prims.GTot b
(declare-fun Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd (Universe Universe) Term)
; kinding_Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,26-201,37); use=FStar.List.Tot.Base.fst(201,58-201,74)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd @u0 @u1) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd @u0 @u1) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd))
  :named kinding_Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,26-201,37); use=FStar.List.Tot.Base.fst(201,58-201,74)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd))
  :named FStar.List.Tot.Base_pre_typing_Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd))
; interpretation_Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,26-201,37); use=FStar.List.Tot.Base.fst(201,58-201,74)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(201,26-201,37); use=FStar.List.Tot.Base.fst(201,58-201,74)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 x_1d82e76ebbe3315024ccc74fbf58a1e2_2)
          (HasType @x4 x_a8ce047eb8243e8d30f01183608ee78d_3))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) x_a8ce047eb8243e8d30f01183608ee78d_3))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd))
  :named FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd))
; binder_x_adcc6d77e191d71365c183f620e208ce_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_adcc6d77e191d71365c183f620e208ce_5
   (Tm_ghost_arrow_e0f27f559635a92bb7f755544f5c4bbd uu___251 uu___250))
  :named binder_x_adcc6d77e191d71365c183f620e208ce_5))
; x : b (b)
(declare-fun x_b2aa2d42dff7cd79ce38ec83527caeea_6 () Term)
; binder_x_b2aa2d42dff7cd79ce38ec83527caeea_6
;;; Fact-ids: 
(assert
 (! (HasType x_b2aa2d42dff7cd79ce38ec83527caeea_6 x_a8ce047eb8243e8d30f01183608ee78d_3)
  :named binder_x_b2aa2d42dff7cd79ce38ec83527caeea_6))
; _: a -> _: b -> Prims.GTot b
(declare-fun Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 (Term Term Universe Universe) Term)
; kinding_Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,26-201,37); use=FStar.List.Tot.Base.fst(201,58-201,74)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x0 @x1 @u2 @u3)
     (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x0 @x1 @u2 @u3)
       (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3))
  :named kinding_Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,26-201,37); use=FStar.List.Tot.Base.fst(201,58-201,74)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x2 @x3 @u4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x2 @x3 @u4 @u5)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3))
  :named FStar.List.Tot.Base_pre_typing_Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3))
; interpretation_Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,26-201,37); use=FStar.List.Tot.Base.fst(201,58-201,74)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(201,26-201,37); use=FStar.List.Tot.Base.fst(201,58-201,74)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3))
  :named FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3))
(declare-fun Tm_refine_cca23baf7a9c27cada25d58f38cdf90d (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,45-205,45); use=FStar.List.Tot.Base.fst(201,45-205,45)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_cca23baf7a9c27cada25d58f38cdf90d @u0 @u1 @x2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_refine_cca23baf7a9c27cada25d58f38cdf90d @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :qid refinement_kinding_Tm_refine_cca23baf7a9c27cada25d58f38cdf90d))
  :named refinement_kinding_Tm_refine_cca23baf7a9c27cada25d58f38cdf90d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,45-205,45); use=FStar.List.Tot.Base.fst(201,45-205,45)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cca23baf7a9c27cada25d58f38cdf90d @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x6)
      ;; def=FStar.List.Tot.Base.fst(201,45-205,45); use=FStar.List.Tot.Base.fst(201,45-205,45)
      ;; def=FStar.List.Tot.Base.fst(201,45-205,45); use=FStar.List.Tot.Base.fst(201,45-205,45)
      (or
       ;; def=FStar.List.Tot.Base.fst(203,4-205,45); use=FStar.List.Tot.Base.fst(203,4-205,45)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(203,4-205,45); use=FStar.List.Tot.Base.fst(203,4-205,45)
        (Prims.precedes
         @u2
         @u2
         (Prims.list @u2 @x4)
         (Prims.list @u2 x_1d82e76ebbe3315024ccc74fbf58a1e2_2)
         @x5
         x_527d357e1610bdd0ff8ae3ac67b67977_4))
       ;; def=FStar.List.Tot.Base.fst(201,45-205,45); use=FStar.List.Tot.Base.fst(201,45-205,45)
       (and
        ;; def=FStar.List.Tot.Base.fst(201,45-201,46); use=FStar.List.Tot.Base.fst(201,45-201,46)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(201,45-201,46); use=FStar.List.Tot.Base.fst(201,45-201,46)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Prims.list @u2 @x4)
          (Prims.list @u2 x_1d82e76ebbe3315024ccc74fbf58a1e2_2)
          @x5
          x_527d357e1610bdd0ff8ae3ac67b67977_4))
        ;; def=FStar.List.Tot.Base.fst(203,4-205,45); use=FStar.List.Tot.Base.fst(203,4-205,45)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(203,4-205,45); use=FStar.List.Tot.Base.fst(203,4-205,45)
         (Prims.precedes
          @u3
          @u3
          @x6
          x_a8ce047eb8243e8d30f01183608ee78d_3
          @x1
          x_b2aa2d42dff7cd79ce38ec83527caeea_6))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_cca23baf7a9c27cada25d58f38cdf90d @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_cca23baf7a9c27cada25d58f38cdf90d))
  :named refinement_interpretation_Tm_refine_cca23baf7a9c27cada25d58f38cdf90d))
; haseq for Tm_refine_cca23baf7a9c27cada25d58f38cdf90d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,45-205,45); use=FStar.List.Tot.Base.fst(201,45-205,45)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u1 (Tm_refine_cca23baf7a9c27cada25d58f38cdf90d @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u1 @x4)))
    :pattern
     ((Valid (Prims.hasEq @u1 (Tm_refine_cca23baf7a9c27cada25d58f38cdf90d @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_cca23baf7a9c27cada25d58f38cdf90d))
  :named haseqTm_refine_cca23baf7a9c27cada25d58f38cdf90d))
(declare-fun FStar.List.Tot.Base.fold_right_gtot (Universe Universe Term Term Term Term Term) Term)


; l: list a -> f: (_: a -> _: b -> Prims.GTot b) -> x: b{l << l \/ l === l /\ x << x} -> Prims.GTot b
(declare-fun Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d (Universe Universe) Term)
; kinding_Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,26-205,45); use=FStar.List.Tot.Base.fst(201,28-205,45)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d))
  :named kinding_Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,26-205,45); use=FStar.List.Tot.Base.fst(201,28-205,45)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d @u2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d))
  :named FStar.List.Tot.Base_pre_typing_Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d))
; interpretation_Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,26-205,45); use=FStar.List.Tot.Base.fst(201,28-205,45)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d @u1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(201,26-205,45); use=FStar.List.Tot.Base.fst(201,28-205,45)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Prims.list @u1 @x3))
          (HasType @x6 (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x3 @x4 @u1 @u2))
          (HasType @x7 (Tm_refine_cca23baf7a9c27cada25d58f38cdf90d @u1 @u2 @x3 @x5 @x4)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x4))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7))
        :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(201,26-205,45); use=FStar.List.Tot.Base.fst(201,28-205,45)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d.2))
      ;; def=FStar.List.Tot.Base.fst(201,26-205,45); use=FStar.List.Tot.Base.fst(201,28-205,45)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d.3))
      ;; def=FStar.List.Tot.Base.fst(201,26-205,45); use=FStar.List.Tot.Base.fst(201,28-205,45)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Prims.list @u1 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d.4))))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d @u1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d))
  :named FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d))
(declare-fun FStar.List.Tot.Base.fold_right_gtot@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,8-201,23); use=FStar.List.Tot.Base.fst(201,8-201,23)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(201,8-201,23); use=FStar.List.Tot.Base.fst(201,8-201,23)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.fold_right_gtot@tok @u0 @u1) @x2) @x3) @x4)
         @x5)
        @x6)
       (FStar.List.Tot.Base.fold_right_gtot @u0 @u1 @x2 @x3 @x4 @x5 @x6))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.fold_right_gtot@tok @u0 @u1) @x2) @x3) @x4)
          @x5)
         @x6))
      :pattern ((FStar.List.Tot.Base.fold_right_gtot @u0 @u1 @x2 @x3 @x4 @x5 @x6))
      :qid token_correspondence_FStar.List.Tot.Base.fold_right_gtot.1))
    :pattern ((FStar.List.Tot.Base.fold_right_gtot@tok @u0 @u1))
    :qid token_correspondence_FStar.List.Tot.Base.fold_right_gtot))
  :named token_correspondence_FStar.List.Tot.Base.fold_right_gtot))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,8-201,23); use=FStar.List.Tot.Base.fst(201,8-201,23)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.List.Tot.Base.fold_right_gtot@tok @u0 @u1)
     (Tm_ghost_arrow_76aa484eff6ec759b040fb78a8300b1d @u0 @u1))
    :pattern ((FStar.List.Tot.Base.fold_right_gtot@tok @u0 @u1))
    :qid function_token_typing_FStar.List.Tot.Base.fold_right_gtot))
  :named function_token_typing_FStar.List.Tot.Base.fold_right_gtot))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,8-201,23); use=FStar.List.Tot.Base.fst(201,8-201,23)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Prims.list @u0 @x2))
      (HasType @x5 (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x2 @x3 @u0 @u1))
      (HasType @x6 (Tm_refine_cca23baf7a9c27cada25d58f38cdf90d @u0 @u1 @x2 @x4 @x3)))
     (HasType (FStar.List.Tot.Base.fold_right_gtot @u0 @u1 @x2 @x3 @x4 @x5 @x6) @x3))
    :pattern ((FStar.List.Tot.Base.fold_right_gtot @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.List.Tot.Base.fold_right_gtot))
  :named typing_FStar.List.Tot.Base.fold_right_gtot))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post b).
;   (forall (x: b). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==> (forall (b: a) (b: Prims.list a). l == b :: b ==> b << l \/ b === l /\ x << x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold_right_gtot’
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
       (HasType @x0 (Prims.pure_post uu___250 x_a8ce047eb8243e8d30f01183608ee78d_3))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(203,4-205,45)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(203,4-205,45)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(203,4-205,45)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(203,4-205,45)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(201,45-201,46); use=FStar.List.Tot.Base.fst(203,10-203,11)
        (and
         ;; def=FStar.List.Tot.Base.fst(201,45-201,46); use=FStar.List.Tot.Base.fst(203,10-203,11)
         (not
          ;; def=FStar.List.Tot.Base.fst(201,45-201,46); use=FStar.List.Tot.Base.fst(203,10-203,11)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___251
            x_1d82e76ebbe3315024ccc74fbf58a1e2_2
            x_527d357e1610bdd0ff8ae3ac67b67977_4)))
         ;; def=FStar.List.Tot.Base.fst(201,45-201,46); use=FStar.List.Tot.Base.fst(203,10-203,11)
         (not
          ;; def=FStar.List.Tot.Base.fst(201,45-201,46); use=FStar.List.Tot.Base.fst(203,10-203,11)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___251
            x_1d82e76ebbe3315024ccc74fbf58a1e2_2
            x_527d357e1610bdd0ff8ae3ac67b67977_4))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(203,4-205,45)
        (not
         ;; def=FStar.List.Tot.Base.fst(201,45-201,46); use=FStar.List.Tot.Base.fst(203,10-203,11)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___251
           x_1d82e76ebbe3315024ccc74fbf58a1e2_2
           x_527d357e1610bdd0ff8ae3ac67b67977_4)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(203,4-205,45)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_1d82e76ebbe3315024ccc74fbf58a1e2_2)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(203,4-205,45)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___251 x_1d82e76ebbe3315024ccc74fbf58a1e2_2))
               ;; def=FStar.List.Tot.Base.fst(201,45-205,12); use=FStar.List.Tot.Base.fst(203,10-205,12)
               (=
                x_527d357e1610bdd0ff8ae3ac67b67977_4
                (Prims.Cons uu___251 x_1d82e76ebbe3315024ccc74fbf58a1e2_2 @x1 @x2)))
              ;; def=FStar.List.Tot.Base.fst(201,45-205,45); use=FStar.List.Tot.Base.fst(205,43-205,44)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(203,4-205,45); use=FStar.List.Tot.Base.fst(205,43-205,44)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(203,4-205,45); use=FStar.List.Tot.Base.fst(205,43-205,44)
                (Prims.precedes
                 uu___251
                 uu___251
                 (Prims.list uu___251 x_1d82e76ebbe3315024ccc74fbf58a1e2_2)
                 (Prims.list uu___251 x_1d82e76ebbe3315024ccc74fbf58a1e2_2)
                 @x2
                 x_527d357e1610bdd0ff8ae3ac67b67977_4))
               ;; def=FStar.List.Tot.Base.fst(201,45-205,45); use=FStar.List.Tot.Base.fst(205,43-205,44)
               (and
                ;; def=FStar.List.Tot.Base.fst(201,45-201,46); use=FStar.List.Tot.Base.fst(205,43-205,44)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(201,45-201,46); use=FStar.List.Tot.Base.fst(205,43-205,44)
                 (Prims.op_Equals_Equals_Equals
                  uu___251
                  (Prims.list uu___251 x_1d82e76ebbe3315024ccc74fbf58a1e2_2)
                  (Prims.list uu___251 x_1d82e76ebbe3315024ccc74fbf58a1e2_2)
                  @x2
                  x_527d357e1610bdd0ff8ae3ac67b67977_4))
                ;; def=FStar.List.Tot.Base.fst(203,4-205,45); use=FStar.List.Tot.Base.fst(205,43-205,44)
                (Valid
                 ;; def=FStar.List.Tot.Base.fst(203,4-205,45); use=FStar.List.Tot.Base.fst(205,43-205,44)
                 (Prims.precedes
                  uu___250
                  uu___250
                  x_a8ce047eb8243e8d30f01183608ee78d_3
                  x_a8ce047eb8243e8d30f01183608ee78d_3
                  x_b2aa2d42dff7cd79ce38ec83527caeea_6
                  x_b2aa2d42dff7cd79ce38ec83527caeea_6)))))
             :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.fold_right_gtot, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.Pervasives.Native.Mktuple2 (Universe Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@_b (Term) Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple2 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 132)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple2
    (FStar.Pervasives.Native.Mktuple2_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple2_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_2 __@x0)))))
; Assumption: FStar.Pervasives.Native.tuple2__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_type @u1))
        (Valid (Prims.hasEq @u0 @x2))
        (Valid (Prims.hasEq @u1 @x3)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
      :qid assumption_FStar.Pervasives.Native.tuple2__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.tuple2__uu___haseq))
  :named assumption_FStar.Pervasives.Native.tuple2__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 132 (Term_constr_id (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple2))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple2))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 125 (Term_constr_id (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple2))
  :named constructor_distinct_FStar.Pervasives.Native.tuple2))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x7)
      (HasTypeFuel @u0 @x6 @x8)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple2))
  :named data_elim_FStar.Pervasives.Native.Mktuple2))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x3)
      (HasTypeFuel @u0 @x6 @x4))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple2@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple2@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
     (and
      (is-FStar.Pervasives.Native.Mktuple2 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple2_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple2_@1 @x1))
      (= @x4 (FStar.Pervasives.Native.Mktuple2_@_a @x1))
      (= @x5 (FStar.Pervasives.Native.Mktuple2_@_b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple2))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple2))
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple2@tok @u0 @u1))
     :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
     :qid kinding_FStar.Pervasives.Native.tuple2@tok))
   ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2))
     :qid kinding_FStar.Pervasives.Native.tuple2@tok.1))
   ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Pervasives.Native.tuple2@tok.2)))
  :named kinding_FStar.Pervasives.Native.tuple2@tok))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.Mktuple2_@_1 @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple2_@_1))
  :named proj_equation_FStar.Pervasives.Native.Mktuple2_@_1))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.Mktuple2_@_2 @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple2_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple2_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@0 (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @u0)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@1 (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @u1)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@_1
      (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @x4)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@_2
      (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @x5)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@_a
      (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @x2)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@_b
      (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @x3)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@_b))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple2))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple2))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2) @x3)
     (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Pervasives.Native.tuple2@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple2@tok))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
(push) ;; push{1
; universe local constant
(declare-fun uu___357 () Universe)
; universe local constant
(declare-fun uu___356 () Universe)
; universe local constant
(declare-fun uu___355 () Universe)
; 'a : Type (Type)
(declare-fun x_9b947f88f65857eca56e7e498f266b41_3 () Term)
; binder_x_9b947f88f65857eca56e7e498f266b41_3
;;; Fact-ids: 
(assert
 (! (HasType x_9b947f88f65857eca56e7e498f266b41_3 (Tm_type uu___357))
  :named binder_x_9b947f88f65857eca56e7e498f266b41_3))
; 'b : Type (Type)
(declare-fun x_9e0d6360c99322ee6d9c13978503a22f_4 () Term)
; binder_x_9e0d6360c99322ee6d9c13978503a22f_4
;;; Fact-ids: 
(assert
 (! (HasType x_9e0d6360c99322ee6d9c13978503a22f_4 (Tm_type uu___356))
  :named binder_x_9e0d6360c99322ee6d9c13978503a22f_4))
; 'c : Type (Type)
(declare-fun x_73930a6413f24260b2f1af6d44e5ef2a_5 () Term)
; binder_x_73930a6413f24260b2f1af6d44e5ef2a_5
;;; Fact-ids: 
(assert
 (! (HasType x_73930a6413f24260b2f1af6d44e5ef2a_5 (Tm_type uu___355))
  :named binder_x_73930a6413f24260b2f1af6d44e5ef2a_5))
; f : _: 'a -> _: 'b -> _: 'c -> 'a (_: 'a -> _: 'b -> _: 'c -> 'a)
(declare-fun x_18d52df1945f180031182a86935738eb_6 () Term)
; _: 'a -> _: 'b -> _: 'c -> 'a
(declare-fun Tm_arrow_8875d2224f4ab22fdef31dc323f50234 (Universe Universe Universe) Term)
; kinding_Tm_arrow_8875d2224f4ab22fdef31dc323f50234
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(218,19-218,20); use=FStar.List.Tot.Base.fst(218,19-218,20)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_8875d2224f4ab22fdef31dc323f50234 @u0 @u1 @u2)
     (Tm_type (U_max (U_max @u2 @u0) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_8875d2224f4ab22fdef31dc323f50234 @u0 @u1 @u2)
       (Tm_type (U_max (U_max @u2 @u0) @u1))))
    :qid kinding_Tm_arrow_8875d2224f4ab22fdef31dc323f50234))
  :named kinding_Tm_arrow_8875d2224f4ab22fdef31dc323f50234))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(218,19-218,20); use=FStar.List.Tot.Base.fst(218,19-218,20)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_8875d2224f4ab22fdef31dc323f50234 @u2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_8875d2224f4ab22fdef31dc323f50234 @u2 @u3 @u4)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_8875d2224f4ab22fdef31dc323f50234))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_8875d2224f4ab22fdef31dc323f50234))
; interpretation_Tm_arrow_8875d2224f4ab22fdef31dc323f50234
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(218,19-218,20); use=FStar.List.Tot.Base.fst(218,19-218,20)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8875d2224f4ab22fdef31dc323f50234 @u1 @u2 @u3))
     (and
      ;; def=FStar.List.Tot.Base.fst(218,19-218,20); use=FStar.List.Tot.Base.fst(218,19-218,20)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 x_9b947f88f65857eca56e7e498f266b41_3)
          (HasType @x5 x_9e0d6360c99322ee6d9c13978503a22f_4)
          (HasType @x6 x_73930a6413f24260b2f1af6d44e5ef2a_5))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) x_9b947f88f65857eca56e7e498f266b41_3))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_8875d2224f4ab22fdef31dc323f50234.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(218,19-218,20); use=FStar.List.Tot.Base.fst(218,19-218,20)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 x_9b947f88f65857eca56e7e498f266b41_3) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_8875d2224f4ab22fdef31dc323f50234.2))
      ;; def=FStar.List.Tot.Base.fst(218,19-218,20); use=FStar.List.Tot.Base.fst(218,19-218,20)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 x_9b947f88f65857eca56e7e498f266b41_3)
          (HasType @x5 x_9e0d6360c99322ee6d9c13978503a22f_4))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_8875d2224f4ab22fdef31dc323f50234.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8875d2224f4ab22fdef31dc323f50234 @u1 @u2 @u3)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_8875d2224f4ab22fdef31dc323f50234))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_8875d2224f4ab22fdef31dc323f50234))
; binder_x_18d52df1945f180031182a86935738eb_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_18d52df1945f180031182a86935738eb_6
   (Tm_arrow_8875d2224f4ab22fdef31dc323f50234 uu___357 uu___356 uu___355))
  :named binder_x_18d52df1945f180031182a86935738eb_6))
; accu : 'a ('a)
(declare-fun x_655b63edc8bf940a6a018de079280e4c_7 () Term)
; binder_x_655b63edc8bf940a6a018de079280e4c_7
;;; Fact-ids: 
(assert
 (! (HasType x_655b63edc8bf940a6a018de079280e4c_7 x_9b947f88f65857eca56e7e498f266b41_3)
  :named binder_x_655b63edc8bf940a6a018de079280e4c_7))
; l1 : Prims.list 'b (Prims.list 'b)
(declare-fun x_3383e5d10ade315aac0be4c0031f5a60_8 () Term)
; binder_x_3383e5d10ade315aac0be4c0031f5a60_8
;;; Fact-ids: 
(assert
 (! (HasType
   x_3383e5d10ade315aac0be4c0031f5a60_8
   (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4))
  :named binder_x_3383e5d10ade315aac0be4c0031f5a60_8))
; l2 : Prims.list 'c (Prims.list 'c)
(declare-fun x_50d7ffb39dfb905c6431f2975201f0cd_9 () Term)
; binder_x_50d7ffb39dfb905c6431f2975201f0cd_9
;;; Fact-ids: 
(assert
 (! (HasType
   x_50d7ffb39dfb905c6431f2975201f0cd_9
   (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5))
  :named binder_x_50d7ffb39dfb905c6431f2975201f0cd_9))
; _: 'a -> _: 'b -> _: 'c -> 'a
(declare-fun
 Tm_arrow_1926ae4fc97900e0055fb298ee891203
 (Term Term Term Universe Universe Universe)
 Term)
; kinding_Tm_arrow_1926ae4fc97900e0055fb298ee891203
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(216,69-217,9); use=FStar.List.Tot.Base.fst(216,20-216,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (Tm_arrow_1926ae4fc97900e0055fb298ee891203 @x0 @x1 @x2 @u3 @u4 @u5)
     (Tm_type (U_max (U_max @u5 @u3) @u4)))
    :pattern
     ((HasType
       (Tm_arrow_1926ae4fc97900e0055fb298ee891203 @x0 @x1 @x2 @u3 @u4 @u5)
       (Tm_type (U_max (U_max @u5 @u3) @u4))))
    :qid kinding_Tm_arrow_1926ae4fc97900e0055fb298ee891203))
  :named kinding_Tm_arrow_1926ae4fc97900e0055fb298ee891203))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(216,69-217,9); use=FStar.List.Tot.Base.fst(216,20-216,44)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1926ae4fc97900e0055fb298ee891203 @x2 @x3 @x4 @u5 @u6 @u7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_1926ae4fc97900e0055fb298ee891203 @x2 @x3 @x4 @u5 @u6 @u7)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_1926ae4fc97900e0055fb298ee891203))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_1926ae4fc97900e0055fb298ee891203))
; interpretation_Tm_arrow_1926ae4fc97900e0055fb298ee891203
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(216,69-217,9); use=FStar.List.Tot.Base.fst(216,20-216,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe) (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1926ae4fc97900e0055fb298ee891203 @x1 @x2 @x3 @u4 @u5 @u6))
     (and
      ;; def=FStar.List.Tot.Base.fst(216,69-217,9); use=FStar.List.Tot.Base.fst(216,20-216,44)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x7 @x1) (HasType @x8 @x2) (HasType @x9 @x3))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x1))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_1926ae4fc97900e0055fb298ee891203.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(216,69-217,9); use=FStar.List.Tot.Base.fst(216,20-216,44)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 @x1) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_1926ae4fc97900e0055fb298ee891203.2))
      ;; def=FStar.List.Tot.Base.fst(216,69-217,9); use=FStar.List.Tot.Base.fst(216,20-216,44)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 @x1) (HasType @x8 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_1926ae4fc97900e0055fb298ee891203.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1926ae4fc97900e0055fb298ee891203 @x1 @x2 @x3 @u4 @u5 @u6)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_1926ae4fc97900e0055fb298ee891203))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_1926ae4fc97900e0055fb298ee891203))
(declare-fun Tm_refine_d1c275810f13f50af461decff0047341 (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(216,76-221,57); use=FStar.List.Tot.Base.fst(216,76-221,57)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_d1c275810f13f50af461decff0047341 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_d1c275810f13f50af461decff0047341 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d1c275810f13f50af461decff0047341))
  :named refinement_kinding_Tm_refine_d1c275810f13f50af461decff0047341))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(216,76-221,57); use=FStar.List.Tot.Base.fst(216,76-221,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d1c275810f13f50af461decff0047341 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x6))
      ;; def=FStar.List.Tot.Base.fst(219,2-221,57); use=FStar.List.Tot.Base.fst(219,2-221,57)
      ;; def=FStar.List.Tot.Base.fst(219,2-221,57); use=FStar.List.Tot.Base.fst(219,2-221,57)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(219,2-221,57); use=FStar.List.Tot.Base.fst(219,2-221,57)
       (Prims.precedes
        @u3
        @u3
        (Prims.list @u3 @x4)
        (Prims.list @u3 x_9e0d6360c99322ee6d9c13978503a22f_4)
        @x5
        x_3383e5d10ade315aac0be4c0031f5a60_8))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d1c275810f13f50af461decff0047341 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_d1c275810f13f50af461decff0047341))
  :named refinement_interpretation_Tm_refine_d1c275810f13f50af461decff0047341))
; haseq for Tm_refine_d1c275810f13f50af461decff0047341
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(216,76-221,57); use=FStar.List.Tot.Base.fst(216,76-221,57)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d1c275810f13f50af461decff0047341 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x4))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_d1c275810f13f50af461decff0047341 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_d1c275810f13f50af461decff0047341))
  :named haseqTm_refine_d1c275810f13f50af461decff0047341))
(declare-fun
 FStar.List.Tot.Base.fold_left2
 (Universe Universe Universe Term Term Term Term Term Term Term)
 Term)


(declare-fun Tm_refine_1beffe912596dc83b48985ca4cab6fb9 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(217,7-217,9); use=FStar.List.Tot.Base.fst(217,7-217,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_1beffe912596dc83b48985ca4cab6fb9 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1beffe912596dc83b48985ca4cab6fb9 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1beffe912596dc83b48985ca4cab6fb9))
  :named refinement_kinding_Tm_refine_1beffe912596dc83b48985ca4cab6fb9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(217,7-217,9); use=FStar.List.Tot.Base.fst(217,7-217,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1beffe912596dc83b48985ca4cab6fb9 @u2 @x3))
     (HasTypeFuel @u0 @x1 @x3))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1beffe912596dc83b48985ca4cab6fb9 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_1beffe912596dc83b48985ca4cab6fb9))
  :named refinement_interpretation_Tm_refine_1beffe912596dc83b48985ca4cab6fb9))
; haseq for Tm_refine_1beffe912596dc83b48985ca4cab6fb9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(217,7-217,9); use=FStar.List.Tot.Base.fst(217,7-217,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1beffe912596dc83b48985ca4cab6fb9 @u0 @x1)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_1beffe912596dc83b48985ca4cab6fb9 @u0 @x1))))
    :qid haseqTm_refine_1beffe912596dc83b48985ca4cab6fb9))
  :named haseqTm_refine_1beffe912596dc83b48985ca4cab6fb9))
; f: (_: 'a -> _: 'b -> _: 'c -> 'a) -> accu: 'a -> l1: list 'b -> l2: list 'c {l1 << l1} -> Pure 'a
(declare-fun Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f (Universe Universe Universe) Term)
; kinding_Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(216,63-221,57); use=FStar.List.Tot.Base.fst(216,20-221,57)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f @u0 @u1 @u2)
     (Tm_type (U_max (U_max (U_succ @u1) (U_succ @u2)) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f @u0 @u1 @u2)
       (Tm_type (U_max (U_max (U_succ @u1) (U_succ @u2)) (U_succ @u0)))))
    :qid kinding_Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f))
  :named kinding_Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(216,63-221,57); use=FStar.List.Tot.Base.fst(216,20-221,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f @u2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f @u2 @u3 @u4)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f))
; interpretation_Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(216,63-221,57); use=FStar.List.Tot.Base.fst(216,20-221,57)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f @u1 @u2 @u3))
     (and
      ;; def=FStar.List.Tot.Base.fst(216,63-221,57); use=FStar.List.Tot.Base.fst(216,20-221,57)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          ;; def=FStar.List.Tot.Base.fst(217,20-217,44); use=FStar.List.Tot.Base.fst(218,8-218,18)
          (= (FStar.List.Tot.Base.length @u1 @x5 @x9) (FStar.List.Tot.Base.length @u2 @x6 @x10))
          (HasType @x4 (Tm_type @u3))
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_arrow_1926ae4fc97900e0055fb298ee891203 @x4 @x5 @x6 @u3 @u1 @u2))
          (HasType @x8 @x4)
          (HasType @x9 (Prims.list @u1 @x5))
          (HasType @x10 (Tm_refine_d1c275810f13f50af461decff0047341 @u2 @u1 @x5 @x9 @x6)))
         (HasType
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8) @x9)
           @x10)
          (Tm_refine_1beffe912596dc83b48985ca4cab6fb9 @u3 @x4)))
        :pattern
         ((ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8) @x9)
           @x10))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(216,63-221,57); use=FStar.List.Tot.Base.fst(216,20-221,57)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type @u3)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f.2))
      ;; def=FStar.List.Tot.Base.fst(216,63-221,57); use=FStar.List.Tot.Base.fst(216,20-221,57)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u3)) (HasType @x5 (Tm_type @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f.3))
      ;; def=FStar.List.Tot.Base.fst(216,63-221,57); use=FStar.List.Tot.Base.fst(216,20-221,57)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u3)) (HasType @x5 (Tm_type @u1)) (HasType @x6 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f.4))
      ;; def=FStar.List.Tot.Base.fst(216,63-221,57); use=FStar.List.Tot.Base.fst(216,20-221,57)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u3))
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_arrow_1926ae4fc97900e0055fb298ee891203 @x4 @x5 @x6 @u3 @u1 @u2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f.5))
      ;; def=FStar.List.Tot.Base.fst(216,63-221,57); use=FStar.List.Tot.Base.fst(216,20-221,57)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u3))
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_arrow_1926ae4fc97900e0055fb298ee891203 @x4 @x5 @x6 @u3 @u1 @u2))
          (HasType @x8 @x4))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f.6))
      ;; def=FStar.List.Tot.Base.fst(216,63-221,57); use=FStar.List.Tot.Base.fst(216,20-221,57)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u3))
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_arrow_1926ae4fc97900e0055fb298ee891203 @x4 @x5 @x6 @u3 @u1 @u2))
          (HasType @x8 @x4)
          (HasType @x9 (Prims.list @u1 @x5)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8) @x9)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8) @x9))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f.7))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f @u1 @u2 @u3)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f))
(declare-fun FStar.List.Tot.Base.fold_left2@tok (Universe Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(218,8-218,18); use=FStar.List.Tot.Base.fst(218,8-218,18)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(218,8-218,18); use=FStar.List.Tot.Base.fst(218,8-218,18)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.fold_left2@tok @u0 @u1 @u2) @x3) @x4) @x5)
           @x6)
          @x7)
         @x8)
        @x9)
       (FStar.List.Tot.Base.fold_left2 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (FStar.List.Tot.Base.fold_left2@tok @u0 @u1 @u2) @x3) @x4)
             @x5)
            @x6)
           @x7)
          @x8)
         @x9))
      :pattern ((FStar.List.Tot.Base.fold_left2 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
      :qid token_correspondence_FStar.List.Tot.Base.fold_left2.1))
    :pattern ((FStar.List.Tot.Base.fold_left2@tok @u0 @u1 @u2))
    :qid token_correspondence_FStar.List.Tot.Base.fold_left2))
  :named token_correspondence_FStar.List.Tot.Base.fold_left2))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(218,8-218,18); use=FStar.List.Tot.Base.fst(218,8-218,18)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (FStar.List.Tot.Base.fold_left2@tok @u0 @u1 @u2)
     (Tm_arrow_c8d31999026d89e9d27e8f8e5d57159f @u1 @u2 @u0))
    :pattern ((FStar.List.Tot.Base.fold_left2@tok @u0 @u1 @u2))
    :qid function_token_typing_FStar.List.Tot.Base.fold_left2))
  :named function_token_typing_FStar.List.Tot.Base.fold_left2))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(218,8-218,18); use=FStar.List.Tot.Base.fst(218,8-218,18)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (and
      ;; def=FStar.List.Tot.Base.fst(217,20-217,44); use=FStar.List.Tot.Base.fst(218,8-218,18)
      (= (FStar.List.Tot.Base.length @u1 @x4 @x8) (FStar.List.Tot.Base.length @u2 @x5 @x9))
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (Tm_arrow_1926ae4fc97900e0055fb298ee891203 @x3 @x4 @x5 @u0 @u1 @u2))
      (HasType @x7 @x3)
      (HasType @x8 (Prims.list @u1 @x4))
      (HasType @x9 (Tm_refine_d1c275810f13f50af461decff0047341 @u2 @u1 @x4 @x8 @x5)))
     (HasType
      (FStar.List.Tot.Base.fold_left2 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (Tm_refine_1beffe912596dc83b48985ca4cab6fb9 @u0 @x3)))
    :pattern ((FStar.List.Tot.Base.fold_left2 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid typing_FStar.List.Tot.Base.fold_left2))
  :named typing_FStar.List.Tot.Base.fold_left2))
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post 'a).
;   FStar.List.Tot.Base.length l1 == FStar.List.Tot.Base.length l2 /\
;   (forall (pure_result: 'a). p pure_result) ==>
;   (forall (k: Prims.pure_post 'a).
;       (forall (x: 'a). {:pattern Prims.guard_free (k x)}
;           (x ==
;             (match l1, l2 with
;               | [], [] -> accu
;               | a1 :: l1, a2 :: l2 -> FStar.List.Tot.Base.fold_left2 f (f accu a1 a2) l1 l2) ==>
;             (forall (return_val: 'a). return_val == x ==> p return_val)) ==>
;           k x) ==>
;       (~(Nil? (l1, l2)._1 && Nil? (l1, l2)._2) /\ ~(Cons? (l1, l2)._1 && Cons? (l1, l2)._2) ==>
;         Prims.l_False) /\
;       ((l1, l2) == ([], []) ==> (forall (any_result: 'a). k any_result)) /\
;       (~(Nil? (l1, l2)._1 && Nil? (l1, l2)._2) ==>
;         (forall (b: 'b) (b: Prims.list 'b) (b: 'c) (b: Prims.list 'c).
;             (l1, l2) == (b :: b, b :: b) ==>
;             b << l1 /\
;             (forall (any_result: Prims.list 'c).
;                 b == any_result ==>
;                 FStar.List.Tot.Base.length b == FStar.List.Tot.Base.length b /\
;                 (forall (pure_result: 'a). k pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold_left2’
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
   ;; def=FStar.List.Tot.Base.fst(219,2-221,57); use=FStar.List.Tot.Base.fst(219,2-221,57)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post uu___357 x_9b947f88f65857eca56e7e498f266b41_3))
       ;; def=FStar.List.Tot.Base.fst(217,20-217,44); use=FStar.List.Tot.Base.fst(219,2-221,57)
       (=
        (FStar.List.Tot.Base.length
         uu___356
         x_9e0d6360c99322ee6d9c13978503a22f_4
         x_3383e5d10ade315aac0be4c0031f5a60_8)
        (FStar.List.Tot.Base.length
         uu___355
         x_73930a6413f24260b2f1af6d44e5ef2a_5
         x_50d7ffb39dfb905c6431f2975201f0cd_9))
       ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(219,2-221,57)
       (forall ((@x1 Term))
        (! (implies
          (or label_1 (HasType @x1 x_9b947f88f65857eca56e7e498f266b41_3))
          ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(219,2-221,57)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(219,2-221,57)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(219,2-221,57)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(219,2-221,57)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.List.Tot.Base.fst(219,2-221,57)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post uu___357 x_9b947f88f65857eca56e7e498f266b41_3))
          ;; def=Prims.fst(368,4-368,99); use=FStar.List.Tot.Base.fst(219,2-221,57)
          (forall ((@x2 Term))
           (! (implies
             (implies
              ;; def=FStar.List.Tot.Base.fst(218,19-221,57); use=FStar.List.Tot.Base.fst(219,2-221,57)
              (=
               @x2
               (let
                 ((@lb3
                   (FStar.Pervasives.Native.Mktuple2
                    uu___356
                    uu___355
                    (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                    (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
                    x_3383e5d10ade315aac0be4c0031f5a60_8
                    x_50d7ffb39dfb905c6431f2975201f0cd_9)))
                (ite
                 (and
                  (is-Prims.Nil (FStar.Pervasives.Native.Mktuple2_@_1 @lb3))
                  (is-Prims.Nil (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)))
                 x_655b63edc8bf940a6a018de079280e4c_7
                 (ite
                  (and
                   (is-Prims.Cons (FStar.Pervasives.Native.Mktuple2_@_1 @lb3))
                   (is-Prims.Cons (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)))
                  (FStar.List.Tot.Base.fold_left2
                   uu___357
                   uu___356
                   uu___355
                   x_9b947f88f65857eca56e7e498f266b41_3
                   x_9e0d6360c99322ee6d9c13978503a22f_4
                   x_73930a6413f24260b2f1af6d44e5ef2a_5
                   x_18d52df1945f180031182a86935738eb_6
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      x_18d52df1945f180031182a86935738eb_6
                      x_655b63edc8bf940a6a018de079280e4c_7)
                     (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)))
                    (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)))
                   (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_1 @lb3))
                   (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)))
                  Tm_unit))))
              ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 x_9b947f88f65857eca56e7e498f266b41_3)
                  ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                  (= @x3 @x2))
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (Valid
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (ApplyTT @x0 @x3)))
                :qid @query.4)))
             ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(219,2-221,57)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(219,2-221,57)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(219,2-221,57)
         (and
          (implies
           ;; def=FStar.List.Tot.Base.fst(220,5-221,19); use=FStar.List.Tot.Base.fst(220,5-221,19)
           (and
            ;; def=FStar.List.Tot.Base.fst(220,5-220,11); use=FStar.List.Tot.Base.fst(220,5-220,11)
            (not
             ;; def=FStar.List.Tot.Base.fst(220,5-220,11); use=FStar.List.Tot.Base.fst(220,5-220,11)
             (and
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                uu___356
                x_9e0d6360c99322ee6d9c13978503a22f_4
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 uu___356
                 uu___355
                 (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                 (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
                 (FStar.Pervasives.Native.Mktuple2
                  uu___356
                  uu___355
                  (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                  (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
                  x_3383e5d10ade315aac0be4c0031f5a60_8
                  x_50d7ffb39dfb905c6431f2975201f0cd_9))))
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                uu___355
                x_73930a6413f24260b2f1af6d44e5ef2a_5
                (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                 uu___356
                 uu___355
                 (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                 (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
                 (FStar.Pervasives.Native.Mktuple2
                  uu___356
                  uu___355
                  (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                  (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
                  x_3383e5d10ade315aac0be4c0031f5a60_8
                  x_50d7ffb39dfb905c6431f2975201f0cd_9))))))
            ;; def=FStar.List.Tot.Base.fst(221,5-221,19); use=FStar.List.Tot.Base.fst(221,5-221,19)
            (not
             ;; def=FStar.List.Tot.Base.fst(221,5-221,19); use=FStar.List.Tot.Base.fst(221,5-221,19)
             (and
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                uu___356
                x_9e0d6360c99322ee6d9c13978503a22f_4
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 uu___356
                 uu___355
                 (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                 (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
                 (FStar.Pervasives.Native.Mktuple2
                  uu___356
                  uu___355
                  (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                  (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
                  x_3383e5d10ade315aac0be4c0031f5a60_8
                  x_50d7ffb39dfb905c6431f2975201f0cd_9))))
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                uu___355
                x_73930a6413f24260b2f1af6d44e5ef2a_5
                (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                 uu___356
                 uu___355
                 (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                 (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
                 (FStar.Pervasives.Native.Mktuple2
                  uu___356
                  uu___355
                  (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                  (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
                  x_3383e5d10ade315aac0be4c0031f5a60_8
                  x_50d7ffb39dfb905c6431f2975201f0cd_9)))))))
           label_2)
          (implies
           ;; def=FStar.List.Tot.Base.fst(219,8-220,11); use=FStar.List.Tot.Base.fst(219,8-220,11)
           (=
            (FStar.Pervasives.Native.Mktuple2
             uu___356
             uu___355
             (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
             (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
             x_3383e5d10ade315aac0be4c0031f5a60_8
             x_50d7ffb39dfb905c6431f2975201f0cd_9)
            (FStar.Pervasives.Native.Mktuple2
             uu___356
             uu___355
             (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
             (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
             (Prims.Nil uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
             (Prims.Nil uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)))
           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(219,2-221,57)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_9b947f88f65857eca56e7e498f266b41_3)
              ;; def=Prims.fst(419,90-419,102); use=FStar.List.Tot.Base.fst(219,2-221,57)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Tot.Base.fst(219,2-221,57)
               (ApplyTT @x1 @x2)))
             :qid @query.5)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(219,2-221,57)
           (not
            ;; def=FStar.List.Tot.Base.fst(220,5-220,11); use=FStar.List.Tot.Base.fst(220,5-220,11)
            (and
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___356
               x_9e0d6360c99322ee6d9c13978503a22f_4
               (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                uu___356
                uu___355
                (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
                (FStar.Pervasives.Native.Mktuple2
                 uu___356
                 uu___355
                 (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                 (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
                 x_3383e5d10ade315aac0be4c0031f5a60_8
                 x_50d7ffb39dfb905c6431f2975201f0cd_9))))
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___355
               x_73930a6413f24260b2f1af6d44e5ef2a_5
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                uu___356
                uu___355
                (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
                (FStar.Pervasives.Native.Mktuple2
                 uu___356
                 uu___355
                 (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                 (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
                 x_3383e5d10ade315aac0be4c0031f5a60_8
                 x_50d7ffb39dfb905c6431f2975201f0cd_9))))))
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(219,2-221,57)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_9e0d6360c99322ee6d9c13978503a22f_4)
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(219,2-221,57)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(219,2-221,57)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_73930a6413f24260b2f1af6d44e5ef2a_5)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(219,2-221,57)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5))
                        ;; def=FStar.List.Tot.Base.fst(219,8-221,19); use=FStar.List.Tot.Base.fst(219,8-221,19)
                        (=
                         (FStar.Pervasives.Native.Mktuple2
                          uu___356
                          uu___355
                          (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                          (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
                          x_3383e5d10ade315aac0be4c0031f5a60_8
                          x_50d7ffb39dfb905c6431f2975201f0cd_9)
                         (FStar.Pervasives.Native.Mktuple2
                          uu___356
                          uu___355
                          (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                          (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5)
                          (Prims.Cons uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4 @x2 @x3)
                          (Prims.Cons uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5 @x4 @x5))))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(219,2-221,57)
                       (and
                        ;; def=FStar.List.Tot.Base.fst(219,2-221,57); use=FStar.List.Tot.Base.fst(221,55-221,57)
                        (or
                         label_3
                         ;; def=FStar.List.Tot.Base.fst(219,2-221,57); use=FStar.List.Tot.Base.fst(221,55-221,57)
                         (Valid
                          ;; def=FStar.List.Tot.Base.fst(219,2-221,57); use=FStar.List.Tot.Base.fst(221,55-221,57)
                          (Prims.precedes
                           uu___356
                           uu___356
                           (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                           (Prims.list uu___356 x_9e0d6360c99322ee6d9c13978503a22f_4)
                           @x3
                           x_3383e5d10ade315aac0be4c0031f5a60_8)))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(219,2-221,57)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (Prims.list uu___355 x_73930a6413f24260b2f1af6d44e5ef2a_5))
                            ;; def=FStar.List.Tot.Base.fst(216,76-221,19); use=FStar.List.Tot.Base.fst(219,2-221,57)
                            (= @x5 @x6))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.List.Tot.Base.fst(221,24-221,34)
                           (and
                            ;; def=FStar.List.Tot.Base.fst(217,20-217,44); use=FStar.List.Tot.Base.fst(221,24-221,34)
                            (or
                             label_4
                             ;; def=FStar.List.Tot.Base.fst(217,20-217,44); use=FStar.List.Tot.Base.fst(221,24-221,34)
                             (=
                              (FStar.List.Tot.Base.length
                               uu___356
                               x_9e0d6360c99322ee6d9c13978503a22f_4
                               @x3)
                              (FStar.List.Tot.Base.length
                               uu___355
                               x_73930a6413f24260b2f1af6d44e5ef2a_5
                               @x5)))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(221,24-221,34)
                            (forall ((@x7 Term))
                             (! (implies
                               (HasType @x7 x_9b947f88f65857eca56e7e498f266b41_3)
                               ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(221,24-221,34)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(221,24-221,34)
                                (ApplyTT @x1 @x7)))
                              :qid @query.11))))
                          :qid @query.10))))
                      :qid @query.9)))
                   :qid @query.8)))
                :qid @query.7)))
             :qid @query.6)))))
        :qid @query.2)))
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

; QUERY ID: (FStar.List.Tot.Base.fold_left2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___172 () Universe)
; a : Type (Type)
(declare-fun x_64a98e54b433dcdae8752aa7ecc4dfe8_1 () Term)
; binder_x_64a98e54b433dcdae8752aa7ecc4dfe8_1
;;; Fact-ids: 
(assert
 (! (HasType x_64a98e54b433dcdae8752aa7ecc4dfe8_1 (Tm_type uu___172))
  :named binder_x_64a98e54b433dcdae8752aa7ecc4dfe8_1))
; x : a (a)
(declare-fun x_c08f240a57741c7c28efe517cf3297bc_2 () Term)
; binder_x_c08f240a57741c7c28efe517cf3297bc_2
;;; Fact-ids: 
(assert
 (! (HasType x_c08f240a57741c7c28efe517cf3297bc_2 x_64a98e54b433dcdae8752aa7ecc4dfe8_1)
  :named binder_x_c08f240a57741c7c28efe517cf3297bc_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_4f2da2e0a0a35a4936e196cf1c86b652_3 () Term)
; binder_x_4f2da2e0a0a35a4936e196cf1c86b652_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_4f2da2e0a0a35a4936e196cf1c86b652_3
   (Prims.list uu___172 x_64a98e54b433dcdae8752aa7ecc4dfe8_1))
  :named binder_x_4f2da2e0a0a35a4936e196cf1c86b652_3))
(declare-fun Tm_refine_4b8dce151f54a7bb7cad235c93f7ee15 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,25-231,32); use=FStar.List.Tot.Base.fst(228,25-231,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4b8dce151f54a7bb7cad235c93f7ee15 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_4b8dce151f54a7bb7cad235c93f7ee15 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4b8dce151f54a7bb7cad235c93f7ee15))
  :named refinement_kinding_Tm_refine_4b8dce151f54a7bb7cad235c93f7ee15))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,25-231,32); use=FStar.List.Tot.Base.fst(228,25-231,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4b8dce151f54a7bb7cad235c93f7ee15 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(228,25-231,32); use=FStar.List.Tot.Base.fst(228,25-231,32)
      ;; def=FStar.List.Tot.Base.fst(228,25-231,32); use=FStar.List.Tot.Base.fst(228,25-231,32)
      (or
       ;; def=FStar.List.Tot.Base.fst(229,2-231,32); use=FStar.List.Tot.Base.fst(229,2-231,32)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(229,2-231,32); use=FStar.List.Tot.Base.fst(229,2-231,32)
        (Prims.precedes
         @u2
         @u2
         @x3
         x_64a98e54b433dcdae8752aa7ecc4dfe8_1
         @x4
         x_c08f240a57741c7c28efe517cf3297bc_2))
       ;; def=FStar.List.Tot.Base.fst(228,25-231,32); use=FStar.List.Tot.Base.fst(228,25-231,32)
       (and
        ;; def=FStar.List.Tot.Base.fst(228,25-228,26); use=FStar.List.Tot.Base.fst(228,25-228,26)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(228,25-228,26); use=FStar.List.Tot.Base.fst(228,25-228,26)
         (Prims.op_Equals_Equals_Equals
          @u2
          @x3
          x_64a98e54b433dcdae8752aa7ecc4dfe8_1
          @x4
          x_c08f240a57741c7c28efe517cf3297bc_2))
        ;; def=FStar.List.Tot.Base.fst(229,2-231,32); use=FStar.List.Tot.Base.fst(229,2-231,32)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(229,2-231,32); use=FStar.List.Tot.Base.fst(229,2-231,32)
         (Prims.precedes
          @u2
          @u2
          (Prims.list @u2 @x3)
          (Prims.list @u2 x_64a98e54b433dcdae8752aa7ecc4dfe8_1)
          @x1
          x_4f2da2e0a0a35a4936e196cf1c86b652_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4b8dce151f54a7bb7cad235c93f7ee15 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4b8dce151f54a7bb7cad235c93f7ee15))
  :named refinement_interpretation_Tm_refine_4b8dce151f54a7bb7cad235c93f7ee15))
; haseq for Tm_refine_4b8dce151f54a7bb7cad235c93f7ee15
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,25-231,32); use=FStar.List.Tot.Base.fst(228,25-231,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_4b8dce151f54a7bb7cad235c93f7ee15 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_4b8dce151f54a7bb7cad235c93f7ee15 @u0 @x1 @x2))))
    :qid haseqTm_refine_4b8dce151f54a7bb7cad235c93f7ee15))
  :named haseqTm_refine_4b8dce151f54a7bb7cad235c93f7ee15))
(declare-fun FStar.List.Tot.Base.memP (Universe Term Term Term) Term)

; x: a -> l: list a {x << x \/ x === x /\ l << l} -> prop
(declare-fun Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039 (Universe) Term)
; kinding_Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,15-231,32); use=FStar.List.Tot.Base.fst(228,18-231,32)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039))
  :named kinding_Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,15-231,32); use=FStar.List.Tot.Base.fst(228,18-231,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039))
; interpretation_Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,15-231,32); use=FStar.List.Tot.Base.fst(228,18-231,32)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(228,15-231,32); use=FStar.List.Tot.Base.fst(228,18-231,32)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 @x2)
          (HasType @x4 (Tm_refine_4b8dce151f54a7bb7cad235c93f7ee15 @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(228,15-231,32); use=FStar.List.Tot.Base.fst(228,18-231,32)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039.2))
      ;; def=FStar.List.Tot.Base.fst(228,15-231,32); use=FStar.List.Tot.Base.fst(228,18-231,32)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039))
(declare-fun FStar.List.Tot.Base.memP@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.memP@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.memP @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.memP@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.memP @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.memP.1))
    :pattern ((FStar.List.Tot.Base.memP@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.memP))
  :named token_correspondence_FStar.List.Tot.Base.memP))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.memP@tok @u0) (Tm_arrow_5ffd4fe5c7aa70b1c497c3db22147039 @u0))
    :pattern ((FStar.List.Tot.Base.memP@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.memP))
  :named function_token_typing_FStar.List.Tot.Base.memP))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (Tm_refine_4b8dce151f54a7bb7cad235c93f7ee15 @u0 @x1 @x2)))
     (HasType (FStar.List.Tot.Base.memP @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.List.Tot.Base.memP @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.memP))
  :named typing_FStar.List.Tot.Base.memP))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.prop).
;   (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==> (forall (b: a) (b: Prims.list a). l == b :: b ==> ~(x == b) ==> x << x \/ b << l))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec memP’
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
       (HasType @x0 (Prims.pure_post U_zero Prims.prop))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(229,2-231,32)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(229,2-231,32)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(229,2-231,32)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(229,2-231,32)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(228,32-228,33); use=FStar.List.Tot.Base.fst(229,8-229,9)
        (and
         ;; def=FStar.List.Tot.Base.fst(228,32-228,33); use=FStar.List.Tot.Base.fst(229,8-229,9)
         (not
          ;; def=FStar.List.Tot.Base.fst(228,32-228,33); use=FStar.List.Tot.Base.fst(229,8-229,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___172
            x_64a98e54b433dcdae8752aa7ecc4dfe8_1
            x_4f2da2e0a0a35a4936e196cf1c86b652_3)))
         ;; def=FStar.List.Tot.Base.fst(228,32-228,33); use=FStar.List.Tot.Base.fst(229,8-229,9)
         (not
          ;; def=FStar.List.Tot.Base.fst(228,32-228,33); use=FStar.List.Tot.Base.fst(229,8-229,9)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___172
            x_64a98e54b433dcdae8752aa7ecc4dfe8_1
            x_4f2da2e0a0a35a4936e196cf1c86b652_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(229,2-231,32)
        (not
         ;; def=FStar.List.Tot.Base.fst(228,32-228,33); use=FStar.List.Tot.Base.fst(229,8-229,9)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___172
           x_64a98e54b433dcdae8752aa7ecc4dfe8_1
           x_4f2da2e0a0a35a4936e196cf1c86b652_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(229,2-231,32)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_64a98e54b433dcdae8752aa7ecc4dfe8_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(229,2-231,32)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___172 x_64a98e54b433dcdae8752aa7ecc4dfe8_1))
               ;; def=FStar.List.Tot.Base.fst(228,32-231,10); use=FStar.List.Tot.Base.fst(229,8-231,10)
               (=
                x_4f2da2e0a0a35a4936e196cf1c86b652_3
                (Prims.Cons uu___172 x_64a98e54b433dcdae8752aa7ecc4dfe8_1 @x1 @x2))
               ;; def=FStar.List.Tot.Base.fst(231,14-231,20); use=FStar.List.Tot.Base.fst(231,14-231,20)
               (not
                ;; def=FStar.List.Tot.Base.fst(231,14-231,20); use=FStar.List.Tot.Base.fst(231,14-231,20)
                (= x_c08f240a57741c7c28efe517cf3297bc_2 @x1)))
              ;; def=FStar.List.Tot.Base.fst(228,25-231,32); use=FStar.List.Tot.Base.fst(231,31-231,32)
              (or
               label_2
               ;; def=FStar.List.Tot.Base.fst(229,2-231,32); use=FStar.List.Tot.Base.fst(231,31-231,32)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(229,2-231,32); use=FStar.List.Tot.Base.fst(231,31-231,32)
                (Prims.precedes
                 uu___172
                 uu___172
                 x_64a98e54b433dcdae8752aa7ecc4dfe8_1
                 x_64a98e54b433dcdae8752aa7ecc4dfe8_1
                 x_c08f240a57741c7c28efe517cf3297bc_2
                 x_c08f240a57741c7c28efe517cf3297bc_2))
               ;; def=FStar.List.Tot.Base.fst(229,2-231,32); use=FStar.List.Tot.Base.fst(231,31-231,32)
               (Valid
                ;; def=FStar.List.Tot.Base.fst(229,2-231,32); use=FStar.List.Tot.Base.fst(231,31-231,32)
                (Prims.precedes
                 uu___172
                 uu___172
                 (Prims.list uu___172 x_64a98e54b433dcdae8752aa7ecc4dfe8_1)
                 (Prims.list uu___172 x_64a98e54b433dcdae8752aa7ecc4dfe8_1)
                 @x2
                 x_4f2da2e0a0a35a4936e196cf1c86b652_3))))
             :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.memP, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; x : a (a)
(declare-fun x_157b99e815dc43d99415725267e9c452_1 () Term)
; binder_x_157b99e815dc43d99415725267e9c452_1
;;; Fact-ids: 
(assert
 (! (HasType x_157b99e815dc43d99415725267e9c452_1 x_9cd1733a5204f989dbb2f01d5984df93_0)
  :named binder_x_157b99e815dc43d99415725267e9c452_1))
; uu___2 : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_2 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_2
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_2))
(declare-fun Tm_refine_7d4b3951e58f454890032a3530101aa2 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(239,10-242,47); use=FStar.List.Tot.Base.fst(239,10-242,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7d4b3951e58f454890032a3530101aa2))
  :named refinement_kinding_Tm_refine_7d4b3951e58f454890032a3530101aa2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(239,10-242,47); use=FStar.List.Tot.Base.fst(239,10-242,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.List.Tot.Base.fst(239,10-242,47); use=FStar.List.Tot.Base.fst(239,10-242,47)
      ;; def=FStar.List.Tot.Base.fst(239,10-242,47); use=FStar.List.Tot.Base.fst(239,10-242,47)
      (or
       ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(240,19-242,47)
       (Valid
        ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(240,19-242,47)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.List.Tot.Base.fst(239,10-242,47); use=FStar.List.Tot.Base.fst(239,10-242,47)
       (and
        ;; def=FStar.List.Tot.Base.fst(239,10-240,14); use=FStar.List.Tot.Base.fst(239,10-240,14)
        (Valid
         ;; def=FStar.List.Tot.Base.fst(239,10-240,14); use=FStar.List.Tot.Base.fst(239,10-240,14)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.List.Tot.Base.fst(240,15-242,47); use=FStar.List.Tot.Base.fst(240,15-242,47)
        (or
         ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(240,19-242,47)
         (Valid
          ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(240,19-242,47)
          (Prims.precedes
           U_zero
           U_zero
           @x2
           x_9cd1733a5204f989dbb2f01d5984df93_0
           @x3
           x_157b99e815dc43d99415725267e9c452_1))
         ;; def=FStar.List.Tot.Base.fst(240,15-242,47); use=FStar.List.Tot.Base.fst(240,15-242,47)
         (and
          ;; def=FStar.List.Tot.Base.fst(240,15-240,16); use=FStar.List.Tot.Base.fst(240,15-240,16)
          (Valid
           ;; def=FStar.List.Tot.Base.fst(240,15-240,16); use=FStar.List.Tot.Base.fst(240,15-240,16)
           (Prims.op_Equals_Equals_Equals
            U_zero
            @x2
            x_9cd1733a5204f989dbb2f01d5984df93_0
            @x3
            x_157b99e815dc43d99415725267e9c452_1))
          ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(240,19-242,47)
          (Valid
           ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(240,19-242,47)
           (Prims.precedes
            U_zero
            U_zero
            (Prims.list U_zero @x2)
            (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x1
            x_b7e5de572d8603e64ece0cd9fa03750b_2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_7d4b3951e58f454890032a3530101aa2))
  :named refinement_interpretation_Tm_refine_7d4b3951e58f454890032a3530101aa2))
; haseq for Tm_refine_7d4b3951e58f454890032a3530101aa2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(239,10-242,47); use=FStar.List.Tot.Base.fst(239,10-242,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x0 @x1))))
    :qid haseqTm_refine_7d4b3951e58f454890032a3530101aa2))
  :named haseqTm_refine_7d4b3951e58f454890032a3530101aa2))
(declare-fun FStar.List.Tot.Base.mem (Term Term Term) Term)

; _: a -> _: _: list a {a << a \/ a === a /\ (_ << x \/ _ === x /\ _ << _)} -> bool
(declare-fun Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8 () Term)
; kinding_Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(239,10-242,47); use=FStar.List.Tot.Base.fst(239,10-242,47)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8))
; interpretation_Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(239,10-242,47); use=FStar.List.Tot.Base.fst(239,10-242,47)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8)
     (and
      ;; def=FStar.List.Tot.Base.fst(239,10-242,47); use=FStar.List.Tot.Base.fst(239,10-242,47)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 @x1)
          (HasType @x3 (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(239,10-242,47); use=FStar.List.Tot.Base.fst(239,10-242,47)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8.2))
      ;; def=FStar.List.Tot.Base.fst(239,10-242,47); use=FStar.List.Tot.Base.fst(239,10-242,47)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8))
(declare-fun FStar.List.Tot.Base.mem@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.mem@tok @x0) @x1) @x2)
     (FStar.List.Tot.Base.mem @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.mem@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.List.Tot.Base.mem))
  :named token_correspondence_FStar.List.Tot.Base.mem))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.List.Tot.Base.mem@tok Tm_arrow_a5043b90b9b6447743f9b78ae8e899f8))
     ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.List.Tot.Base.mem@tok @x1) @x2) @x3)
        (FStar.List.Tot.Base.mem @x1 @x2 @x3))
       :pattern ((FStar.List.Tot.Base.mem @x1 @x2 @x3))
       :qid function_token_typing_FStar.List.Tot.Base.mem.1)))
    :pattern ((ApplyTT @x0 FStar.List.Tot.Base.mem@tok))
    :qid function_token_typing_FStar.List.Tot.Base.mem))
  :named function_token_typing_FStar.List.Tot.Base.mem))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (Tm_refine_7d4b3951e58f454890032a3530101aa2 @x0 @x1)))
     (HasType (FStar.List.Tot.Base.mem @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.List.Tot.Base.mem @x0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.mem))
  :named typing_FStar.List.Tot.Base.mem))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? _) /\ ~(Cons? _) ==> Prims.l_False) /\
;   (~(Nil? _) ==>
;     (forall (b: a) (b: Prims.list a).
;         _ == b :: b ==>
;         (forall (k: Prims.pure_post Prims.bool).
;             (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;             ~(b = x = true) ==>
;             (forall (b: Prims.bool). b = x == b ==> a << a \/ (x << x \/ b << _)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec mem’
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
       (HasType @x0 (Prims.pure_post U_zero Prims.bool))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(240,19-242,47)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(240,19-242,47)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(240,19-242,47)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(240,19-242,47)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(240,19-242,47)
        (and
         ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(240,19-242,47)
         (not
          ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(240,19-242,47)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_2)))
         ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(240,19-242,47)
         (not
          ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(240,19-242,47)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(240,19-242,47)
        (not
         ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(240,19-242,47)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_b7e5de572d8603e64ece0cd9fa03750b_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(240,19-242,47)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(240,19-242,47)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(240,19-242,47)
               (=
                x_b7e5de572d8603e64ece0cd9fa03750b_2
                (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)))
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.pure_post U_zero Prims.bool))
                  ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(240,19-242,47)
                  (forall ((@x4 Term))
                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(240,19-242,47)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(240,19-242,47)
                     (ApplyTT @x3 @x4))
                    :pattern ((ApplyTT @x3 @x4))
                    :qid @query.5))
                  ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(240,19-242,47)
                  (not
                   ;; def=FStar.List.Tot.Base.fst(242,17-242,23); use=FStar.List.Tot.Base.fst(242,17-242,23)
                   (=
                    (Prims.op_Equality
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     @x1
                     x_157b99e815dc43d99415725267e9c452_1)
                    (BoxBool true))))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(240,19-242,47)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.bool)
                     ;; def=FStar.List.Tot.Base.fst(242,17-242,47); use=FStar.List.Tot.Base.fst(242,17-242,47)
                     (=
                      (Prims.op_Equality
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       @x1
                       x_157b99e815dc43d99415725267e9c452_1)
                      @x4))
                    ;; def=FStar.List.Tot.Base.fst(239,10-242,47); use=FStar.List.Tot.Base.fst(242,45-242,47)
                    (or
                     label_2
                     ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(242,45-242,47)
                     (Valid
                      ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(242,45-242,47)
                      (Prims.precedes
                       (U_succ U_zero)
                       (U_succ U_zero)
                       Prims.eqtype
                       Prims.eqtype
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_9cd1733a5204f989dbb2f01d5984df93_0))
                     ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(242,45-242,47)
                     (Valid
                      ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(242,45-242,47)
                      (Prims.precedes
                       U_zero
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_157b99e815dc43d99415725267e9c452_1
                       x_157b99e815dc43d99415725267e9c452_1))
                     ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(242,45-242,47)
                     (Valid
                      ;; def=FStar.List.Tot.Base.fst(240,19-242,47); use=FStar.List.Tot.Base.fst(242,45-242,47)
                      (Prims.precedes
                       U_zero
                       U_zero
                       (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                       (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                       @x2
                       x_b7e5de572d8603e64ece0cd9fa03750b_2))))
                   :qid @query.6)))
                :qid @query.4)))
             :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.mem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___147 () Universe)
; a : Type (Type)
(declare-fun x_9be77064947c8bcec9f41e5213a8f609_1 () Term)
; binder_x_9be77064947c8bcec9f41e5213a8f609_1
;;; Fact-ids: 
(assert
 (! (HasType x_9be77064947c8bcec9f41e5213a8f609_1 (Tm_type uu___147))
  :named binder_x_9be77064947c8bcec9f41e5213a8f609_1))
; f : _: a -> Prims.bool (_: a -> Prims.bool)
(declare-fun x_8c84f5e406ae4f71c56123561b8a47c7_2 () Term)
; _: a -> bool
(declare-fun Tm_arrow_7d1a02533823c6109e6250527e52a442 (Universe) Term)
; kinding_Tm_arrow_7d1a02533823c6109e6250527e52a442
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(253,22-256,18); use=FStar.List.Tot.Base.fst(256,8-256,18)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_7d1a02533823c6109e6250527e52a442 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_7d1a02533823c6109e6250527e52a442 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_7d1a02533823c6109e6250527e52a442))
  :named kinding_Tm_arrow_7d1a02533823c6109e6250527e52a442))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(253,22-256,18); use=FStar.List.Tot.Base.fst(256,8-256,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7d1a02533823c6109e6250527e52a442 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_7d1a02533823c6109e6250527e52a442 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_7d1a02533823c6109e6250527e52a442))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_7d1a02533823c6109e6250527e52a442))
; interpretation_Tm_arrow_7d1a02533823c6109e6250527e52a442
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(253,22-256,18); use=FStar.List.Tot.Base.fst(256,8-256,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7d1a02533823c6109e6250527e52a442 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(253,22-256,18); use=FStar.List.Tot.Base.fst(256,8-256,18)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_9be77064947c8bcec9f41e5213a8f609_1)
         (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_7d1a02533823c6109e6250527e52a442.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7d1a02533823c6109e6250527e52a442 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_7d1a02533823c6109e6250527e52a442))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_7d1a02533823c6109e6250527e52a442))
; binder_x_8c84f5e406ae4f71c56123561b8a47c7_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_8c84f5e406ae4f71c56123561b8a47c7_2
   (Tm_arrow_7d1a02533823c6109e6250527e52a442 uu___147))
  :named binder_x_8c84f5e406ae4f71c56123561b8a47c7_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_f448e8791c774fd3b37adbc486f67e4a_3 () Term)
; binder_x_f448e8791c774fd3b37adbc486f67e4a_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_f448e8791c774fd3b37adbc486f67e4a_3
   (Prims.list uu___147 x_9be77064947c8bcec9f41e5213a8f609_1))
  :named binder_x_f448e8791c774fd3b37adbc486f67e4a_3))
; _: a -> bool
(declare-fun Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 (Term Universe) Term)
; kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(252,14-253,26); use=FStar.List.Tot.Base.fst(253,13-256,15)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(252,14-253,26); use=FStar.List.Tot.Base.fst(253,13-256,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u3)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
; interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(252,14-253,26); use=FStar.List.Tot.Base.fst(253,13-256,15)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(252,14-253,26); use=FStar.List.Tot.Base.fst(253,13-256,15)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Prims.bool))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
(declare-fun Tm_refine_4454cb8fb98039f7d5de52cf02fed017 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(256,25-258,48); use=FStar.List.Tot.Base.fst(256,25-258,48)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_4454cb8fb98039f7d5de52cf02fed017 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_4454cb8fb98039f7d5de52cf02fed017 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4454cb8fb98039f7d5de52cf02fed017))
  :named refinement_kinding_Tm_refine_4454cb8fb98039f7d5de52cf02fed017))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(256,25-258,48); use=FStar.List.Tot.Base.fst(256,25-258,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4454cb8fb98039f7d5de52cf02fed017 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(256,25-258,48); use=FStar.List.Tot.Base.fst(256,25-258,48)
      ;; def=FStar.List.Tot.Base.fst(256,25-258,48); use=FStar.List.Tot.Base.fst(256,25-258,48)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(256,25-258,48); use=FStar.List.Tot.Base.fst(256,25-258,48)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_9be77064947c8bcec9f41e5213a8f609_1)
        @x1
        x_f448e8791c774fd3b37adbc486f67e4a_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4454cb8fb98039f7d5de52cf02fed017 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_4454cb8fb98039f7d5de52cf02fed017))
  :named refinement_interpretation_Tm_refine_4454cb8fb98039f7d5de52cf02fed017))
; haseq for Tm_refine_4454cb8fb98039f7d5de52cf02fed017
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(256,25-258,48); use=FStar.List.Tot.Base.fst(256,25-258,48)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_4454cb8fb98039f7d5de52cf02fed017 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_4454cb8fb98039f7d5de52cf02fed017 @u0 @x1))))
    :qid haseqTm_refine_4454cb8fb98039f7d5de52cf02fed017))
  :named haseqTm_refine_4454cb8fb98039f7d5de52cf02fed017))
(declare-fun FStar.List.Tot.Base.existsb (Universe Term Term Term) Term)


; f: (_: a -> bool) -> _: _: list a {_ << l} -> bool
(declare-fun Tm_arrow_8562e64ba16091350471b2b608815455 (Universe) Term)
; kinding_Tm_arrow_8562e64ba16091350471b2b608815455
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(252,14-258,48); use=FStar.List.Tot.Base.fst(253,13-258,48)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_8562e64ba16091350471b2b608815455 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_8562e64ba16091350471b2b608815455 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_8562e64ba16091350471b2b608815455))
  :named kinding_Tm_arrow_8562e64ba16091350471b2b608815455))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(252,14-258,48); use=FStar.List.Tot.Base.fst(253,13-258,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_8562e64ba16091350471b2b608815455 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_8562e64ba16091350471b2b608815455 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_8562e64ba16091350471b2b608815455))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_8562e64ba16091350471b2b608815455))
; interpretation_Tm_arrow_8562e64ba16091350471b2b608815455
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(252,14-258,48); use=FStar.List.Tot.Base.fst(253,13-258,48)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8562e64ba16091350471b2b608815455 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(252,14-258,48); use=FStar.List.Tot.Base.fst(253,13-258,48)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
          (HasType @x4 (Tm_refine_4454cb8fb98039f7d5de52cf02fed017 @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_8562e64ba16091350471b2b608815455.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(252,14-258,48); use=FStar.List.Tot.Base.fst(253,13-258,48)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_8562e64ba16091350471b2b608815455.2))
      ;; def=FStar.List.Tot.Base.fst(252,14-258,48); use=FStar.List.Tot.Base.fst(253,13-258,48)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_8562e64ba16091350471b2b608815455.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8562e64ba16091350471b2b608815455 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_8562e64ba16091350471b2b608815455))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_8562e64ba16091350471b2b608815455))
(declare-fun FStar.List.Tot.Base.existsb@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(256,8-256,15); use=FStar.List.Tot.Base.fst(256,8-256,15)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(256,8-256,15); use=FStar.List.Tot.Base.fst(256,8-256,15)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.existsb@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.existsb @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.existsb@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.existsb @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.existsb.1))
    :pattern ((FStar.List.Tot.Base.existsb@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.existsb))
  :named token_correspondence_FStar.List.Tot.Base.existsb))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(256,8-256,15); use=FStar.List.Tot.Base.fst(256,8-256,15)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.existsb@tok @u0) (Tm_arrow_8562e64ba16091350471b2b608815455 @u0))
    :pattern ((FStar.List.Tot.Base.existsb@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.existsb))
  :named function_token_typing_FStar.List.Tot.Base.existsb))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(256,8-256,15); use=FStar.List.Tot.Base.fst(256,8-256,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u0))
      (HasType @x3 (Tm_refine_4454cb8fb98039f7d5de52cf02fed017 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.existsb @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.List.Tot.Base.existsb @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.existsb))
  :named typing_FStar.List.Tot.Base.existsb))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: a) (b: Prims.list a).
;         l == b :: b ==>
;         (forall (k: Prims.pure_post Prims.bool).
;             (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;             ~(f b = true) ==> (forall (b: Prims.bool). f b == b ==> b << l))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec existsb’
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
       (HasType @x0 (Prims.pure_post U_zero Prims.bool))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(256,25-258,48)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(256,25-258,48)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(256,25-258,48)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(256,25-258,48)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(256,21-256,22); use=FStar.List.Tot.Base.fst(256,31-256,32)
        (and
         ;; def=FStar.List.Tot.Base.fst(256,21-256,22); use=FStar.List.Tot.Base.fst(256,31-256,32)
         (not
          ;; def=FStar.List.Tot.Base.fst(256,21-256,22); use=FStar.List.Tot.Base.fst(256,31-256,32)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___147
            x_9be77064947c8bcec9f41e5213a8f609_1
            x_f448e8791c774fd3b37adbc486f67e4a_3)))
         ;; def=FStar.List.Tot.Base.fst(256,21-256,22); use=FStar.List.Tot.Base.fst(256,31-256,32)
         (not
          ;; def=FStar.List.Tot.Base.fst(256,21-256,22); use=FStar.List.Tot.Base.fst(256,31-256,32)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___147
            x_9be77064947c8bcec9f41e5213a8f609_1
            x_f448e8791c774fd3b37adbc486f67e4a_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(256,25-258,48)
        (not
         ;; def=FStar.List.Tot.Base.fst(256,21-256,22); use=FStar.List.Tot.Base.fst(256,31-256,32)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___147
           x_9be77064947c8bcec9f41e5213a8f609_1
           x_f448e8791c774fd3b37adbc486f67e4a_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(256,25-258,48)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9be77064947c8bcec9f41e5213a8f609_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(256,25-258,48)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___147 x_9be77064947c8bcec9f41e5213a8f609_1))
               ;; def=FStar.List.Tot.Base.fst(256,21-258,9); use=FStar.List.Tot.Base.fst(256,31-258,9)
               (=
                x_f448e8791c774fd3b37adbc486f67e4a_3
                (Prims.Cons uu___147 x_9be77064947c8bcec9f41e5213a8f609_1 @x1 @x2)))
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.pure_post U_zero Prims.bool))
                  ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(256,25-258,48)
                  (forall ((@x4 Term))
                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(256,25-258,48)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(256,25-258,48)
                     (ApplyTT @x3 @x4))
                    :pattern ((ApplyTT @x3 @x4))
                    :qid @query.5))
                  ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(256,25-258,48)
                  (not
                   ;; def=FStar.List.Tot.Base.fst(258,16-258,20); use=FStar.List.Tot.Base.fst(258,16-258,20)
                   (= (ApplyTT x_8c84f5e406ae4f71c56123561b8a47c7_2 @x1) (BoxBool true))))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(256,25-258,48)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.bool)
                     ;; def=FStar.List.Tot.Base.fst(258,16-258,48); use=FStar.List.Tot.Base.fst(258,16-258,48)
                     (= (ApplyTT x_8c84f5e406ae4f71c56123561b8a47c7_2 @x1) @x4))
                    ;; def=FStar.List.Tot.Base.fst(256,25-258,48); use=FStar.List.Tot.Base.fst(258,46-258,48)
                    (or
                     label_2
                     ;; def=FStar.List.Tot.Base.fst(256,25-258,48); use=FStar.List.Tot.Base.fst(258,46-258,48)
                     (Valid
                      ;; def=FStar.List.Tot.Base.fst(256,25-258,48); use=FStar.List.Tot.Base.fst(258,46-258,48)
                      (Prims.precedes
                       uu___147
                       uu___147
                       (Prims.list uu___147 x_9be77064947c8bcec9f41e5213a8f609_1)
                       (Prims.list uu___147 x_9be77064947c8bcec9f41e5213a8f609_1)
                       @x2
                       x_f448e8791c774fd3b37adbc486f67e4a_3))))
                   :qid @query.6)))
                :qid @query.4)))
             :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Tot.Base.existsb, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; _: a -> bool
(declare-fun Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 (Term Universe) Term)
; interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966
;;; Fact-ids: Name FStar.List.Tot.Base.existsb; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(253,22-256,18); use=FStar.List.Tot.Base.fst(256,8-256,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(253,22-256,18); use=FStar.List.Tot.Base.fst(256,8-256,18)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Prims.bool))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
; kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966
;;; Fact-ids: Name FStar.List.Tot.Base.existsb; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(253,22-256,18); use=FStar.List.Tot.Base.fst(256,8-256,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
(push) ;; push{1
; universe local constant
(declare-fun uu___198 () Universe)
; a : Type (Type)
(declare-fun x_cc3e19e731381d28437f8dd929303fb2_1 () Term)
; binder_x_cc3e19e731381d28437f8dd929303fb2_1
;;; Fact-ids: 
(assert
 (! (HasType x_cc3e19e731381d28437f8dd929303fb2_1 (Tm_type uu___198))
  :named binder_x_cc3e19e731381d28437f8dd929303fb2_1))
; f : _: a -> Prims.bool (_: a -> Prims.bool)
(declare-fun x_3d16529cb0c250fd3875b95dc499ca4f_2 () Term)
; _: a -> bool
(declare-fun Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1 (Universe) Term)
; kinding_Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(263,23-266,15); use=FStar.List.Tot.Base.fst(266,8-266,15)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1))
  :named kinding_Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(263,23-266,15); use=FStar.List.Tot.Base.fst(266,8-266,15)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1))
; interpretation_Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(263,23-266,15); use=FStar.List.Tot.Base.fst(266,8-266,15)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(263,23-266,15); use=FStar.List.Tot.Base.fst(266,8-266,15)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_cc3e19e731381d28437f8dd929303fb2_1)
         (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1))
; binder_x_3d16529cb0c250fd3875b95dc499ca4f_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_3d16529cb0c250fd3875b95dc499ca4f_2
   (Tm_arrow_3fb7f5d1bbaa20712476e507fe1887f1 uu___198))
  :named binder_x_3d16529cb0c250fd3875b95dc499ca4f_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_e09fce3b5af24228a172cf0056dbbce6_3 () Term)
; binder_x_e09fce3b5af24228a172cf0056dbbce6_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_e09fce3b5af24228a172cf0056dbbce6_3
   (Prims.list uu___198 x_cc3e19e731381d28437f8dd929303fb2_1))
  :named binder_x_e09fce3b5af24228a172cf0056dbbce6_3))

(declare-fun Tm_refine_bad2e9b0c417dacb04b78a2bc6f93071 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(266,22-268,61); use=FStar.List.Tot.Base.fst(266,22-268,61)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_bad2e9b0c417dacb04b78a2bc6f93071 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_bad2e9b0c417dacb04b78a2bc6f93071 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_bad2e9b0c417dacb04b78a2bc6f93071))
  :named refinement_kinding_Tm_refine_bad2e9b0c417dacb04b78a2bc6f93071))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(266,22-268,61); use=FStar.List.Tot.Base.fst(266,22-268,61)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bad2e9b0c417dacb04b78a2bc6f93071 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(266,22-268,61); use=FStar.List.Tot.Base.fst(266,22-268,61)
      ;; def=FStar.List.Tot.Base.fst(266,22-268,61); use=FStar.List.Tot.Base.fst(266,22-268,61)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(266,22-268,61); use=FStar.List.Tot.Base.fst(266,22-268,61)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_cc3e19e731381d28437f8dd929303fb2_1)
        @x1
        x_e09fce3b5af24228a172cf0056dbbce6_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bad2e9b0c417dacb04b78a2bc6f93071 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_bad2e9b0c417dacb04b78a2bc6f93071))
  :named refinement_interpretation_Tm_refine_bad2e9b0c417dacb04b78a2bc6f93071))
; haseq for Tm_refine_bad2e9b0c417dacb04b78a2bc6f93071
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(266,22-268,61); use=FStar.List.Tot.Base.fst(266,22-268,61)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_bad2e9b0c417dacb04b78a2bc6f93071 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_bad2e9b0c417dacb04b78a2bc6f93071 @u0 @x1))))
    :qid haseqTm_refine_bad2e9b0c417dacb04b78a2bc6f93071))
  :named haseqTm_refine_bad2e9b0c417dacb04b78a2bc6f93071))
(declare-fun FStar.List.Tot.Base.find (Universe Term Term Term) Term)


(declare-fun Tm_refine_aee563b9bb8b1a9c669eb192f7ad5a48 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(265,23-265,33); use=FStar.List.Tot.Base.fst(266,8-266,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_aee563b9bb8b1a9c669eb192f7ad5a48 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_aee563b9bb8b1a9c669eb192f7ad5a48 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_aee563b9bb8b1a9c669eb192f7ad5a48))
  :named refinement_kinding_Tm_refine_aee563b9bb8b1a9c669eb192f7ad5a48))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(265,23-265,33); use=FStar.List.Tot.Base.fst(266,8-266,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_aee563b9bb8b1a9c669eb192f7ad5a48 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=FStar.List.Tot.Base.fst(265,28-265,31); use=FStar.List.Tot.Base.fst(266,8-266,12)
      (BoxBool_proj_0 (ApplyTT @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_aee563b9bb8b1a9c669eb192f7ad5a48 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_aee563b9bb8b1a9c669eb192f7ad5a48))
  :named refinement_interpretation_Tm_refine_aee563b9bb8b1a9c669eb192f7ad5a48))
; haseq for Tm_refine_aee563b9bb8b1a9c669eb192f7ad5a48
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(265,23-265,33); use=FStar.List.Tot.Base.fst(266,8-266,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_aee563b9bb8b1a9c669eb192f7ad5a48 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_aee563b9bb8b1a9c669eb192f7ad5a48 @u0 @x1 @x2))))
    :qid haseqTm_refine_aee563b9bb8b1a9c669eb192f7ad5a48))
  :named haseqTm_refine_aee563b9bb8b1a9c669eb192f7ad5a48))
; f: (_: a -> bool) -> _: _: list a {_ << l} -> option (x: a{f x})
(declare-fun Tm_arrow_9720801bb53f97838ab0ba8a6725bf41 (Universe) Term)
; kinding_Tm_arrow_9720801bb53f97838ab0ba8a6725bf41
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(262,11-268,61); use=FStar.List.Tot.Base.fst(263,14-268,61)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_9720801bb53f97838ab0ba8a6725bf41 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_9720801bb53f97838ab0ba8a6725bf41 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_9720801bb53f97838ab0ba8a6725bf41))
  :named kinding_Tm_arrow_9720801bb53f97838ab0ba8a6725bf41))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(262,11-268,61); use=FStar.List.Tot.Base.fst(263,14-268,61)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9720801bb53f97838ab0ba8a6725bf41 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9720801bb53f97838ab0ba8a6725bf41 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_9720801bb53f97838ab0ba8a6725bf41))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_9720801bb53f97838ab0ba8a6725bf41))
; interpretation_Tm_arrow_9720801bb53f97838ab0ba8a6725bf41
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(262,11-268,61); use=FStar.List.Tot.Base.fst(263,14-268,61)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9720801bb53f97838ab0ba8a6725bf41 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(262,11-268,61); use=FStar.List.Tot.Base.fst(263,14-268,61)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
          (HasType @x4 (Tm_refine_bad2e9b0c417dacb04b78a2bc6f93071 @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (FStar.Pervasives.Native.option
           @u1
           (Tm_refine_aee563b9bb8b1a9c669eb192f7ad5a48 @u1 @x3 @x2))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_9720801bb53f97838ab0ba8a6725bf41.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(262,11-268,61); use=FStar.List.Tot.Base.fst(263,14-268,61)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_9720801bb53f97838ab0ba8a6725bf41.2))
      ;; def=FStar.List.Tot.Base.fst(262,11-268,61); use=FStar.List.Tot.Base.fst(263,14-268,61)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_9720801bb53f97838ab0ba8a6725bf41.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9720801bb53f97838ab0ba8a6725bf41 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_9720801bb53f97838ab0ba8a6725bf41))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_9720801bb53f97838ab0ba8a6725bf41))
(declare-fun FStar.List.Tot.Base.find@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(266,8-266,12); use=FStar.List.Tot.Base.fst(266,8-266,12)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(266,8-266,12); use=FStar.List.Tot.Base.fst(266,8-266,12)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.find@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.find @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.find@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.find @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.find.1))
    :pattern ((FStar.List.Tot.Base.find@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.find))
  :named token_correspondence_FStar.List.Tot.Base.find))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(266,8-266,12); use=FStar.List.Tot.Base.fst(266,8-266,12)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.find@tok @u0) (Tm_arrow_9720801bb53f97838ab0ba8a6725bf41 @u0))
    :pattern ((FStar.List.Tot.Base.find@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.find))
  :named function_token_typing_FStar.List.Tot.Base.find))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(266,8-266,12); use=FStar.List.Tot.Base.fst(266,8-266,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u0))
      (HasType @x3 (Tm_refine_bad2e9b0c417dacb04b78a2bc6f93071 @u0 @x1)))
     (HasType
      (FStar.List.Tot.Base.find @u0 @x1 @x2 @x3)
      (FStar.Pervasives.Native.option @u0 (Tm_refine_aee563b9bb8b1a9c669eb192f7ad5a48 @u0 @x2 @x1))))
    :pattern ((FStar.List.Tot.Base.find @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.find))
  :named typing_FStar.List.Tot.Base.find))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_abc00871b2044dc88b02f3d89a7517a8 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(265,23-265,33); use=FStar.List.Tot.Base.fst(266,22-268,61)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_abc00871b2044dc88b02f3d89a7517a8 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_abc00871b2044dc88b02f3d89a7517a8 @u0) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_abc00871b2044dc88b02f3d89a7517a8))
  :named refinement_kinding_Tm_refine_abc00871b2044dc88b02f3d89a7517a8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(265,23-265,33); use=FStar.List.Tot.Base.fst(266,22-268,61)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_abc00871b2044dc88b02f3d89a7517a8 @u2))
     (and
      (HasTypeFuel @u0 @x1 x_cc3e19e731381d28437f8dd929303fb2_1)
      ;; def=FStar.List.Tot.Base.fst(265,28-265,31); use=FStar.List.Tot.Base.fst(266,22-268,61)
      (BoxBool_proj_0 (ApplyTT x_3d16529cb0c250fd3875b95dc499ca4f_2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_abc00871b2044dc88b02f3d89a7517a8 @u2)))
    :qid refinement_interpretation_Tm_refine_abc00871b2044dc88b02f3d89a7517a8))
  :named refinement_interpretation_Tm_refine_abc00871b2044dc88b02f3d89a7517a8))
; haseq for Tm_refine_abc00871b2044dc88b02f3d89a7517a8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(265,23-265,33); use=FStar.List.Tot.Base.fst(266,22-268,61)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_abc00871b2044dc88b02f3d89a7517a8 @u0)))
     (Valid (Prims.hasEq @u0 x_cc3e19e731381d28437f8dd929303fb2_1)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_abc00871b2044dc88b02f3d89a7517a8 @u0))))
    :qid haseqTm_refine_abc00871b2044dc88b02f3d89a7517a8))
  :named haseqTm_refine_abc00871b2044dc88b02f3d89a7517a8))



; Encoding query formula : forall (k: Prims.pure_post (FStar.Pervasives.Native.option (x: a{f x}))).
;   (forall (x: FStar.Pervasives.Native.option (x: a{f x})). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: a) (b: Prims.list a).
;         l == b :: b ==>
;         (forall (k: Prims.pure_post (FStar.Pervasives.Native.option (x: a{f x}))).
;             (forall (x: FStar.Pervasives.Native.option (x: a{f x})).
;                 {:pattern Prims.guard_free (k x)}
;                 k x) ==>
;             (f b == true ==> f b) /\
;             (~(f b = true) ==> (forall (b: Prims.bool). f b == b ==> b << l)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec find’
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
       (HasType
        @x0
        (Prims.pure_post
         uu___198
         (FStar.Pervasives.Native.option
          uu___198
          (Tm_refine_abc00871b2044dc88b02f3d89a7517a8 uu___198))))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(266,22-268,61)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(266,22-268,61)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(266,22-268,61)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(266,22-268,61)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(266,18-266,19); use=FStar.List.Tot.Base.fst(266,28-266,29)
        (and
         ;; def=FStar.List.Tot.Base.fst(266,18-266,19); use=FStar.List.Tot.Base.fst(266,28-266,29)
         (not
          ;; def=FStar.List.Tot.Base.fst(266,18-266,19); use=FStar.List.Tot.Base.fst(266,28-266,29)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___198
            x_cc3e19e731381d28437f8dd929303fb2_1
            x_e09fce3b5af24228a172cf0056dbbce6_3)))
         ;; def=FStar.List.Tot.Base.fst(266,18-266,19); use=FStar.List.Tot.Base.fst(266,28-266,29)
         (not
          ;; def=FStar.List.Tot.Base.fst(266,18-266,19); use=FStar.List.Tot.Base.fst(266,28-266,29)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___198
            x_cc3e19e731381d28437f8dd929303fb2_1
            x_e09fce3b5af24228a172cf0056dbbce6_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(266,22-268,61)
        (not
         ;; def=FStar.List.Tot.Base.fst(266,18-266,19); use=FStar.List.Tot.Base.fst(266,28-266,29)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___198
           x_cc3e19e731381d28437f8dd929303fb2_1
           x_e09fce3b5af24228a172cf0056dbbce6_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(266,22-268,61)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_cc3e19e731381d28437f8dd929303fb2_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(266,22-268,61)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___198 x_cc3e19e731381d28437f8dd929303fb2_1))
               ;; def=FStar.List.Tot.Base.fst(266,18-268,10); use=FStar.List.Tot.Base.fst(266,28-268,10)
               (=
                x_e09fce3b5af24228a172cf0056dbbce6_3
                (Prims.Cons uu___198 x_cc3e19e731381d28437f8dd929303fb2_1 @x1 @x2)))
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Prims.pure_post
                    uu___198
                    (FStar.Pervasives.Native.option
                     uu___198
                     (Tm_refine_abc00871b2044dc88b02f3d89a7517a8 uu___198))))
                  ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(266,22-268,61)
                  (forall ((@x4 Term))
                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(266,22-268,61)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(266,22-268,61)
                     (ApplyTT @x3 @x4))
                    :pattern ((ApplyTT @x3 @x4))
                    :qid @query.5)))
                 ;; def=Prims.fst(355,2-355,39); use=FStar.List.Tot.Base.fst(266,22-268,61)
                 (and
                  (implies
                   ;; def=FStar.List.Tot.Base.fst(268,17-268,21); use=FStar.List.Tot.Base.fst(268,17-268,21)
                   (= (ApplyTT x_3d16529cb0c250fd3875b95dc499ca4f_2 @x1) (BoxBool true))
                   ;; def=FStar.List.Tot.Base.fst(268,38-268,41); use=FStar.List.Tot.Base.fst(268,44-268,46)
                   (or
                    label_2
                    ;; def=FStar.List.Tot.Base.fst(268,38-268,41); use=FStar.List.Tot.Base.fst(268,44-268,46)
                    (BoxBool_proj_0 (ApplyTT x_3d16529cb0c250fd3875b95dc499ca4f_2 @x1))))
                  (implies
                   ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(266,22-268,61)
                   (not
                    ;; def=FStar.List.Tot.Base.fst(268,17-268,21); use=FStar.List.Tot.Base.fst(268,17-268,21)
                    (= (ApplyTT x_3d16529cb0c250fd3875b95dc499ca4f_2 @x1) (BoxBool true)))
                   ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(266,22-268,61)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.bool)
                       ;; def=FStar.List.Tot.Base.fst(268,17-268,61); use=FStar.List.Tot.Base.fst(268,17-268,61)
                       (= (ApplyTT x_3d16529cb0c250fd3875b95dc499ca4f_2 @x1) @x4))
                      ;; def=FStar.List.Tot.Base.fst(266,22-268,61); use=FStar.List.Tot.Base.fst(268,59-268,61)
                      (or
                       label_3
                       ;; def=FStar.List.Tot.Base.fst(266,22-268,61); use=FStar.List.Tot.Base.fst(268,59-268,61)
                       (Valid
                        ;; def=FStar.List.Tot.Base.fst(266,22-268,61); use=FStar.List.Tot.Base.fst(268,59-268,61)
                        (Prims.precedes
                         uu___198
                         uu___198
                         (Prims.list uu___198 x_cc3e19e731381d28437f8dd929303fb2_1)
                         (Prims.list uu___198 x_cc3e19e731381d28437f8dd929303fb2_1)
                         @x2
                         x_e09fce3b5af24228a172cf0056dbbce6_3))))
                     :qid @query.6)))))
                :qid @query.4)))
             :qid @query.3)))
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

; QUERY ID: (FStar.List.Tot.Base.find, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___168 () Universe)
; a : Type (Type)
(declare-fun x_d3a455263d4962d753bc207af816183a_1 () Term)
; binder_x_d3a455263d4962d753bc207af816183a_1
;;; Fact-ids: 
(assert
 (! (HasType x_d3a455263d4962d753bc207af816183a_1 (Tm_type uu___168))
  :named binder_x_d3a455263d4962d753bc207af816183a_1))
; f : _: a -> Prims.bool (_: a -> Prims.bool)
(declare-fun x_280a013ea8cdeb670d2c050f302ff7dc_2 () Term)
; _: a -> bool
(declare-fun Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574 (Universe) Term)
; kinding_Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(276,37-277,17); use=FStar.List.Tot.Base.fst(277,8-277,17)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574))
  :named kinding_Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(276,37-277,17); use=FStar.List.Tot.Base.fst(277,8-277,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574))
; interpretation_Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(276,37-277,17); use=FStar.List.Tot.Base.fst(277,8-277,17)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(276,37-277,17); use=FStar.List.Tot.Base.fst(277,8-277,17)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_d3a455263d4962d753bc207af816183a_1)
         (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574))
; binder_x_280a013ea8cdeb670d2c050f302ff7dc_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_280a013ea8cdeb670d2c050f302ff7dc_2
   (Tm_arrow_d91a61fea0eaf3a62d9b099a52f03574 uu___168))
  :named binder_x_280a013ea8cdeb670d2c050f302ff7dc_2))
; uu___2 : Prims.list a (Prims.list a)
(declare-fun x_640a465c4fbea02f028f7c9c9da8b544_3 () Term)
; binder_x_640a465c4fbea02f028f7c9c9da8b544_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_640a465c4fbea02f028f7c9c9da8b544_3
   (Prims.list uu___168 x_d3a455263d4962d753bc207af816183a_1))
  :named binder_x_640a465c4fbea02f028f7c9c9da8b544_3))

(declare-fun Tm_refine_0a3f4cf3f9c7dd8ff98e661fe12aef0e (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(276,46-279,59); use=FStar.List.Tot.Base.fst(276,46-279,59)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_0a3f4cf3f9c7dd8ff98e661fe12aef0e @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0a3f4cf3f9c7dd8ff98e661fe12aef0e @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0a3f4cf3f9c7dd8ff98e661fe12aef0e))
  :named refinement_kinding_Tm_refine_0a3f4cf3f9c7dd8ff98e661fe12aef0e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(276,46-279,59); use=FStar.List.Tot.Base.fst(276,46-279,59)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0a3f4cf3f9c7dd8ff98e661fe12aef0e @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(277,22-279,59); use=FStar.List.Tot.Base.fst(277,22-279,59)
      ;; def=FStar.List.Tot.Base.fst(277,22-279,59); use=FStar.List.Tot.Base.fst(277,22-279,59)
      (Valid
       ;; def=FStar.List.Tot.Base.fst(277,22-279,59); use=FStar.List.Tot.Base.fst(277,22-279,59)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_d3a455263d4962d753bc207af816183a_1)
        @x1
        x_640a465c4fbea02f028f7c9c9da8b544_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0a3f4cf3f9c7dd8ff98e661fe12aef0e @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_0a3f4cf3f9c7dd8ff98e661fe12aef0e))
  :named refinement_interpretation_Tm_refine_0a3f4cf3f9c7dd8ff98e661fe12aef0e))
; haseq for Tm_refine_0a3f4cf3f9c7dd8ff98e661fe12aef0e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(276,46-279,59); use=FStar.List.Tot.Base.fst(276,46-279,59)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0a3f4cf3f9c7dd8ff98e661fe12aef0e @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_0a3f4cf3f9c7dd8ff98e661fe12aef0e @u0 @x1))))
    :qid haseqTm_refine_0a3f4cf3f9c7dd8ff98e661fe12aef0e))
  :named haseqTm_refine_0a3f4cf3f9c7dd8ff98e661fe12aef0e))
(declare-fun FStar.List.Tot.Base.filter (Universe Term Term Term) Term)


; f: (_: a -> bool) -> l: list a {l << _} -> list a
(declare-fun Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388 (Universe) Term)
; kinding_Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(276,14-279,59); use=FStar.List.Tot.Base.fst(276,28-279,59)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388))
  :named kinding_Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(276,14-279,59); use=FStar.List.Tot.Base.fst(276,28-279,59)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388))
; interpretation_Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(276,14-279,59); use=FStar.List.Tot.Base.fst(276,28-279,59)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(276,14-279,59); use=FStar.List.Tot.Base.fst(276,28-279,59)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
          (HasType @x4 (Tm_refine_0a3f4cf3f9c7dd8ff98e661fe12aef0e @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) (Prims.list @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(276,14-279,59); use=FStar.List.Tot.Base.fst(276,28-279,59)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388.2))
      ;; def=FStar.List.Tot.Base.fst(276,14-279,59); use=FStar.List.Tot.Base.fst(276,28-279,59)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388))
(declare-fun FStar.List.Tot.Base.filter@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(277,8-277,14); use=FStar.List.Tot.Base.fst(277,8-277,14)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(277,8-277,14); use=FStar.List.Tot.Base.fst(277,8-277,14)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.filter@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.filter @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.filter@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.filter @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.filter.1))
    :pattern ((FStar.List.Tot.Base.filter@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.filter))
  :named token_correspondence_FStar.List.Tot.Base.filter))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(277,8-277,14); use=FStar.List.Tot.Base.fst(277,8-277,14)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.filter@tok @u0) (Tm_arrow_bda056c5a3a89f786e6fe4b49f27f388 @u0))
    :pattern ((FStar.List.Tot.Base.filter@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.filter))
  :named function_token_typing_FStar.List.Tot.Base.filter))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(277,8-277,14); use=FStar.List.Tot.Base.fst(277,8-277,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u0))
      (HasType @x3 (Tm_refine_0a3f4cf3f9c7dd8ff98e661fe12aef0e @u0 @x1)))
     (HasType (FStar.List.Tot.Base.filter @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.filter @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.filter))
  :named typing_FStar.List.Tot.Base.filter))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list a)).
;   (forall (x: Prims.list a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? _) /\ ~(Cons? _) ==> Prims.l_False) /\
;   (~(Nil? _) ==>
;     (forall (b: a) (b: Prims.list a).
;         _ == b :: b ==>
;         (forall (k: Prims.pure_post (Prims.list a)).
;             (forall (x: Prims.list a). {:pattern Prims.guard_free (k x)} k x) ==>
;             (f b == true ==> b << _) /\
;             (~(f b = true) ==> (forall (b: Prims.bool). f b == b ==> b << _)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec filter’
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
       (HasType
        @x0
        (Prims.pure_post uu___168 (Prims.list uu___168 x_d3a455263d4962d753bc207af816183a_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(277,22-279,59)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(277,22-279,59)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(277,22-279,59)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(277,22-279,59)
      (and
       (implies
        ;; def=FStar.List.Tot.Base.fst(277,22-279,59); use=FStar.List.Tot.Base.fst(277,22-279,59)
        (and
         ;; def=FStar.List.Tot.Base.fst(277,22-279,59); use=FStar.List.Tot.Base.fst(277,22-279,59)
         (not
          ;; def=FStar.List.Tot.Base.fst(277,22-279,59); use=FStar.List.Tot.Base.fst(277,22-279,59)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___168
            x_d3a455263d4962d753bc207af816183a_1
            x_640a465c4fbea02f028f7c9c9da8b544_3)))
         ;; def=FStar.List.Tot.Base.fst(277,22-279,59); use=FStar.List.Tot.Base.fst(277,22-279,59)
         (not
          ;; def=FStar.List.Tot.Base.fst(277,22-279,59); use=FStar.List.Tot.Base.fst(277,22-279,59)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___168
            x_d3a455263d4962d753bc207af816183a_1
            x_640a465c4fbea02f028f7c9c9da8b544_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(277,22-279,59)
        (not
         ;; def=FStar.List.Tot.Base.fst(277,22-279,59); use=FStar.List.Tot.Base.fst(277,22-279,59)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___168
           x_d3a455263d4962d753bc207af816183a_1
           x_640a465c4fbea02f028f7c9c9da8b544_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(277,22-279,59)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_d3a455263d4962d753bc207af816183a_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(277,22-279,59)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___168 x_d3a455263d4962d753bc207af816183a_1))
               ;; def=FStar.List.Tot.Base.fst(277,22-279,59); use=FStar.List.Tot.Base.fst(277,22-279,59)
               (=
                x_640a465c4fbea02f028f7c9c9da8b544_3
                (Prims.Cons uu___168 x_d3a455263d4962d753bc207af816183a_1 @x1 @x2)))
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Prims.pure_post
                    uu___168
                    (Prims.list uu___168 x_d3a455263d4962d753bc207af816183a_1)))
                  ;; def=Prims.fst(368,29-368,90); use=FStar.List.Tot.Base.fst(277,22-279,59)
                  (forall ((@x4 Term))
                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(277,22-279,59)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(277,22-279,59)
                     (ApplyTT @x3 @x4))
                    :pattern ((ApplyTT @x3 @x4))
                    :qid @query.5)))
                 ;; def=Prims.fst(355,2-355,39); use=FStar.List.Tot.Base.fst(277,22-279,59)
                 (and
                  (implies
                   ;; def=FStar.List.Tot.Base.fst(279,17-279,21); use=FStar.List.Tot.Base.fst(279,17-279,21)
                   (= (ApplyTT x_280a013ea8cdeb670d2c050f302ff7dc_2 @x1) (BoxBool true))
                   ;; def=FStar.List.Tot.Base.fst(277,22-279,59); use=FStar.List.Tot.Base.fst(279,40-279,42)
                   (or
                    label_2
                    ;; def=FStar.List.Tot.Base.fst(277,22-279,59); use=FStar.List.Tot.Base.fst(279,40-279,42)
                    (Valid
                     ;; def=FStar.List.Tot.Base.fst(277,22-279,59); use=FStar.List.Tot.Base.fst(279,40-279,42)
                     (Prims.precedes
                      uu___168
                      uu___168
                      (Prims.list uu___168 x_d3a455263d4962d753bc207af816183a_1)
                      (Prims.list uu___168 x_d3a455263d4962d753bc207af816183a_1)
                      @x2
                      x_640a465c4fbea02f028f7c9c9da8b544_3))))
                  (implies
                   ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(277,22-279,59)
                   (not
                    ;; def=FStar.List.Tot.Base.fst(279,17-279,21); use=FStar.List.Tot.Base.fst(279,17-279,21)
                    (= (ApplyTT x_280a013ea8cdeb670d2c050f302ff7dc_2 @x1) (BoxBool true)))
                   ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(277,22-279,59)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.bool)
                       ;; def=FStar.List.Tot.Base.fst(279,17-279,59); use=FStar.List.Tot.Base.fst(279,17-279,59)
                       (= (ApplyTT x_280a013ea8cdeb670d2c050f302ff7dc_2 @x1) @x4))
                      ;; def=FStar.List.Tot.Base.fst(277,22-279,59); use=FStar.List.Tot.Base.fst(279,57-279,59)
                      (or
                       label_3
                       ;; def=FStar.List.Tot.Base.fst(277,22-279,59); use=FStar.List.Tot.Base.fst(279,57-279,59)
                       (Valid
                        ;; def=FStar.List.Tot.Base.fst(277,22-279,59); use=FStar.List.Tot.Base.fst(279,57-279,59)
                        (Prims.precedes
                         uu___168
                         uu___168
                         (Prims.list uu___168 x_d3a455263d4962d753bc207af816183a_1)
                         (Prims.list uu___168 x_d3a455263d4962d753bc207af816183a_1)
                         @x2
                         x_640a465c4fbea02f028f7c9c9da8b544_3))))
                     :qid @query.6)))))
                :qid @query.4)))
             :qid @query.3)))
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

; QUERY ID: (FStar.List.Tot.Base.filter, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.filter (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.filter.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.memP (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.memP.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_or (Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.filter; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(277,8-277,14); use=FStar.List.Tot.Base.fst(277,8-277,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.filter @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.filter.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.filter @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.filter.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.filter.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.memP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.memP @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.memP.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.memP @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.memP.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.memP.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.filter; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(277,8-277,14); use=FStar.List.Tot.Base.fst(277,8-277,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.filter.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.filter.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.filter.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.filter.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.filter.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.memP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.memP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.memP.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.memP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.memP.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.memP.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.filter
;;; Fact-ids: Name FStar.List.Tot.Base.filter; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(277,8-277,14); use=FStar.List.Tot.Base.fst(277,8-277,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.filter.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        (Prims.Nil @u1 @x2)
        (ite
         (is-Prims.Cons @lb5)
         (let ((@lb6 (ApplyTT @x3 (Prims.Cons_@hd @lb5))))
          (ite
           (= @lb6 (BoxBool true))
           (Prims.Cons
            @u1
            @x2
            (Prims.Cons_@hd @lb5)
            (FStar.List.Tot.Base.filter.fuel_instrumented @u0 @u1 @x2 @x3 (Prims.Cons_@tl @lb5)))
           (FStar.List.Tot.Base.filter.fuel_instrumented @u0 @u1 @x2 @x3 (Prims.Cons_@tl @lb5))))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.filter.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.filter.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.filter.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.memP
;;; Fact-ids: Name FStar.List.Tot.Base.memP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 @x2) (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.memP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        Prims.l_False
        (ite
         (is-Prims.Cons @lb5)
         (Prims.l_or
          (Prims.eq2 @u1 @x2 @x3 (Prims.Cons_@hd @lb5))
          (FStar.List.Tot.Base.memP.fuel_instrumented @u0 @u1 @x2 @x3 (Prims.Cons_@tl @lb5)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.memP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.memP.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.memP.fuel_instrumented))
; False interpretation
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (iff false (Valid Prims.l_False)) :named false_interp))
; function token typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named function_token_typing_Prims.l_False))
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.filter; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(277,8-277,14); use=FStar.List.Tot.Base.fst(277,8-277,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType
      (FStar.List.Tot.Base.filter.fuel_instrumented @u0 @u1 @x2 @x3 @x4)
      (Prims.list @u1 @x2)))
    :pattern ((FStar.List.Tot.Base.filter.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.filter.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.filter.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.memP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 @x2) (HasType @x4 (Prims.list @u1 @x2)))
     (HasType (FStar.List.Tot.Base.memP.fuel_instrumented @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.List.Tot.Base.memP.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.memP.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.memP.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.filter; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(277,8-277,14); use=FStar.List.Tot.Base.fst(277,8-277,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u0))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.filter @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.filter @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.filter))
  :named typing_FStar.List.Tot.Base.filter))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.memP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.memP @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.List.Tot.Base.memP @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.memP))
  :named typing_FStar.List.Tot.Base.memP))
; free var typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
; free var typing
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! ;; def=Prims.fst(181,11-181,15); use=Prims.fst(181,11-181,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (HasType @x1 Prims.prop))
     (HasType (Prims.l_or @x0 @x1) Prims.prop))
    :pattern ((Prims.l_or @x0 @x1))
    :qid typing_Prims.l_or))
  :named typing_Prims.l_or))
(push) ;; push{1
; universe local constant
(declare-fun uu___398 () Universe)
; a : Type (Type)
(declare-fun x_126ce16fd860aa818e6fb7aebf0857c5_1 () Term)
; binder_x_126ce16fd860aa818e6fb7aebf0857c5_1
;;; Fact-ids: 
(assert
 (! (HasType x_126ce16fd860aa818e6fb7aebf0857c5_1 (Tm_type uu___398))
  :named binder_x_126ce16fd860aa818e6fb7aebf0857c5_1))
; f : _: a -> Prims.bool (_: a -> Prims.bool)
(declare-fun x_71e490480ac8578b187fb81d9a2428f4_2 () Term)
; _: a -> bool
(declare-fun Tm_arrow_f8dbc804b24290e410dbac2d08556e03 (Universe) Term)
; kinding_Tm_arrow_f8dbc804b24290e410dbac2d08556e03
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(284,21-284,48); use=FStar.List.Tot.Base.fst(284,35-284,48)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_f8dbc804b24290e410dbac2d08556e03 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_f8dbc804b24290e410dbac2d08556e03 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_f8dbc804b24290e410dbac2d08556e03))
  :named kinding_Tm_arrow_f8dbc804b24290e410dbac2d08556e03))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(284,21-284,48); use=FStar.List.Tot.Base.fst(284,35-284,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f8dbc804b24290e410dbac2d08556e03 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f8dbc804b24290e410dbac2d08556e03 @u2)))
    :qid FStar.List.Tot.Base_pre_typing_Tm_arrow_f8dbc804b24290e410dbac2d08556e03))
  :named FStar.List.Tot.Base_pre_typing_Tm_arrow_f8dbc804b24290e410dbac2d08556e03))
; interpretation_Tm_arrow_f8dbc804b24290e410dbac2d08556e03
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Tot.Base.fst(284,21-284,48); use=FStar.List.Tot.Base.fst(284,35-284,48)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f8dbc804b24290e410dbac2d08556e03 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(284,21-284,48); use=FStar.List.Tot.Base.fst(284,35-284,48)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_126ce16fd860aa818e6fb7aebf0857c5_1)
         (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_f8dbc804b24290e410dbac2d08556e03.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f8dbc804b24290e410dbac2d08556e03 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_f8dbc804b24290e410dbac2d08556e03))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_f8dbc804b24290e410dbac2d08556e03))
; binder_x_71e490480ac8578b187fb81d9a2428f4_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_71e490480ac8578b187fb81d9a2428f4_2
   (Tm_arrow_f8dbc804b24290e410dbac2d08556e03 uu___398))
  :named binder_x_71e490480ac8578b187fb81d9a2428f4_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_57d712e6e67a525837c5e5ab759de5b2_3 () Term)
; binder_x_57d712e6e67a525837c5e5ab759de5b2_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_57d712e6e67a525837c5e5ab759de5b2_3
   (Prims.list uu___398 x_126ce16fd860aa818e6fb7aebf0857c5_1))
  :named binder_x_57d712e6e67a525837c5e5ab759de5b2_3))
; x : a (a)
(declare-fun x_c9d85219f0984f4ef2b662c10dd66abb_4 () Term)
; binder_x_c9d85219f0984f4ef2b662c10dd66abb_4
;;; Fact-ids: 
(assert
 (! (HasType x_c9d85219f0984f4ef2b662c10dd66abb_4 x_126ce16fd860aa818e6fb7aebf0857c5_1)
  :named binder_x_c9d85219f0984f4ef2b662c10dd66abb_4))
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.Tot.Base.mem_filter (Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.Tot.Base.mem_filter@tok (Universe) Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       (FStar.List.Tot.Base.memP x (FStar.List.Tot.Base.filter f l) <==>
;         FStar.List.Tot.Base.memP x l /\ f x) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;       (l == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Nil? l) ==>
;         (forall (b: a) (b: Prims.list a).
;             l == b :: b ==>
;             (b << l \/ b === l /\ x << x) /\
;             (forall (any_result: a).
;                 x == any_result ==>
;                 (forall (pure_result: Prims.unit).
;                     (FStar.List.Tot.Base.memP x (FStar.List.Tot.Base.filter f b) <==>
;                       FStar.List.Tot.Base.memP x b /\ f x) ==>
;                     k pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec mem_filter’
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
   ;; def=FStar.List.Tot.Base.fst(286,2-288,33); use=FStar.List.Tot.Base.fst(286,2-288,33)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(286,2-288,33)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.List.Tot.Base.fst(285,12-285,54); use=FStar.List.Tot.Base.fst(286,2-288,33)
           (or
            label_2
            ;; def=FStar.List.Tot.Base.fst(285,12-285,54); use=FStar.List.Tot.Base.fst(286,2-288,33)
            (iff
             ;; def=FStar.List.Tot.Base.fst(285,13-285,32); use=FStar.List.Tot.Base.fst(286,2-288,33)
             (Valid
              ;; def=FStar.List.Tot.Base.fst(285,13-285,32); use=FStar.List.Tot.Base.fst(286,2-288,33)
              (FStar.List.Tot.Base.memP
               uu___398
               x_126ce16fd860aa818e6fb7aebf0857c5_1
               x_c9d85219f0984f4ef2b662c10dd66abb_4
               (FStar.List.Tot.Base.filter
                uu___398
                x_126ce16fd860aa818e6fb7aebf0857c5_1
                x_71e490480ac8578b187fb81d9a2428f4_2
                x_57d712e6e67a525837c5e5ab759de5b2_3)))
             ;; def=FStar.List.Tot.Base.fst(285,38-285,53); use=FStar.List.Tot.Base.fst(286,2-288,33)
             (and
              ;; def=FStar.List.Tot.Base.fst(285,38-285,46); use=FStar.List.Tot.Base.fst(286,2-288,33)
              (Valid
               ;; def=FStar.List.Tot.Base.fst(285,38-285,46); use=FStar.List.Tot.Base.fst(286,2-288,33)
               (FStar.List.Tot.Base.memP
                uu___398
                x_126ce16fd860aa818e6fb7aebf0857c5_1
                x_c9d85219f0984f4ef2b662c10dd66abb_4
                x_57d712e6e67a525837c5e5ab759de5b2_3))
              ;; def=FStar.List.Tot.Base.fst(285,50-285,53); use=FStar.List.Tot.Base.fst(286,2-288,33)
              (BoxBool_proj_0
               (ApplyTT x_71e490480ac8578b187fb81d9a2428f4_2 x_c9d85219f0984f4ef2b662c10dd66abb_4))))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(286,2-288,33)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(286,2-288,33)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(286,2-288,33)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(286,2-288,33)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.List.Tot.Base.fst(286,2-288,33)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.List.Tot.Base.fst(286,2-288,33)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.List.Tot.Base.fst(286,2-288,33)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.List.Tot.Base.fst(286,2-288,33)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(286,2-288,33)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Tot.Base.fst(286,2-288,33)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(286,2-288,33)
         (and
          (implies
           ;; def=FStar.List.Tot.Base.fst(284,52-284,53); use=FStar.List.Tot.Base.fst(286,8-286,9)
           (and
            ;; def=FStar.List.Tot.Base.fst(284,52-284,53); use=FStar.List.Tot.Base.fst(286,8-286,9)
            (not
             ;; def=FStar.List.Tot.Base.fst(284,52-284,53); use=FStar.List.Tot.Base.fst(286,8-286,9)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___398
               x_126ce16fd860aa818e6fb7aebf0857c5_1
               x_57d712e6e67a525837c5e5ab759de5b2_3)))
            ;; def=FStar.List.Tot.Base.fst(284,52-284,53); use=FStar.List.Tot.Base.fst(286,8-286,9)
            (not
             ;; def=FStar.List.Tot.Base.fst(284,52-284,53); use=FStar.List.Tot.Base.fst(286,8-286,9)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___398
               x_126ce16fd860aa818e6fb7aebf0857c5_1
               x_57d712e6e67a525837c5e5ab759de5b2_3))))
           label_3)
          (implies
           ;; def=FStar.List.Tot.Base.fst(284,52-287,6); use=FStar.List.Tot.Base.fst(286,8-287,6)
           (=
            x_57d712e6e67a525837c5e5ab759de5b2_3
            (Prims.Nil uu___398 x_126ce16fd860aa818e6fb7aebf0857c5_1))
           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(286,2-288,33)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.List.Tot.Base.fst(286,2-288,33)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Tot.Base.fst(286,2-288,33)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.List.Tot.Base.fst(286,2-288,33)
           (not
            ;; def=FStar.List.Tot.Base.fst(284,52-284,53); use=FStar.List.Tot.Base.fst(286,8-286,9)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___398
              x_126ce16fd860aa818e6fb7aebf0857c5_1
              x_57d712e6e67a525837c5e5ab759de5b2_3)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(286,2-288,33)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_126ce16fd860aa818e6fb7aebf0857c5_1)
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Tot.Base.fst(286,2-288,33)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___398 x_126ce16fd860aa818e6fb7aebf0857c5_1))
                  ;; def=FStar.List.Tot.Base.fst(284,52-288,12); use=FStar.List.Tot.Base.fst(286,8-288,12)
                  (=
                   x_57d712e6e67a525837c5e5ab759de5b2_3
                   (Prims.Cons uu___398 x_126ce16fd860aa818e6fb7aebf0857c5_1 @x2 @x3)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.List.Tot.Base.fst(286,2-288,33)
                 (and
                  ;; def=FStar.List.Tot.Base.fst(284,52-288,33); use=FStar.List.Tot.Base.fst(288,32-288,33)
                  (or
                   label_4
                   ;; def=FStar.List.Tot.Base.fst(286,2-288,33); use=FStar.List.Tot.Base.fst(288,32-288,33)
                   (Valid
                    ;; def=FStar.List.Tot.Base.fst(286,2-288,33); use=FStar.List.Tot.Base.fst(288,32-288,33)
                    (Prims.precedes
                     uu___398
                     uu___398
                     (Prims.list uu___398 x_126ce16fd860aa818e6fb7aebf0857c5_1)
                     (Prims.list uu___398 x_126ce16fd860aa818e6fb7aebf0857c5_1)
                     @x3
                     x_57d712e6e67a525837c5e5ab759de5b2_3))
                   ;; def=FStar.List.Tot.Base.fst(284,52-288,33); use=FStar.List.Tot.Base.fst(288,32-288,33)
                   (and
                    ;; def=FStar.List.Tot.Base.fst(284,52-284,53); use=FStar.List.Tot.Base.fst(288,32-288,33)
                    (Valid
                     ;; def=FStar.List.Tot.Base.fst(284,52-284,53); use=FStar.List.Tot.Base.fst(288,32-288,33)
                     (Prims.op_Equals_Equals_Equals
                      uu___398
                      (Prims.list uu___398 x_126ce16fd860aa818e6fb7aebf0857c5_1)
                      (Prims.list uu___398 x_126ce16fd860aa818e6fb7aebf0857c5_1)
                      @x3
                      x_57d712e6e67a525837c5e5ab759de5b2_3))
                    ;; def=FStar.List.Tot.Base.fst(286,2-288,33); use=FStar.List.Tot.Base.fst(288,32-288,33)
                    (Valid
                     ;; def=FStar.List.Tot.Base.fst(286,2-288,33); use=FStar.List.Tot.Base.fst(288,32-288,33)
                     (Prims.precedes
                      uu___398
                      uu___398
                      x_126ce16fd860aa818e6fb7aebf0857c5_1
                      x_126ce16fd860aa818e6fb7aebf0857c5_1
                      x_c9d85219f0984f4ef2b662c10dd66abb_4
                      x_c9d85219f0984f4ef2b662c10dd66abb_4))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.List.Tot.Base.fst(286,2-288,33)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 x_126ce16fd860aa818e6fb7aebf0857c5_1)
                      ;; def=FStar.List.Tot.Base.fst(284,64-284,65); use=FStar.List.Tot.Base.fst(286,2-288,33)
                      (= x_c9d85219f0984f4ef2b662c10dd66abb_4 @x4))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.List.Tot.Base.fst(288,16-288,26)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.unit)
                         ;; def=FStar.List.Tot.Base.fst(285,12-285,54); use=FStar.List.Tot.Base.fst(288,16-288,26)
                         (iff
                          ;; def=FStar.List.Tot.Base.fst(285,13-285,32); use=FStar.List.Tot.Base.fst(288,16-288,26)
                          (Valid
                           ;; def=FStar.List.Tot.Base.fst(285,13-285,32); use=FStar.List.Tot.Base.fst(288,16-288,26)
                           (FStar.List.Tot.Base.memP
                            uu___398
                            x_126ce16fd860aa818e6fb7aebf0857c5_1
                            x_c9d85219f0984f4ef2b662c10dd66abb_4
                            (FStar.List.Tot.Base.filter
                             uu___398
                             x_126ce16fd860aa818e6fb7aebf0857c5_1
                             x_71e490480ac8578b187fb81d9a2428f4_2
                             @x3)))
                          ;; def=FStar.List.Tot.Base.fst(285,38-285,53); use=FStar.List.Tot.Base.fst(288,16-288,26)
                          (and
                           ;; def=FStar.List.Tot.Base.fst(285,38-285,46); use=FStar.List.Tot.Base.fst(288,16-288,26)
                           (Valid
                            ;; def=FStar.List.Tot.Base.fst(285,38-285,46); use=FStar.List.Tot.Base.fst(288,16-288,26)
                            (FStar.List.Tot.Base.memP
                             uu___398
                             x_126ce16fd860aa818e6fb7aebf0857c5_1
                             x_c9d85219f0984f4ef2b662c10dd66abb_4
                             @x3))
                           ;; def=FStar.List.Tot.Base.fst(285,50-285,53); use=FStar.List.Tot.Base.fst(288,16-288,26)
                           (BoxBool_proj_0
                            (ApplyTT
                             x_71e490480ac8578b187fb81d9a2428f4_2
                             x_c9d85219f0984f4ef2b662c10dd66abb_4)))))
                        ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(288,16-288,26)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.List.Tot.Base.fst(288,16-288,26)
                         (ApplyTT @x1 @x5)))
                       :qid @query.8)))
                    :qid @query.7))))
                :qid @query.6)))
             :qid @query.5)))))
        :qid @query.2)))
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

; QUERY ID: (FStar.List.Tot.Base.mem_filter, 1)
; STATUS: unsat
