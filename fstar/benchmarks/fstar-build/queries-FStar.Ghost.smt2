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
(declare-fun FStar.Ghost.E (Universe Term Term) Term)
; Projector
(declare-fun FStar.Ghost.E_@0 (Term) Universe)
; Projector
(declare-fun FStar.Ghost.E_@_0 (Term) Term)
; Projector
(declare-fun FStar.Ghost.E_@a (Term) Term)
(declare-fun FStar.Ghost.bind (Universe Universe Term Term Term Term) Term)
; Constructor
(declare-fun FStar.Ghost.erased (Universe Term) Term)
; token
(declare-fun FStar.Ghost.erased@tok (Universe) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.return (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
; _: a -> erased b
(declare-fun Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac (Term Universe Term Universe) Term)
; Discriminator definition
(define-fun is-FStar.Ghost.E ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 111)
  (=
   __@x0
   (FStar.Ghost.E (FStar.Ghost.E_@0 __@x0) (FStar.Ghost.E_@a __@x0) (FStar.Ghost.E_@_0 __@x0)))))
; interpretation_Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac
;;; Fact-ids: Name FStar.Ghost.bind; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(75,11-75,61); use=FStar.Ghost.fsti(75,42-75,61)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.Ghost.fsti(75,11-75,61); use=FStar.Ghost.fsti(75,42-75,61)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) (FStar.Ghost.erased @u2 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Ghost_interpretation_Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac @x1 @u2 @x3 @u4)))
    :qid FStar.Ghost_interpretation_Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac))
  :named FStar.Ghost_interpretation_Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac))
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost; Name FStar.Ghost.E; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fst(21,4-21,5); use=FStar.Ghost.fst(21,4-21,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 111 (Term_constr_id (FStar.Ghost.E @u0 @x1 @x2)))
    :pattern ((FStar.Ghost.E @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Ghost.E))
  :named constructor_distinct_FStar.Ghost.E))
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost; Name FStar.Ghost.E; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fst(20,5-20,11); use=FStar.Ghost.fst(20,5-20,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 104 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; data constructor typing elim
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost; Name FStar.Ghost.E; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fst(21,4-21,5); use=FStar.Ghost.fst(21,4-21,5)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Ghost.E @u1 @x2 @x3) (FStar.Ghost.erased @u1 @x4))
     (and (HasTypeFuel @u0 @x4 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x4)))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Ghost.E @u1 @x2 @x3) (FStar.Ghost.erased @u1 @x4)))
    :qid data_elim_FStar.Ghost.E))
  :named data_elim_FStar.Ghost.E))
; data constructor typing intro
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost; Name FStar.Ghost.E; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fst(21,4-21,5); use=FStar.Ghost.fst(21,4-21,5)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x2 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x2))
     (HasTypeFuel @u0 (FStar.Ghost.E @u1 @x2 @x3) (FStar.Ghost.erased @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (FStar.Ghost.E @u1 @x2 @x3) (FStar.Ghost.erased @u1 @x2)))
    :qid data_typing_intro_FStar.Ghost.E@tok))
  :named data_typing_intro_FStar.Ghost.E@tok))
; Equation for FStar.Ghost.bind
;;; Fact-ids: Name FStar.Ghost.bind; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(75,4-75,8); use=FStar.Ghost.fsti(75,4-75,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Ghost.bind @u0 @u1 @x2 @x3 @x4 @x5) (ApplyTT @x5 (FStar.Ghost.reveal @u0 @x2 @x4)))
    :pattern ((FStar.Ghost.bind @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.Ghost.bind))
  :named equation_FStar.Ghost.bind))
; Equation for FStar.Ghost.hide
;;; Fact-ids: Name FStar.Ghost.hide; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fst(24,4-24,8); use=FStar.Ghost.fst(24,4-24,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Ghost.hide @u0 @x1 @x2) (FStar.Ghost.E @u0 @x1 @x2))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid equation_FStar.Ghost.hide))
  :named equation_FStar.Ghost.hide))
; Equation for FStar.Ghost.return
;;; Fact-ids: Name FStar.Ghost.return; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(72,4-72,10); use=FStar.Ghost.fsti(72,4-72,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Ghost.return @u0 @x1 @x2) (FStar.Ghost.hide @u0 @x1 @x2))
    :pattern ((FStar.Ghost.return @u0 @x1 @x2))
    :qid equation_FStar.Ghost.return))
  :named equation_FStar.Ghost.return))
; Equation for FStar.Ghost.reveal
;;; Fact-ids: Name FStar.Ghost.reveal; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fst(23,4-23,10); use=FStar.Ghost.fst(23,4-23,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Ghost.reveal @u0 @x1 @x2) (let ((@lb3 @x2)) (FStar.Ghost.E_@_0 @lb3)))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid equation_FStar.Ghost.reveal))
  :named equation_FStar.Ghost.reveal))
; fresh token
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost; Name FStar.Ghost.E; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe))
   (! (= 105 (Term_constr_id (FStar.Ghost.erased@tok @u0)))
    :pattern ((FStar.Ghost.erased@tok @u0))
    :qid fresh_token_FStar.Ghost.erased@tok))
  :named fresh_token_FStar.Ghost.erased@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost; Name FStar.Ghost.E; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fst(20,5-20,11); use=FStar.Ghost.fst(20,5-20,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Ghost.erased @u2 @x3))
     (and (is-FStar.Ghost.E @x1) (= @u2 (FStar.Ghost.E_@0 @x1)) (= @x3 (FStar.Ghost.E_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Ghost.erased @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Ghost.erased))
  :named fuel_guarded_inversion_FStar.Ghost.erased))
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost; Name FStar.Ghost.E; Namespace FStar.Ghost
(assert
 (! (and
   ;; def=FStar.Ghost.fst(20,5-20,11); use=FStar.Ghost.fst(20,5-20,11)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Ghost.erased@tok @u0))
     :pattern ((FStar.Ghost.erased@tok @u0))
     :qid kinding_FStar.Ghost.erased@tok))
   ;; def=FStar.Ghost.fst(20,5-20,11); use=FStar.Ghost.fst(20,5-20,11)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Ghost.erased @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Ghost.erased @u0 @x1))
     :qid kinding_FStar.Ghost.erased@tok.1)))
  :named kinding_FStar.Ghost.erased@tok))
; kinding_Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac
;;; Fact-ids: Name FStar.Ghost.bind; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(75,11-75,61); use=FStar.Ghost.fsti(75,42-75,61)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac @x0 @u1 @x2 @u3) (Tm_type (U_max @u1 @u3)))
    :pattern
     ((HasType (Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac @x0 @u1 @x2 @u3) (Tm_type (U_max @u1 @u3))))
    :qid kinding_Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac))
  :named kinding_Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac))
; Projection inverse
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost; Name FStar.Ghost.E; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fst(21,4-21,5); use=FStar.Ghost.fst(21,4-21,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Ghost.E_@0 (FStar.Ghost.E @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Ghost.E @u0 @x1 @x2))
    :qid projection_inverse_FStar.Ghost.E_@0))
  :named projection_inverse_FStar.Ghost.E_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost; Name FStar.Ghost.E; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fst(21,4-21,5); use=FStar.Ghost.fst(21,4-21,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Ghost.E_@_0 (FStar.Ghost.E @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Ghost.E @u0 @x1 @x2))
    :qid projection_inverse_FStar.Ghost.E_@_0))
  :named projection_inverse_FStar.Ghost.E_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost; Name FStar.Ghost.E; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fst(21,4-21,5); use=FStar.Ghost.fst(21,4-21,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Ghost.E_@a (FStar.Ghost.E @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Ghost.E @u0 @x1 @x2))
    :qid projection_inverse_FStar.Ghost.E_@a))
  :named projection_inverse_FStar.Ghost.E_@a))
; subterm ordering
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost; Name FStar.Ghost.E; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fst(21,4-21,5); use=FStar.Ghost.fst(21,4-21,5)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Ghost.E @u1 @x2 @x3) (FStar.Ghost.erased @u1 @x4))
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x3 (FStar.Ghost.E @u1 @x2 @x3))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Ghost.E @u1 @x2 @x3) (FStar.Ghost.erased @u1 @x4)))
    :qid subterm_ordering_FStar.Ghost.E))
  :named subterm_ordering_FStar.Ghost.E))
; name-token correspondence
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost; Name FStar.Ghost.E; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fst(20,5-20,11); use=FStar.Ghost.fst(20,5-20,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.Ghost.erased@tok @u0) @x1) (FStar.Ghost.erased @u0 @x1))
    :pattern ((ApplyTT (FStar.Ghost.erased@tok @u0) @x1))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid token_correspondence_FStar.Ghost.erased@tok))
  :named token_correspondence_FStar.Ghost.erased@tok))
; free var typing
;;; Fact-ids: Name FStar.Ghost.bind; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(75,4-75,8); use=FStar.Ghost.fsti(75,4-75,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Ghost.erased @u0 @x2))
      (HasType @x5 (Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac @x2 @u1 @x3 @u0)))
     (HasType (FStar.Ghost.bind @u0 @u1 @x2 @x3 @x4 @x5) (FStar.Ghost.erased @u1 @x3)))
    :pattern ((FStar.Ghost.bind @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Ghost.bind))
  :named typing_FStar.Ghost.bind))
; free var typing
;;; Fact-ids: Name FStar.Ghost.hide; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fst(24,4-24,8); use=FStar.Ghost.fst(24,4-24,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Ghost.hide @u0 @x1 @x2) (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid typing_FStar.Ghost.hide))
  :named typing_FStar.Ghost.hide))
; free var typing
;;; Fact-ids: Name FStar.Ghost.return; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(72,4-72,10); use=FStar.Ghost.fsti(72,4-72,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Ghost.return @u0 @x1 @x2) (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.return @u0 @x1 @x2))
    :qid typing_FStar.Ghost.return))
  :named typing_FStar.Ghost.return))
; free var typing
;;; Fact-ids: Name FStar.Ghost.reveal; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fst(23,4-23,10); use=FStar.Ghost.fst(23,4-23,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     (HasType (FStar.Ghost.reveal @u0 @x1 @x2) @x1))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid typing_FStar.Ghost.reveal))
  :named typing_FStar.Ghost.reveal))
(push) ;; push{1
; universe local constant
(declare-fun uu___64 () Universe)
; universe local constant
(declare-fun uu___65 () Universe)
(declare-fun label_1 () Bool)
; _: a -> Prims.GTot b
(declare-fun Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd (Term Term Universe Universe) Term)
; kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(84,13-84,17); use=FStar.Ghost.fsti(84,30-84,41)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3)
     (Tm_type (U_max @u2 @u3)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3)
       (Tm_type (U_max @u2 @u3))))
    :qid kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
  :named kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(84,13-84,17); use=FStar.Ghost.fsti(84,30-84,41)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u4 @u5)))
    :qid FStar.Ghost_pre_typing_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
  :named FStar.Ghost_pre_typing_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
; interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(84,13-84,17); use=FStar.Ghost.fsti(84,30-84,41)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x2 @u3 @u4))
     ;; def=FStar.Ghost.fsti(84,13-84,17); use=FStar.Ghost.fsti(84,30-84,41)
     (forall ((@x5 Term))
      (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
       :pattern ((ApplyTT @x0 @x5))
       :qid FStar.Ghost_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x2 @u3 @u4)))
    :qid FStar.Ghost_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
  :named FStar.Ghost_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))

(declare-fun Tm_abs_72d14dc63effcbdc0edc7c616a9a8a0f (Term Universe Term Universe Term) Term)
; typing_Tm_abs_72d14dc63effcbdc0edc7c616a9a8a0f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(86,17-86,30); use=FStar.Ghost.fsti(86,17-86,30)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (HasType
     (Tm_abs_72d14dc63effcbdc0edc7c616a9a8a0f @x0 @u1 @x2 @u3 @x4)
     (Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac @x0 @u1 @x2 @u3))
    :pattern ((Tm_abs_72d14dc63effcbdc0edc7c616a9a8a0f @x0 @u1 @x2 @u3 @x4))
    :qid typing_Tm_abs_72d14dc63effcbdc0edc7c616a9a8a0f))
  :named typing_Tm_abs_72d14dc63effcbdc0edc7c616a9a8a0f))
; interpretation_Tm_abs_72d14dc63effcbdc0edc7c616a9a8a0f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(86,17-86,30); use=FStar.Ghost.fsti(86,17-86,30)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_72d14dc63effcbdc0edc7c616a9a8a0f @x1 @u2 @x3 @u4 @x5) @x0)
     (FStar.Ghost.return @u2 @x3 (ApplyTT @x5 @x0)))
    :pattern ((ApplyTT (Tm_abs_72d14dc63effcbdc0edc7c616a9a8a0f @x1 @u2 @x3 @u4 @x5) @x0))
    :qid interpretation_Tm_abs_72d14dc63effcbdc0edc7c616a9a8a0f))
  :named interpretation_Tm_abs_72d14dc63effcbdc0edc7c616a9a8a0f))
; Encoding query formula : forall (a: Type) (b: Type) (f: (_: a -> Prims.GTot b)) (x: FStar.Ghost.erased a).
;   (* - Could not prove post-condition *)
;   FStar.Ghost.bind x (fun xx -> FStar.Ghost.return (f xx)) == f x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elift1’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___64))
       (HasType @x1 (Tm_type uu___65))
       (HasType @x2 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 uu___64 uu___65))
       (HasType @x3 (FStar.Ghost.erased uu___64 @x0)))
      ;; def=FStar.Ghost.fsti(85,24-85,48); use=FStar.Ghost.fsti(86,2-86,30)
      (or
       label_1
       ;; def=FStar.Ghost.fsti(85,24-85,48); use=FStar.Ghost.fsti(86,2-86,30)
       (=
        (FStar.Ghost.reveal
         uu___65
         @x1
         (FStar.Ghost.bind
          uu___64
          uu___65
          @x0
          @x1
          @x3
          (Tm_abs_72d14dc63effcbdc0edc7c616a9a8a0f @x0 uu___65 @x1 uu___64 @x2)))
        (ApplyTT @x2 (FStar.Ghost.reveal uu___64 @x0 @x3)))))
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

; QUERY ID: (FStar.Ghost.elift1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___93 () Universe)
; universe local constant
(declare-fun uu___94 () Universe)
; universe local constant
(declare-fun uu___95 () Universe)
(declare-fun label_1 () Bool)
; _: a -> _: b -> Prims.GTot c
(declare-fun
 Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62
 (Term Term Term Universe Universe Universe)
 Term)
; kinding_Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(90,13-90,20); use=FStar.Ghost.fsti(90,33-90,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62 @x0 @x1 @x2 @u3 @u4 @u5)
     (Tm_type (U_max (U_max @u3 @u5) @u4)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62 @x0 @x1 @x2 @u3 @u4 @u5)
       (Tm_type (U_max (U_max @u3 @u5) @u4))))
    :qid kinding_Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62))
  :named kinding_Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(90,13-90,20); use=FStar.Ghost.fsti(90,33-90,49)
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
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62 @x2 @x3 @x4 @u5 @u6 @u7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62 @x2 @x3 @x4 @u5 @u6 @u7)))
    :qid FStar.Ghost_pre_typing_Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62))
  :named FStar.Ghost_pre_typing_Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62))
; interpretation_Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(90,13-90,20); use=FStar.Ghost.fsti(90,33-90,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe) (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62 @x1 @x2 @x3 @u4 @u5 @u6))
     (and
      ;; def=FStar.Ghost.fsti(90,13-90,20); use=FStar.Ghost.fsti(90,33-90,49)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 @x1) (HasType @x8 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x7) @x8) @x3))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.Ghost_interpretation_Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62 @x1 @x2 @x3 @u4 @u5 @u6)))
    :qid FStar.Ghost_interpretation_Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62))
  :named FStar.Ghost_interpretation_Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62))

(declare-fun Tm_abs_3be13045f671900150113a4fd234f969 (Term Universe Term Universe Term Term) Term)
; typing_Tm_abs_3be13045f671900150113a4fd234f969
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(94,2-94,18); use=FStar.Ghost.fsti(94,2-94,18)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_3be13045f671900150113a4fd234f969 @x0 @u1 @x2 @u3 @x4 @x5)
     (Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac @x0 @u1 @x2 @u3))
    :pattern ((Tm_abs_3be13045f671900150113a4fd234f969 @x0 @u1 @x2 @u3 @x4 @x5))
    :qid typing_Tm_abs_3be13045f671900150113a4fd234f969))
  :named typing_Tm_abs_3be13045f671900150113a4fd234f969))
; interpretation_Tm_abs_3be13045f671900150113a4fd234f969
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(94,2-94,18); use=FStar.Ghost.fsti(94,2-94,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_3be13045f671900150113a4fd234f969 @x1 @u2 @x3 @u4 @x5 @x6) @x0)
     (FStar.Ghost.return @u2 @x3 (ApplyTT (ApplyTT @x5 @x6) @x0)))
    :pattern ((ApplyTT (Tm_abs_3be13045f671900150113a4fd234f969 @x1 @u2 @x3 @u4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_3be13045f671900150113a4fd234f969))
  :named interpretation_Tm_abs_3be13045f671900150113a4fd234f969))

(declare-fun
 Tm_abs_5f4c3b0836ef9582c30e9e964ba9b9ba
 (Term Universe Term Universe Universe Term Term Term)
 Term)
; typing_Tm_abs_5f4c3b0836ef9582c30e9e964ba9b9ba
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(93,2-94,18); use=FStar.Ghost.fsti(93,2-94,18)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_abs_5f4c3b0836ef9582c30e9e964ba9b9ba @x0 @u1 @x2 @u3 @u4 @x5 @x6 @x7)
     (Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac @x0 @u1 @x2 @u3))
    :pattern ((Tm_abs_5f4c3b0836ef9582c30e9e964ba9b9ba @x0 @u1 @x2 @u3 @u4 @x5 @x6 @x7))
    :qid typing_Tm_abs_5f4c3b0836ef9582c30e9e964ba9b9ba))
  :named typing_Tm_abs_5f4c3b0836ef9582c30e9e964ba9b9ba))
; interpretation_Tm_abs_5f4c3b0836ef9582c30e9e964ba9b9ba
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(93,2-94,18); use=FStar.Ghost.fsti(93,2-94,18)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (ApplyTT (Tm_abs_5f4c3b0836ef9582c30e9e964ba9b9ba @x1 @u2 @x3 @u4 @u5 @x6 @x7 @x8) @x0)
     (FStar.Ghost.bind
      @u5
      @u2
      @x6
      @x3
      @x7
      (Tm_abs_3be13045f671900150113a4fd234f969 @x6 @u2 @x3 @u5 @x8 @x0)))
    :pattern
     ((ApplyTT (Tm_abs_5f4c3b0836ef9582c30e9e964ba9b9ba @x1 @u2 @x3 @u4 @u5 @x6 @x7 @x8) @x0))
    :qid interpretation_Tm_abs_5f4c3b0836ef9582c30e9e964ba9b9ba))
  :named interpretation_Tm_abs_5f4c3b0836ef9582c30e9e964ba9b9ba))
; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (c: Type)
;   (f: (_: a -> _: b -> Prims.GTot c))
;   (x: FStar.Ghost.erased a)
;   (y: FStar.Ghost.erased b).
;   (* - Could not prove post-condition *)
;   FStar.Ghost.bind x
;     (fun xx -> FStar.Ghost.bind y (fun yy -> FStar.Ghost.return (f xx yy)) <: FStar.Ghost.erased c) ==
;   f x y
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elift2’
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
       (HasType @x0 (Tm_type uu___93))
       (HasType @x1 (Tm_type uu___94))
       (HasType @x2 (Tm_type uu___95))
       (HasType
        @x3
        (Tm_ghost_arrow_8d4dcfd818f6144015c4ac98d02c1f62 @x0 @x1 @x2 uu___93 uu___94 uu___95))
       (HasType @x4 (FStar.Ghost.erased uu___93 @x0))
       (HasType @x5 (FStar.Ghost.erased uu___94 @x1)))
      ;; def=FStar.Ghost.fsti(91,24-91,59); use=FStar.Ghost.fsti(92,2-94,18)
      (or
       label_1
       ;; def=FStar.Ghost.fsti(91,24-91,59); use=FStar.Ghost.fsti(92,2-94,18)
       (=
        (FStar.Ghost.reveal
         uu___95
         @x2
         (FStar.Ghost.bind
          uu___93
          uu___95
          @x0
          @x2
          @x4
          (Tm_abs_5f4c3b0836ef9582c30e9e964ba9b9ba @x0 uu___95 @x2 uu___93 uu___94 @x1 @x5 @x3)))
        (ApplyTT
         (ApplyTT @x3 (FStar.Ghost.reveal uu___93 @x0 @x4))
         (FStar.Ghost.reveal uu___94 @x1 @x5)))))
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

; QUERY ID: (FStar.Ghost.elift2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___122 () Universe)
; universe local constant
(declare-fun uu___123 () Universe)
; universe local constant
(declare-fun uu___124 () Universe)
; universe local constant
(declare-fun uu___125 () Universe)
(declare-fun label_1 () Bool)
; _: a -> _: b -> _: c -> Prims.GTot d
(declare-fun
 Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372
 (Term Term Term Term Universe Universe Universe Universe)
 Term)
; kinding_Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(99,8-99,18); use=FStar.Ghost.fsti(100,11-100,32)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (HasType
     (Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372 @x0 @x1 @x2 @x3 @u4 @u5 @u6 @u7)
     (Tm_type (U_max (U_max (U_max @u4 @u7) @u6) @u5)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372 @x0 @x1 @x2 @x3 @u4 @u5 @u6 @u7)
       (Tm_type (U_max (U_max (U_max @u4 @u7) @u6) @u5))))
    :qid kinding_Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372))
  :named kinding_Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(99,8-99,18); use=FStar.Ghost.fsti(100,11-100,32)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe)
     (@u9 Universe))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372 @x2 @x3 @x4 @x5 @u6 @u7 @u8 @u9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372 @x2 @x3 @x4 @x5 @u6 @u7 @u8 @u9)))
    :qid FStar.Ghost_pre_typing_Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372))
  :named FStar.Ghost_pre_typing_Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372))
; interpretation_Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(99,8-99,18); use=FStar.Ghost.fsti(100,11-100,32)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372 @x1 @x2 @x3 @x4 @u5 @u6 @u7 @u8))
     (and
      ;; def=FStar.Ghost.fsti(99,8-99,18); use=FStar.Ghost.fsti(100,11-100,32)
      (forall ((@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and (HasType @x9 @x1) (HasType @x10 @x2) (HasType @x11 @x3))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11) @x4))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11))
        :qid FStar.Ghost_interpretation_Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372.1))
      (IsTotFun @x0)
      ;; def=FStar.Ghost.fsti(99,8-99,18); use=FStar.Ghost.fsti(100,11-100,32)
      (forall ((@x9 Term))
       (! (implies (HasType @x9 @x1) (IsTotFun (ApplyTT @x0 @x9)))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.Ghost_interpretation_Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372.2))))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372 @x1 @x2 @x3 @x4 @u5 @u6 @u7 @u8)))
    :qid FStar.Ghost_interpretation_Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372))
  :named FStar.Ghost_interpretation_Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372))

(declare-fun
 Tm_abs_7b05416aeea7b1df50fb4ae8d57bce75
 (Term Universe Term Universe Term Term Term)
 Term)
; typing_Tm_abs_7b05416aeea7b1df50fb4ae8d57bce75
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(108,2-108,18); use=FStar.Ghost.fsti(108,2-108,18)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_7b05416aeea7b1df50fb4ae8d57bce75 @x0 @u1 @x2 @u3 @x4 @x5 @x6)
     (Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac @x0 @u1 @x2 @u3))
    :pattern ((Tm_abs_7b05416aeea7b1df50fb4ae8d57bce75 @x0 @u1 @x2 @u3 @x4 @x5 @x6))
    :qid typing_Tm_abs_7b05416aeea7b1df50fb4ae8d57bce75))
  :named typing_Tm_abs_7b05416aeea7b1df50fb4ae8d57bce75))
; interpretation_Tm_abs_7b05416aeea7b1df50fb4ae8d57bce75
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(108,2-108,18); use=FStar.Ghost.fsti(108,2-108,18)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_7b05416aeea7b1df50fb4ae8d57bce75 @x1 @u2 @x3 @u4 @x5 @x6 @x7) @x0)
     (FStar.Ghost.return @u2 @x3 (ApplyTT (ApplyTT (ApplyTT @x5 @x6) @x7) @x0)))
    :pattern ((ApplyTT (Tm_abs_7b05416aeea7b1df50fb4ae8d57bce75 @x1 @u2 @x3 @u4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_7b05416aeea7b1df50fb4ae8d57bce75))
  :named interpretation_Tm_abs_7b05416aeea7b1df50fb4ae8d57bce75))

(declare-fun
 Tm_abs_d411e2f8964476cfb3543aadaf3a6fec
 (Term Universe Term Universe Universe Term Term Term Term)
 Term)
; typing_Tm_abs_d411e2f8964476cfb3543aadaf3a6fec
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(107,2-108,18); use=FStar.Ghost.fsti(107,2-108,18)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (HasType
     (Tm_abs_d411e2f8964476cfb3543aadaf3a6fec @x0 @u1 @x2 @u3 @u4 @x5 @x6 @x7 @x8)
     (Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac @x0 @u1 @x2 @u3))
    :pattern ((Tm_abs_d411e2f8964476cfb3543aadaf3a6fec @x0 @u1 @x2 @u3 @u4 @x5 @x6 @x7 @x8))
    :qid typing_Tm_abs_d411e2f8964476cfb3543aadaf3a6fec))
  :named typing_Tm_abs_d411e2f8964476cfb3543aadaf3a6fec))
; interpretation_Tm_abs_d411e2f8964476cfb3543aadaf3a6fec
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(107,2-108,18); use=FStar.Ghost.fsti(107,2-108,18)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (=
     (ApplyTT (Tm_abs_d411e2f8964476cfb3543aadaf3a6fec @x1 @u2 @x3 @u4 @u5 @x6 @x7 @x8 @x9) @x0)
     (FStar.Ghost.bind
      @u5
      @u2
      @x6
      @x3
      @x7
      (Tm_abs_7b05416aeea7b1df50fb4ae8d57bce75 @x6 @u2 @x3 @u5 @x8 @x9 @x0)))
    :pattern
     ((ApplyTT (Tm_abs_d411e2f8964476cfb3543aadaf3a6fec @x1 @u2 @x3 @u4 @u5 @x6 @x7 @x8 @x9) @x0))
    :qid interpretation_Tm_abs_d411e2f8964476cfb3543aadaf3a6fec))
  :named interpretation_Tm_abs_d411e2f8964476cfb3543aadaf3a6fec))

(declare-fun
 Tm_abs_a7abfd9c64c6e8e48a4d0937840388fd
 (Term Universe Term Universe Universe Term Term Universe Term Term Term)
 Term)
; typing_Tm_abs_a7abfd9c64c6e8e48a4d0937840388fd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(106,2-108,18); use=FStar.Ghost.fsti(106,2-108,18)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (HasType
     (Tm_abs_a7abfd9c64c6e8e48a4d0937840388fd @x0 @u1 @x2 @u3 @u4 @x5 @x6 @u7 @x8 @x9 @x10)
     (Tm_arrow_f3d8f7b9c634903bdc61e8beacdb11ac @x0 @u1 @x2 @u3))
    :pattern
     ((Tm_abs_a7abfd9c64c6e8e48a4d0937840388fd @x0 @u1 @x2 @u3 @u4 @x5 @x6 @u7 @x8 @x9 @x10))
    :qid typing_Tm_abs_a7abfd9c64c6e8e48a4d0937840388fd))
  :named typing_Tm_abs_a7abfd9c64c6e8e48a4d0937840388fd))
; interpretation_Tm_abs_a7abfd9c64c6e8e48a4d0937840388fd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(106,2-108,18); use=FStar.Ghost.fsti(106,2-108,18)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@u8 Universe)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (ApplyTT
      (Tm_abs_a7abfd9c64c6e8e48a4d0937840388fd @x1 @u2 @x3 @u4 @u5 @x6 @x7 @u8 @x9 @x10 @x11)
      @x0)
     (FStar.Ghost.bind
      @u5
      @u2
      @x6
      @x3
      @x7
      (Tm_abs_d411e2f8964476cfb3543aadaf3a6fec @x6 @u2 @x3 @u5 @u8 @x9 @x10 @x11 @x0)))
    :pattern
     ((ApplyTT
       (Tm_abs_a7abfd9c64c6e8e48a4d0937840388fd @x1 @u2 @x3 @u4 @u5 @x6 @x7 @u8 @x9 @x10 @x11)
       @x0))
    :qid interpretation_Tm_abs_a7abfd9c64c6e8e48a4d0937840388fd))
  :named interpretation_Tm_abs_a7abfd9c64c6e8e48a4d0937840388fd))
; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (c: Type)
;   (d: Type)
;   (f: (_: a -> _: b -> _: c -> Prims.GTot d))
;   (ga: FStar.Ghost.erased a)
;   (gb: FStar.Ghost.erased b)
;   (gc: FStar.Ghost.erased c).
;   (* - Could not prove post-condition *)
;   FStar.Ghost.bind ga
;     (fun a ->
;         FStar.Ghost.bind gb
;           (fun b ->
;               FStar.Ghost.bind gc (fun c -> FStar.Ghost.return (f a b c)) <: FStar.Ghost.erased d)
;         <:
;         FStar.Ghost.erased d) ==
;   f ga gb gc
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elift3’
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
       (HasType @x0 (Tm_type uu___122))
       (HasType @x1 (Tm_type uu___123))
       (HasType @x2 (Tm_type uu___124))
       (HasType @x3 (Tm_type uu___125))
       (HasType
        @x4
        (Tm_ghost_arrow_04972d93d425a2d9c990602db3b20372
         @x0
         @x1
         @x2
         @x3
         uu___122
         uu___123
         uu___124
         uu___125))
       (HasType @x5 (FStar.Ghost.erased uu___122 @x0))
       (HasType @x6 (FStar.Ghost.erased uu___123 @x1))
       (HasType @x7 (FStar.Ghost.erased uu___124 @x2)))
      ;; def=FStar.Ghost.fsti(104,25-104,75); use=FStar.Ghost.fsti(105,2-108,18)
      (or
       label_1
       ;; def=FStar.Ghost.fsti(104,25-104,75); use=FStar.Ghost.fsti(105,2-108,18)
       (=
        (FStar.Ghost.reveal
         uu___125
         @x3
         (FStar.Ghost.bind
          uu___122
          uu___125
          @x0
          @x3
          @x5
          (Tm_abs_a7abfd9c64c6e8e48a4d0937840388fd
           @x0
           uu___125
           @x3
           uu___122
           uu___123
           @x1
           @x6
           uu___124
           @x2
           @x7
           @x4)))
        (ApplyTT
         (ApplyTT
          (ApplyTT @x4 (FStar.Ghost.reveal uu___122 @x0 @x5))
          (FStar.Ghost.reveal uu___123 @x1 @x6))
         (FStar.Ghost.reveal uu___124 @x2 @x7)))))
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

; QUERY ID: (FStar.Ghost.elift3, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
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
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; haseq for Tm_refine_1817f777d5994383ef13cd5575240364
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2))))
    :qid haseqTm_refine_1817f777d5994383ef13cd5575240364))
  :named haseqTm_refine_1817f777d5994383ef13cd5575240364))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; refinement_interpretation
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1817f777d5994383ef13cd5575240364 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=Prims.fst(633,17-633,20); use=Prims.fst(633,17-633,20)
      (Valid
       ;; def=Prims.fst(633,17-633,20); use=Prims.fst(633,17-633,20)
       (ApplyTT @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1817f777d5994383ef13cd5575240364 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_interpretation_Tm_refine_1817f777d5994383ef13cd5575240364))
; refinement kinding
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___76 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(111,41-111,69); use=FStar.Ghost.fsti(111,41-111,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f5a229c2dd497717345c01ceaf80fbf2))
  :named refinement_kinding_Tm_refine_f5a229c2dd497717345c01ceaf80fbf2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(111,41-111,69); use=FStar.Ghost.fsti(111,41-111,69)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased @u2 @x4))
      ;; def=FStar.Ghost.fsti(111,55-111,67); use=FStar.Ghost.fsti(111,55-111,67)
      (Valid
       ;; def=FStar.Ghost.fsti(111,55-111,67); use=FStar.Ghost.fsti(111,55-111,67)
       (ApplyTT @x3 (FStar.Ghost.reveal @u2 @x4 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_f5a229c2dd497717345c01ceaf80fbf2))
  :named refinement_interpretation_Tm_refine_f5a229c2dd497717345c01ceaf80fbf2))
; haseq for Tm_refine_f5a229c2dd497717345c01ceaf80fbf2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(111,41-111,69); use=FStar.Ghost.fsti(111,41-111,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Ghost.erased @u0 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u0 @x1 @x2))))
    :qid haseqTm_refine_f5a229c2dd497717345c01ceaf80fbf2))
  :named haseqTm_refine_f5a229c2dd497717345c01ceaf80fbf2))

; Encoding query formula : forall (a: Type) (p: (_: a -> Prims.prop)) (r: FStar.Ghost.erased a {p r}).
;   (* - Could not prove post-condition *)
;   forall (any_result: a).
;     r == any_result ==>
;     p r /\
;     (forall (return_val: x: a{p x}).
;         return_val == r ==> r == return_val ==> p return_val ==> p return_val /\ return_val == r)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let push_refinement’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___76))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___76))
       (HasType @x2 (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 uu___76 @x1 @x0)))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(112,43-114,10)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 @x0)
          ;; def=FStar.Ghost.fsti(113,8-113,30); use=FStar.Ghost.fsti(113,8-113,30)
          (= (FStar.Ghost.reveal uu___76 @x0 @x2) @x3))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Ghost.fsti(112,43-114,10)
         (and
          ;; def=FStar.Ghost.fsti(113,14-113,17); use=FStar.Ghost.fsti(113,22-113,30)
          (or
           label_1
           ;; def=FStar.Ghost.fsti(113,14-113,17); use=FStar.Ghost.fsti(113,22-113,30)
           (Valid
            ;; def=FStar.Ghost.fsti(113,14-113,17); use=FStar.Ghost.fsti(113,22-113,30)
            (ApplyTT @x1 (FStar.Ghost.reveal uu___76 @x0 @x2))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Ghost.fsti(112,43-114,10)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (Tm_refine_1817f777d5994383ef13cd5575240364 uu___76 @x1 @x0))
              ;; def=Prims.fst(322,26-322,41); use=FStar.Ghost.fsti(112,43-114,10)
              (= @x4 (FStar.Ghost.reveal uu___76 @x0 @x2))
              ;; def=FStar.Ghost.fsti(113,6-113,30); use=FStar.Ghost.fsti(113,6-113,30)
              (= (FStar.Ghost.reveal uu___76 @x0 @x2) @x4)
              ;; def=FStar.Ghost.fsti(113,14-113,17); use=FStar.Ghost.fsti(114,9-114,10)
              (Valid
               ;; def=FStar.Ghost.fsti(113,14-113,17); use=FStar.Ghost.fsti(114,9-114,10)
               (ApplyTT @x1 @x4)))
             ;; def=FStar.Ghost.fsti(112,19-112,39); use=FStar.Ghost.fsti(114,9-114,10)
             (and
              ;; def=FStar.Ghost.fsti(112,19-112,22); use=FStar.Ghost.fsti(114,9-114,10)
              (or
               label_2
               ;; def=FStar.Ghost.fsti(112,19-112,22); use=FStar.Ghost.fsti(114,9-114,10)
               (Valid
                ;; def=FStar.Ghost.fsti(112,19-112,22); use=FStar.Ghost.fsti(114,9-114,10)
                (ApplyTT @x1 @x4)))
              ;; def=FStar.Ghost.fsti(112,26-112,39); use=FStar.Ghost.fsti(114,9-114,10)
              (or
               label_3
               ;; def=FStar.Ghost.fsti(112,26-112,39); use=FStar.Ghost.fsti(114,9-114,10)
               (= @x4 (FStar.Ghost.reveal uu___76 @x0 @x2)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Ghost.push_refinement, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 (Universe Term Term) Term)
; refinement_interpretation
;;; Fact-ids: Name FStar.Ghost.push_refinement; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(111,41-111,69); use=FStar.Ghost.fsti(111,41-111,69)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased @u2 @x4))
      ;; def=FStar.Ghost.fsti(111,55-111,67); use=FStar.Ghost.fsti(111,55-111,67)
      (Valid
       ;; def=FStar.Ghost.fsti(111,55-111,67); use=FStar.Ghost.fsti(111,55-111,67)
       (ApplyTT @x3 (FStar.Ghost.reveal @u2 @x4 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_f5a229c2dd497717345c01ceaf80fbf2))
  :named refinement_interpretation_Tm_refine_f5a229c2dd497717345c01ceaf80fbf2))
; refinement kinding
;;; Fact-ids: Name FStar.Ghost.push_refinement; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(111,41-111,69); use=FStar.Ghost.fsti(111,41-111,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f5a229c2dd497717345c01ceaf80fbf2))
  :named refinement_kinding_Tm_refine_f5a229c2dd497717345c01ceaf80fbf2))
(push) ;; push{1
; universe local constant
(declare-fun uu___98 () Universe)
; universe local constant
(declare-fun uu___99 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; x: a{p x} -> Prims.GTot b
(declare-fun Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f (Universe Term Term Term Universe) Term)
; kinding_Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(119,11-121,21); use=FStar.Ghost.fsti(121,12-121,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (HasType
     (Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f @u0 @x1 @x2 @x3 @u4)
     (Tm_type (U_max @u0 @u4)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f @u0 @x1 @x2 @x3 @u4)
       (Tm_type (U_max @u0 @u4))))
    :qid kinding_Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f))
  :named kinding_Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(119,11-121,21); use=FStar.Ghost.fsti(121,12-121,31)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@u6 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f @u2 @x3 @x4 @x5 @u6))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f @u2 @x3 @x4 @x5 @u6)))
    :qid FStar.Ghost_pre_typing_Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f))
  :named FStar.Ghost_pre_typing_Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f))
; interpretation_Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(119,11-121,21); use=FStar.Ghost.fsti(121,12-121,31)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f @u1 @x2 @x3 @x4 @u5))
     ;; def=FStar.Ghost.fsti(119,11-121,21); use=FStar.Ghost.fsti(121,12-121,31)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 (Tm_refine_1817f777d5994383ef13cd5575240364 @u1 @x2 @x3))
        (HasType (ApplyTT @x0 @x6) @x4))
       :pattern ((ApplyTT @x0 @x6))
       :qid FStar.Ghost_interpretation_Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f @u1 @x2 @x3 @x4 @u5)))
    :qid FStar.Ghost_interpretation_Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f))
  :named FStar.Ghost_interpretation_Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f))


; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (p: (_: a -> Prims.prop))
;   (f: (x: a{p x} -> Prims.GTot b))
;   (r: FStar.Ghost.erased a {p r}).
;   (forall (z: FStar.Ghost.erased b) (any_result: b).
;       z == any_result ==> (forall (any_result: a). r == any_result ==> p r)) /\
;   (forall (any_result: a).
;       r == any_result ==>
;       p r /\
;       (forall (return_val: x: a{p x}).
;           return_val == r ==> r == return_val ==> FStar.Ghost.return (f return_val) == f r))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elift1_p’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___98))
       (HasType @x1 (Tm_type uu___99))
       (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___98))
       (HasType @x3 (Tm_ghost_arrow_55e36f70658d839ff02f81abbf8fab2f uu___98 @x2 @x0 @x1 uu___99))
       (HasType @x4 (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 uu___98 @x2 @x0)))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(123,10-125,14)
      (and
       ;; def=FStar.Ghost.fsti(123,52-125,14); use=FStar.Ghost.fsti(123,52-125,14)
       (forall ((@x5 Term) (@x6 Term))
        (! (implies
          (and
           (HasType @x5 (FStar.Ghost.erased uu___99 @x1))
           (HasType @x6 @x1)
           ;; def=Prims.fst(160,41-160,42); use=FStar.Ghost.fsti(123,52-125,14)
           (= (FStar.Ghost.reveal uu___99 @x1 @x5) @x6))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(123,52-125,14)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 @x0)
              ;; def=FStar.Ghost.fsti(121,12-123,48); use=FStar.Ghost.fsti(123,52-125,14)
              (= (FStar.Ghost.reveal uu___98 @x0 @x4) @x7))
             ;; def=FStar.Ghost.fsti(121,17-121,20); use=FStar.Ghost.fsti(123,38-123,48)
             (or
              label_1
              ;; def=FStar.Ghost.fsti(121,17-121,20); use=FStar.Ghost.fsti(123,52-125,14)
              (Valid
               ;; def=FStar.Ghost.fsti(121,17-121,20); use=FStar.Ghost.fsti(123,52-125,14)
               (ApplyTT @x2 (FStar.Ghost.reveal uu___98 @x0 @x4)))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(123,52-125,14)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 @x0)
           ;; def=FStar.Ghost.fsti(124,8-124,30); use=FStar.Ghost.fsti(124,8-124,30)
           (= (FStar.Ghost.reveal uu___98 @x0 @x4) @x5))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Ghost.fsti(123,52-125,14)
          (and
           ;; def=FStar.Ghost.fsti(124,14-124,17); use=FStar.Ghost.fsti(124,22-124,30)
           (or
            label_2
            ;; def=FStar.Ghost.fsti(124,14-124,17); use=FStar.Ghost.fsti(124,22-124,30)
            (Valid
             ;; def=FStar.Ghost.fsti(124,14-124,17); use=FStar.Ghost.fsti(124,22-124,30)
             (ApplyTT @x2 (FStar.Ghost.reveal uu___98 @x0 @x4))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Ghost.fsti(123,52-125,14)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 (Tm_refine_1817f777d5994383ef13cd5575240364 uu___98 @x2 @x0))
               ;; def=Prims.fst(322,26-322,41); use=FStar.Ghost.fsti(123,52-125,14)
               (= @x6 (FStar.Ghost.reveal uu___98 @x0 @x4))
               ;; def=FStar.Ghost.fsti(124,6-124,30); use=FStar.Ghost.fsti(124,6-124,30)
               (= (FStar.Ghost.reveal uu___98 @x0 @x4) @x6))
              ;; def=FStar.Ghost.fsti(123,24-123,48); use=FStar.Ghost.fsti(125,2-125,14)
              (or
               label_3
               ;; def=FStar.Ghost.fsti(123,24-123,48); use=FStar.Ghost.fsti(125,2-125,14)
               (=
                (FStar.Ghost.reveal uu___99 @x1 (FStar.Ghost.return uu___99 @x1 (ApplyTT @x3 @x6)))
                (ApplyTT @x3 (FStar.Ghost.reveal uu___98 @x0 @x4)))))
             :qid @query.4))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Ghost.elift1_p, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; a: a -> h1: heap -> Prims.prop
(declare-fun Tm_arrow_31fe7d03224bee7fcd204111b66673d1 (Term Term Universe Universe) Term)
; interpretation_Tm_arrow_31fe7d03224bee7fcd204111b66673d1
;;; Fact-ids: Name FStar.Pervasives.st_bind_wp; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(296,65-312,8); use=FStar.Pervasives.fsti(296,65-313,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_31fe7d03224bee7fcd204111b66673d1 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.Pervasives.fsti(296,65-312,8); use=FStar.Pervasives.fsti(296,65-313,26)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Pervasives_interpretation_Tm_arrow_31fe7d03224bee7fcd204111b66673d1.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.fsti(296,65-312,8); use=FStar.Pervasives.fsti(296,65-313,26)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Pervasives_interpretation_Tm_arrow_31fe7d03224bee7fcd204111b66673d1.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_31fe7d03224bee7fcd204111b66673d1 @x1 @x2 @u3 @u4)))
    :qid FStar.Pervasives_interpretation_Tm_arrow_31fe7d03224bee7fcd204111b66673d1))
  :named FStar.Pervasives_interpretation_Tm_arrow_31fe7d03224bee7fcd204111b66673d1))
; kinding_Tm_arrow_31fe7d03224bee7fcd204111b66673d1
;;; Fact-ids: Name FStar.Pervasives.st_bind_wp; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(296,65-312,8); use=FStar.Pervasives.fsti(296,65-313,26)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_31fe7d03224bee7fcd204111b66673d1 @x0 @x1 @u2 @u3) (Tm_type (U_max @u2 @u3)))
    :pattern
     ((HasType (Tm_arrow_31fe7d03224bee7fcd204111b66673d1 @x0 @x1 @u2 @u3) (Tm_type (U_max @u2 @u3))))
    :qid kinding_Tm_arrow_31fe7d03224bee7fcd204111b66673d1))
  :named kinding_Tm_arrow_31fe7d03224bee7fcd204111b66673d1))
(push) ;; push{1
; universe local constant
(declare-fun uu___135 () Universe)
; universe local constant
(declare-fun uu___136 () Universe)
; universe local constant
(declare-fun uu___137 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(133,27-133,34)
      (Valid
       ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(133,27-133,34)
       (ApplyTT (ApplyTT @x3 @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
; haseq for Tm_refine_0c9cc7066f159da9f2304f36bc009670
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x3)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
; xa: a -> xb: b{p xa xb} -> Prims.GTot c
(declare-fun
 Tm_ghost_arrow_b730c817256884e2df16e04e817d833a
 (Term Universe Term Term Term Universe Universe)
 Term)
; kinding_Tm_ghost_arrow_b730c817256884e2df16e04e817d833a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(131,8-133,35); use=FStar.Ghost.fsti(133,16-133,45)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@u6 Universe))
   (! (HasType
     (Tm_ghost_arrow_b730c817256884e2df16e04e817d833a @x0 @u1 @x2 @x3 @x4 @u5 @u6)
     (Tm_type (U_max (U_max @u5 @u6) @u1)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_b730c817256884e2df16e04e817d833a @x0 @u1 @x2 @x3 @x4 @u5 @u6)
       (Tm_type (U_max (U_max @u5 @u6) @u1))))
    :qid kinding_Tm_ghost_arrow_b730c817256884e2df16e04e817d833a))
  :named kinding_Tm_ghost_arrow_b730c817256884e2df16e04e817d833a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(131,8-133,35); use=FStar.Ghost.fsti(133,16-133,45)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe)
     (@u8 Universe))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_ghost_arrow_b730c817256884e2df16e04e817d833a @x2 @u3 @x4 @x5 @x6 @u7 @u8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_ghost_arrow_b730c817256884e2df16e04e817d833a @x2 @u3 @x4 @x5 @x6 @u7 @u8)))
    :qid FStar.Ghost_pre_typing_Tm_ghost_arrow_b730c817256884e2df16e04e817d833a))
  :named FStar.Ghost_pre_typing_Tm_ghost_arrow_b730c817256884e2df16e04e817d833a))
; interpretation_Tm_ghost_arrow_b730c817256884e2df16e04e817d833a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(131,8-133,35); use=FStar.Ghost.fsti(133,16-133,45)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_b730c817256884e2df16e04e817d833a @x1 @u2 @x3 @x4 @x5 @u6 @u7))
     (and
      ;; def=FStar.Ghost.fsti(131,8-133,35); use=FStar.Ghost.fsti(133,16-133,45)
      (forall ((@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x8 @x1)
          (HasType @x9 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x8 @x4)))
         (HasType (ApplyTT (ApplyTT @x0 @x8) @x9) @x5))
        :pattern ((ApplyTT (ApplyTT @x0 @x8) @x9))
        :qid FStar.Ghost_interpretation_Tm_ghost_arrow_b730c817256884e2df16e04e817d833a.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_ghost_arrow_b730c817256884e2df16e04e817d833a @x1 @u2 @x3 @x4 @x5 @u6 @u7)))
    :qid FStar.Ghost_interpretation_Tm_ghost_arrow_b730c817256884e2df16e04e817d833a))
  :named FStar.Ghost_interpretation_Tm_ghost_arrow_b730c817256884e2df16e04e817d833a))
(declare-fun Tm_refine_e0b16619573ca582b35d5fb805561335 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(135,6-135,48); use=FStar.Ghost.fsti(135,6-135,48)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_e0b16619573ca582b35d5fb805561335 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_e0b16619573ca582b35d5fb805561335 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e0b16619573ca582b35d5fb805561335))
  :named refinement_kinding_Tm_refine_e0b16619573ca582b35d5fb805561335))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(135,6-135,48); use=FStar.Ghost.fsti(135,6-135,48)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e0b16619573ca582b35d5fb805561335 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased @u2 @x7))
      ;; def=FStar.Ghost.fsti(135,21-135,46); use=FStar.Ghost.fsti(135,21-135,46)
      (Valid
       ;; def=FStar.Ghost.fsti(135,21-135,46); use=FStar.Ghost.fsti(135,21-135,46)
       (ApplyTT (ApplyTT @x4 (FStar.Ghost.reveal @u3 @x5 @x6)) (FStar.Ghost.reveal @u2 @x7 @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e0b16619573ca582b35d5fb805561335 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_e0b16619573ca582b35d5fb805561335))
  :named refinement_interpretation_Tm_refine_e0b16619573ca582b35d5fb805561335))
; haseq for Tm_refine_e0b16619573ca582b35d5fb805561335
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(135,6-135,48); use=FStar.Ghost.fsti(135,6-135,48)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e0b16619573ca582b35d5fb805561335 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 (FStar.Ghost.erased @u0 @x5))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e0b16619573ca582b35d5fb805561335 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_e0b16619573ca582b35d5fb805561335))
  :named haseqTm_refine_e0b16619573ca582b35d5fb805561335))

; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (c: Type)
;   (p: (_: a -> _: b -> Prims.prop))
;   (f: (xa: a -> xb: b{p xa xb} -> Prims.GTot c))
;   (ra: FStar.Ghost.erased a)
;   (rb: FStar.Ghost.erased b {p ra rb}).
;   (forall (rc: FStar.Ghost.erased c) (any_result: c).
;       rc == any_result ==>
;       (forall (any_result: a).
;           ra == any_result ==> (forall (any_result: b). rb == any_result ==> p ra rb))) /\
;   (forall (any_result: a).
;       ra == any_result ==>
;       (forall (any_result: b).
;           rb == any_result ==>
;           p any_result rb /\
;           (forall (return_val: y: b{p any_result y}).
;               return_val == rb ==>
;               rb == return_val ==> FStar.Ghost.return (f any_result return_val) == f ra rb)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elift2_p’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___135))
       (HasType @x1 (Tm_type uu___136))
       (HasType @x2 (Tm_type uu___137))
       (HasType @x3 (Tm_arrow_31fe7d03224bee7fcd204111b66673d1 @x0 @x1 uu___135 uu___136))
       (HasType
        @x4
        (Tm_ghost_arrow_b730c817256884e2df16e04e817d833a @x0 uu___136 @x3 @x1 @x2 uu___135 uu___137))
       (HasType @x5 (FStar.Ghost.erased uu___135 @x0))
       (HasType @x6 (Tm_refine_e0b16619573ca582b35d5fb805561335 uu___136 uu___135 @x3 @x0 @x5 @x1)))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(136,10-139,16)
      (and
       ;; def=FStar.Ghost.fsti(136,67-139,16); use=FStar.Ghost.fsti(136,67-139,16)
       (forall ((@x7 Term) (@x8 Term))
        (! (implies
          (and
           (HasType @x7 (FStar.Ghost.erased uu___137 @x2))
           (HasType @x8 @x2)
           ;; def=Prims.fst(160,41-160,42); use=FStar.Ghost.fsti(136,67-139,16)
           (= (FStar.Ghost.reveal uu___137 @x2 @x7) @x8))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(136,67-139,16)
          (forall ((@x9 Term))
           (! (implies
             (and
              (HasType @x9 @x0)
              ;; def=FStar.Ghost.fsti(133,12-136,51); use=FStar.Ghost.fsti(136,67-139,16)
              (= (FStar.Ghost.reveal uu___135 @x0 @x5) @x9))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(136,67-139,16)
             (forall ((@x10 Term))
              (! (implies
                (and
                 (HasType @x10 @x1)
                 ;; def=FStar.Ghost.fsti(133,21-136,63); use=FStar.Ghost.fsti(136,67-139,16)
                 (= (FStar.Ghost.reveal uu___136 @x1 @x6) @x10))
                ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(136,52-136,63)
                (or
                 label_1
                 ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(136,67-139,16)
                 (Valid
                  ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(136,67-139,16)
                  (ApplyTT
                   (ApplyTT @x3 (FStar.Ghost.reveal uu___135 @x0 @x5))
                   (FStar.Ghost.reveal uu___136 @x1 @x6)))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(136,67-139,16)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 @x0)
           ;; def=FStar.Ghost.fsti(137,6-137,19); use=FStar.Ghost.fsti(137,6-137,19)
           (= (FStar.Ghost.reveal uu___135 @x0 @x5) @x7))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(136,67-139,16)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 @x1)
              ;; def=FStar.Ghost.fsti(138,8-138,33); use=FStar.Ghost.fsti(138,8-138,33)
              (= (FStar.Ghost.reveal uu___136 @x1 @x6) @x8))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Ghost.fsti(136,67-139,16)
             (and
              ;; def=FStar.Ghost.fsti(138,14-138,19); use=FStar.Ghost.fsti(138,24-138,33)
              (or
               label_2
               ;; def=FStar.Ghost.fsti(138,14-138,19); use=FStar.Ghost.fsti(138,24-138,33)
               (Valid
                ;; def=FStar.Ghost.fsti(138,14-138,19); use=FStar.Ghost.fsti(138,24-138,33)
                (ApplyTT (ApplyTT @x3 @x7) (FStar.Ghost.reveal uu___136 @x1 @x6))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Ghost.fsti(136,67-139,16)
              (forall ((@x9 Term))
               (! (implies
                 (and
                  (HasType @x9 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 uu___136 @x3 @x7 @x1))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Ghost.fsti(136,67-139,16)
                  (= @x9 (FStar.Ghost.reveal uu___136 @x1 @x6))
                  ;; def=FStar.Ghost.fsti(138,6-138,33); use=FStar.Ghost.fsti(138,6-138,33)
                  (= (FStar.Ghost.reveal uu___136 @x1 @x6) @x9))
                 ;; def=FStar.Ghost.fsti(136,25-136,63); use=FStar.Ghost.fsti(139,2-139,16)
                 (or
                  label_3
                  ;; def=FStar.Ghost.fsti(136,25-136,63); use=FStar.Ghost.fsti(139,2-139,16)
                  (=
                   (FStar.Ghost.reveal
                    uu___137
                    @x2
                    (FStar.Ghost.return uu___137 @x2 (ApplyTT (ApplyTT @x4 @x7) @x9)))
                   (ApplyTT
                    (ApplyTT @x4 (FStar.Ghost.reveal uu___135 @x0 @x5))
                    (FStar.Ghost.reveal uu___136 @x1 @x6)))))
                :qid @query.6))))
            :qid @query.5)))
         :qid @query.4))))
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

; QUERY ID: (FStar.Ghost.elift2_p, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
; refinement_interpretation
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(133,27-133,34)
      (Valid
       ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(133,27-133,34)
       (ApplyTT (ApplyTT @x3 @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
; refinement kinding
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
(push) ;; push{1
; universe local constant
(declare-fun uu___128 () Universe)
; universe local constant
(declare-fun uu___129 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; x: a{p x} -> _: b -> prop
(declare-fun Tm_arrow_c235386de017933d9934c991268d755b (Universe Term Term Term Universe) Term)
; kinding_Tm_arrow_c235386de017933d9934c991268d755b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(145,11-147,34); use=FStar.Ghost.fsti(147,12-147,34)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (HasType
     (Tm_arrow_c235386de017933d9934c991268d755b @u0 @x1 @x2 @x3 @u4)
     (Tm_type (U_max @u0 @u4)))
    :pattern
     ((HasType
       (Tm_arrow_c235386de017933d9934c991268d755b @u0 @x1 @x2 @x3 @u4)
       (Tm_type (U_max @u0 @u4))))
    :qid kinding_Tm_arrow_c235386de017933d9934c991268d755b))
  :named kinding_Tm_arrow_c235386de017933d9934c991268d755b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(145,11-147,34); use=FStar.Ghost.fsti(147,12-147,34)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@u6 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c235386de017933d9934c991268d755b @u2 @x3 @x4 @x5 @u6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c235386de017933d9934c991268d755b @u2 @x3 @x4 @x5 @u6)))
    :qid FStar.Ghost_pre_typing_Tm_arrow_c235386de017933d9934c991268d755b))
  :named FStar.Ghost_pre_typing_Tm_arrow_c235386de017933d9934c991268d755b))
; interpretation_Tm_arrow_c235386de017933d9934c991268d755b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(145,11-147,34); use=FStar.Ghost.fsti(147,12-147,34)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c235386de017933d9934c991268d755b @u1 @x2 @x3 @x4 @u5))
     (and
      ;; def=FStar.Ghost.fsti(145,11-147,34); use=FStar.Ghost.fsti(147,12-147,34)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_refine_1817f777d5994383ef13cd5575240364 @u1 @x2 @x3))
          (HasType @x7 @x4))
         (HasType (ApplyTT (ApplyTT @x0 @x6) @x7) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.Ghost_interpretation_Tm_arrow_c235386de017933d9934c991268d755b.1))
      (IsTotFun @x0)
      ;; def=FStar.Ghost.fsti(145,11-147,34); use=FStar.Ghost.fsti(147,12-147,34)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_1817f777d5994383ef13cd5575240364 @u1 @x2 @x3))
         (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Ghost_interpretation_Tm_arrow_c235386de017933d9934c991268d755b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c235386de017933d9934c991268d755b @u1 @x2 @x3 @x4 @u5)))
    :qid FStar.Ghost_interpretation_Tm_arrow_c235386de017933d9934c991268d755b))
  :named FStar.Ghost_interpretation_Tm_arrow_c235386de017933d9934c991268d755b))


; x: a{p x} -> Prims.GTot (y: b{q x y})
(declare-fun
 Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3
 (Universe Term Term Universe Term Term)
 Term)
; kinding_Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(148,12-148,43); use=FStar.Ghost.fsti(148,12-148,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3 @u0 @x1 @x2 @u3 @x4 @x5)
     (Tm_type (U_max @u0 @u3)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3 @u0 @x1 @x2 @u3 @x4 @x5)
       (Tm_type (U_max @u0 @u3))))
    :qid kinding_Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3))
  :named kinding_Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(148,12-148,43); use=FStar.Ghost.fsti(148,12-148,43)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@u5 Universe) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3 @u2 @x3 @x4 @u5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3 @u2 @x3 @x4 @u5 @x6 @x7)))
    :qid FStar.Ghost_pre_typing_Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3))
  :named FStar.Ghost_pre_typing_Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3))
; interpretation_Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(148,12-148,43); use=FStar.Ghost.fsti(148,12-148,43)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3 @u1 @x2 @x3 @u4 @x5 @x6))
     ;; def=FStar.Ghost.fsti(148,12-148,43); use=FStar.Ghost.fsti(148,12-148,43)
     (forall ((@x7 Term))
      (! (implies
        (HasType @x7 (Tm_refine_1817f777d5994383ef13cd5575240364 @u1 @x2 @x3))
        (HasType (ApplyTT @x0 @x7) (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u4 @x5 @x7 @x6)))
       :pattern ((ApplyTT @x0 @x7))
       :qid FStar.Ghost_interpretation_Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3.1)))
    :pattern
     ((HasTypeZ @x0 (Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3 @u1 @x2 @x3 @u4 @x5 @x6)))
    :qid FStar.Ghost_interpretation_Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3))
  :named FStar.Ghost_interpretation_Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3))


; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (p: (_: a -> Prims.prop))
;   (q: (x: a{p x} -> _: b -> Prims.prop))
;   (f: (x: a{p x} -> Prims.GTot (y: b{q x y})))
;   (r: FStar.Ghost.erased a {p r}).
;   (forall (z: FStar.Ghost.erased b) (any_result: b).
;       z == any_result ==> (forall (any_result: a). r == any_result ==> p r)) /\
;   (forall (any_result: a).
;       r == any_result ==>
;       p r /\
;       (forall (return_val: x: a{p x}).
;           return_val == r ==> r == return_val ==> FStar.Ghost.return (f return_val) == f r))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elift1_pq’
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
       (HasType @x0 (Tm_type uu___128))
       (HasType @x1 (Tm_type uu___129))
       (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___128))
       (HasType @x3 (Tm_arrow_c235386de017933d9934c991268d755b uu___128 @x2 @x0 @x1 uu___129))
       (HasType
        @x4
        (Tm_ghost_arrow_b1dd443b28b5cececf561e3a0e7173d3 uu___128 @x2 @x0 uu___129 @x3 @x1))
       (HasType @x5 (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 uu___128 @x2 @x0)))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(150,10-152,14)
      (and
       ;; def=FStar.Ghost.fsti(150,52-152,14); use=FStar.Ghost.fsti(150,52-152,14)
       (forall ((@x6 Term) (@x7 Term))
        (! (implies
          (and
           (HasType @x6 (FStar.Ghost.erased uu___129 @x1))
           (HasType @x7 @x1)
           ;; def=Prims.fst(160,41-160,42); use=FStar.Ghost.fsti(150,52-152,14)
           (= (FStar.Ghost.reveal uu___129 @x1 @x6) @x7))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(150,52-152,14)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 @x0)
              ;; def=FStar.Ghost.fsti(148,12-150,48); use=FStar.Ghost.fsti(150,52-152,14)
              (= (FStar.Ghost.reveal uu___128 @x0 @x5) @x8))
             ;; def=FStar.Ghost.fsti(148,17-148,20); use=FStar.Ghost.fsti(150,38-150,48)
             (or
              label_1
              ;; def=FStar.Ghost.fsti(148,17-148,20); use=FStar.Ghost.fsti(150,52-152,14)
              (Valid
               ;; def=FStar.Ghost.fsti(148,17-148,20); use=FStar.Ghost.fsti(150,52-152,14)
               (ApplyTT @x2 (FStar.Ghost.reveal uu___128 @x0 @x5)))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(150,52-152,14)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 @x0)
           ;; def=FStar.Ghost.fsti(151,8-151,30); use=FStar.Ghost.fsti(151,8-151,30)
           (= (FStar.Ghost.reveal uu___128 @x0 @x5) @x6))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Ghost.fsti(150,52-152,14)
          (and
           ;; def=FStar.Ghost.fsti(151,14-151,17); use=FStar.Ghost.fsti(151,22-151,30)
           (or
            label_2
            ;; def=FStar.Ghost.fsti(151,14-151,17); use=FStar.Ghost.fsti(151,22-151,30)
            (Valid
             ;; def=FStar.Ghost.fsti(151,14-151,17); use=FStar.Ghost.fsti(151,22-151,30)
             (ApplyTT @x2 (FStar.Ghost.reveal uu___128 @x0 @x5))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Ghost.fsti(150,52-152,14)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 (Tm_refine_1817f777d5994383ef13cd5575240364 uu___128 @x2 @x0))
               ;; def=Prims.fst(322,26-322,41); use=FStar.Ghost.fsti(150,52-152,14)
               (= @x7 (FStar.Ghost.reveal uu___128 @x0 @x5))
               ;; def=FStar.Ghost.fsti(151,6-151,30); use=FStar.Ghost.fsti(151,6-151,30)
               (= (FStar.Ghost.reveal uu___128 @x0 @x5) @x7))
              ;; def=FStar.Ghost.fsti(150,24-150,48); use=FStar.Ghost.fsti(152,2-152,14)
              (or
               label_3
               ;; def=FStar.Ghost.fsti(150,24-150,48); use=FStar.Ghost.fsti(152,2-152,14)
               (=
                (FStar.Ghost.reveal uu___129 @x1 (FStar.Ghost.return uu___129 @x1 (ApplyTT @x4 @x7)))
                (ApplyTT @x4 (FStar.Ghost.reveal uu___128 @x0 @x5)))))
             :qid @query.4))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Ghost.elift1_pq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_e0b16619573ca582b35d5fb805561335 (Universe Universe Term Term Term Term) Term)
; haseq for Tm_refine_0c9cc7066f159da9f2304f36bc009670
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x3)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
; haseq for Tm_refine_e0b16619573ca582b35d5fb805561335
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(135,6-135,48); use=FStar.Ghost.fsti(135,6-135,48)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e0b16619573ca582b35d5fb805561335 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 (FStar.Ghost.erased @u0 @x5))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e0b16619573ca582b35d5fb805561335 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_e0b16619573ca582b35d5fb805561335))
  :named haseqTm_refine_e0b16619573ca582b35d5fb805561335))
; refinement_interpretation
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(135,6-135,48); use=FStar.Ghost.fsti(135,6-135,48)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e0b16619573ca582b35d5fb805561335 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased @u2 @x7))
      ;; def=FStar.Ghost.fsti(135,21-135,46); use=FStar.Ghost.fsti(135,21-135,46)
      (Valid
       ;; def=FStar.Ghost.fsti(135,21-135,46); use=FStar.Ghost.fsti(135,21-135,46)
       (ApplyTT (ApplyTT @x4 (FStar.Ghost.reveal @u3 @x5 @x6)) (FStar.Ghost.reveal @u2 @x7 @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e0b16619573ca582b35d5fb805561335 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_e0b16619573ca582b35d5fb805561335))
  :named refinement_interpretation_Tm_refine_e0b16619573ca582b35d5fb805561335))
; refinement kinding
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(135,6-135,48); use=FStar.Ghost.fsti(135,6-135,48)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_e0b16619573ca582b35d5fb805561335 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_e0b16619573ca582b35d5fb805561335 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e0b16619573ca582b35d5fb805561335))
  :named refinement_kinding_Tm_refine_e0b16619573ca582b35d5fb805561335))
(push) ;; push{1
; universe local constant
(declare-fun uu___172 () Universe)
; universe local constant
(declare-fun uu___173 () Universe)
; universe local constant
(declare-fun uu___174 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; x: a -> y: b{p x y} -> _: c -> prop
(declare-fun
 Tm_arrow_cac36ca51d078fadacec9e27e0057882
 (Term Universe Term Term Term Universe Universe)
 Term)
; kinding_Tm_arrow_cac36ca51d078fadacec9e27e0057882
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(159,8-161,44); use=FStar.Ghost.fsti(161,15-161,44)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@u6 Universe))
   (! (HasType
     (Tm_arrow_cac36ca51d078fadacec9e27e0057882 @x0 @u1 @x2 @x3 @x4 @u5 @u6)
     (Tm_type (U_max (U_max @u5 @u6) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_cac36ca51d078fadacec9e27e0057882 @x0 @u1 @x2 @x3 @x4 @u5 @u6)
       (Tm_type (U_max (U_max @u5 @u6) @u1))))
    :qid kinding_Tm_arrow_cac36ca51d078fadacec9e27e0057882))
  :named kinding_Tm_arrow_cac36ca51d078fadacec9e27e0057882))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(159,8-161,44); use=FStar.Ghost.fsti(161,15-161,44)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe)
     (@u8 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_cac36ca51d078fadacec9e27e0057882 @x2 @u3 @x4 @x5 @x6 @u7 @u8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_cac36ca51d078fadacec9e27e0057882 @x2 @u3 @x4 @x5 @x6 @u7 @u8)))
    :qid FStar.Ghost_pre_typing_Tm_arrow_cac36ca51d078fadacec9e27e0057882))
  :named FStar.Ghost_pre_typing_Tm_arrow_cac36ca51d078fadacec9e27e0057882))
; interpretation_Tm_arrow_cac36ca51d078fadacec9e27e0057882
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(159,8-161,44); use=FStar.Ghost.fsti(161,15-161,44)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cac36ca51d078fadacec9e27e0057882 @x1 @u2 @x3 @x4 @x5 @u6 @u7))
     (and
      ;; def=FStar.Ghost.fsti(159,8-161,44); use=FStar.Ghost.fsti(161,15-161,44)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x8 @x1)
          (HasType @x9 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x8 @x4))
          (HasType @x10 @x5))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10))
        :qid FStar.Ghost_interpretation_Tm_arrow_cac36ca51d078fadacec9e27e0057882.1))
      (IsTotFun @x0)
      ;; def=FStar.Ghost.fsti(159,8-161,44); use=FStar.Ghost.fsti(161,15-161,44)
      (forall ((@x8 Term))
       (! (implies (HasType @x8 @x1) (IsTotFun (ApplyTT @x0 @x8)))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.Ghost_interpretation_Tm_arrow_cac36ca51d078fadacec9e27e0057882.2))
      ;; def=FStar.Ghost.fsti(159,8-161,44); use=FStar.Ghost.fsti(161,15-161,44)
      (forall ((@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x8 @x1)
          (HasType @x9 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x8 @x4)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT @x0 @x8) @x9))
        :qid FStar.Ghost_interpretation_Tm_arrow_cac36ca51d078fadacec9e27e0057882.3))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_cac36ca51d078fadacec9e27e0057882 @x1 @u2 @x3 @x4 @x5 @u6 @u7)))
    :qid FStar.Ghost_interpretation_Tm_arrow_cac36ca51d078fadacec9e27e0057882))
  :named FStar.Ghost_interpretation_Tm_arrow_cac36ca51d078fadacec9e27e0057882))

(declare-fun Tm_refine_7fd4c7a5fd5f11d13f068e5257717ce2 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(162,40-162,55); use=FStar.Ghost.fsti(162,40-162,55)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_7fd4c7a5fd5f11d13f068e5257717ce2 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_7fd4c7a5fd5f11d13f068e5257717ce2 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_7fd4c7a5fd5f11d13f068e5257717ce2))
  :named refinement_kinding_Tm_refine_7fd4c7a5fd5f11d13f068e5257717ce2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(162,40-162,55); use=FStar.Ghost.fsti(162,40-162,55)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7fd4c7a5fd5f11d13f068e5257717ce2 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x6)
      ;; def=FStar.Ghost.fsti(162,46-162,53); use=FStar.Ghost.fsti(162,46-162,53)
      (Valid
       ;; def=FStar.Ghost.fsti(162,46-162,53); use=FStar.Ghost.fsti(162,46-162,53)
       (ApplyTT (ApplyTT (ApplyTT @x3 @x4) @x5) @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_7fd4c7a5fd5f11d13f068e5257717ce2 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_7fd4c7a5fd5f11d13f068e5257717ce2))
  :named refinement_interpretation_Tm_refine_7fd4c7a5fd5f11d13f068e5257717ce2))
; haseq for Tm_refine_7fd4c7a5fd5f11d13f068e5257717ce2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(162,40-162,55); use=FStar.Ghost.fsti(162,40-162,55)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_7fd4c7a5fd5f11d13f068e5257717ce2 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x4)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_7fd4c7a5fd5f11d13f068e5257717ce2 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_7fd4c7a5fd5f11d13f068e5257717ce2))
  :named haseqTm_refine_7fd4c7a5fd5f11d13f068e5257717ce2))
; x: a -> y: b{p x y} -> Prims.GTot (z: c{q x y z})
(declare-fun
 Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013
 (Term Universe Term Term Universe Term Term Universe)
 Term)
; kinding_Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(159,8-162,55); use=FStar.Ghost.fsti(162,15-162,55)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe))
   (! (HasType
     (Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013 @x0 @u1 @x2 @x3 @u4 @x5 @x6 @u7)
     (Tm_type (U_max (U_max @u7 @u4) @u1)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013 @x0 @u1 @x2 @x3 @u4 @x5 @x6 @u7)
       (Tm_type (U_max (U_max @u7 @u4) @u1))))
    :qid kinding_Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013))
  :named kinding_Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(159,8-162,55); use=FStar.Ghost.fsti(162,15-162,55)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@u9 Universe))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013 @x2 @u3 @x4 @x5 @u6 @x7 @x8 @u9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013 @x2 @u3 @x4 @x5 @u6 @x7 @x8 @u9)))
    :qid FStar.Ghost_pre_typing_Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013))
  :named FStar.Ghost_pre_typing_Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013))
; interpretation_Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Ghost.fsti(159,8-162,55); use=FStar.Ghost.fsti(162,15-162,55)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@u8 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013 @x1 @u2 @x3 @x4 @u5 @x6 @x7 @u8))
     (and
      ;; def=FStar.Ghost.fsti(159,8-162,55); use=FStar.Ghost.fsti(162,15-162,55)
      (forall ((@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x9 @x1)
          (HasType @x10 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x9 @x4)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x9) @x10)
          (Tm_refine_7fd4c7a5fd5f11d13f068e5257717ce2 @u5 @x6 @x9 @x10 @x7)))
        :pattern ((ApplyTT (ApplyTT @x0 @x9) @x10))
        :qid FStar.Ghost_interpretation_Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013 @x1 @u2 @x3 @x4 @u5 @x6 @x7 @u8)))
    :qid FStar.Ghost_interpretation_Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013))
  :named FStar.Ghost_interpretation_Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013))


; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (c: Type)
;   (p: (_: a -> _: b -> Prims.prop))
;   (q: (x: a -> y: b{p x y} -> _: c -> Prims.prop))
;   (f: (x: a -> y: b{p x y} -> Prims.GTot (z: c{q x y z})))
;   (ra: FStar.Ghost.erased a)
;   (rb: FStar.Ghost.erased b {p ra rb}).
;   (forall (z: FStar.Ghost.erased c) (any_result: c).
;       z == any_result ==>
;       (forall (any_result: a).
;           ra == any_result ==> (forall (any_result: b). rb == any_result ==> p ra rb))) /\
;   (forall (any_result: a).
;       ra == any_result ==>
;       (forall (any_result: b).
;           rb == any_result ==>
;           p any_result rb /\
;           (forall (return_val: y: b{p any_result y}).
;               return_val == rb ==>
;               rb == return_val ==> FStar.Ghost.return (f any_result return_val) == f ra rb)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elift2_pq’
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
       (HasType @x0 (Tm_type uu___172))
       (HasType @x1 (Tm_type uu___173))
       (HasType @x2 (Tm_type uu___174))
       (HasType @x3 (Tm_arrow_31fe7d03224bee7fcd204111b66673d1 @x0 @x1 uu___172 uu___173))
       (HasType
        @x4
        (Tm_arrow_cac36ca51d078fadacec9e27e0057882 @x0 uu___173 @x3 @x1 @x2 uu___172 uu___174))
       (HasType
        @x5
        (Tm_ghost_arrow_a3ba0d270fba98dd7b92a104b3e63013
         @x0
         uu___173
         @x3
         @x1
         uu___174
         @x4
         @x2
         uu___172))
       (HasType @x6 (FStar.Ghost.erased uu___172 @x0))
       (HasType @x7 (Tm_refine_e0b16619573ca582b35d5fb805561335 uu___173 uu___172 @x3 @x0 @x6 @x1)))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(165,10-168,16)
      (and
       ;; def=FStar.Ghost.fsti(165,65-168,16); use=FStar.Ghost.fsti(165,65-168,16)
       (forall ((@x8 Term) (@x9 Term))
        (! (implies
          (and
           (HasType @x8 (FStar.Ghost.erased uu___174 @x2))
           (HasType @x9 @x2)
           ;; def=Prims.fst(160,41-160,42); use=FStar.Ghost.fsti(165,65-168,16)
           (= (FStar.Ghost.reveal uu___174 @x2 @x8) @x9))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(165,65-168,16)
          (forall ((@x10 Term))
           (! (implies
             (and
              (HasType @x10 @x0)
              ;; def=FStar.Ghost.fsti(162,12-165,49); use=FStar.Ghost.fsti(165,65-168,16)
              (= (FStar.Ghost.reveal uu___172 @x0 @x6) @x10))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(165,65-168,16)
             (forall ((@x11 Term))
              (! (implies
                (and
                 (HasType @x11 @x1)
                 ;; def=FStar.Ghost.fsti(162,20-165,61); use=FStar.Ghost.fsti(165,65-168,16)
                 (= (FStar.Ghost.reveal uu___173 @x1 @x7) @x11))
                ;; def=FStar.Ghost.fsti(162,25-162,30); use=FStar.Ghost.fsti(165,50-165,61)
                (or
                 label_1
                 ;; def=FStar.Ghost.fsti(162,25-162,30); use=FStar.Ghost.fsti(165,65-168,16)
                 (Valid
                  ;; def=FStar.Ghost.fsti(162,25-162,30); use=FStar.Ghost.fsti(165,65-168,16)
                  (ApplyTT
                   (ApplyTT @x3 (FStar.Ghost.reveal uu___172 @x0 @x6))
                   (FStar.Ghost.reveal uu___173 @x1 @x7)))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(165,65-168,16)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 @x0)
           ;; def=FStar.Ghost.fsti(166,6-166,19); use=FStar.Ghost.fsti(166,6-166,19)
           (= (FStar.Ghost.reveal uu___172 @x0 @x6) @x8))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Ghost.fsti(165,65-168,16)
          (forall ((@x9 Term))
           (! (implies
             (and
              (HasType @x9 @x1)
              ;; def=FStar.Ghost.fsti(167,8-167,33); use=FStar.Ghost.fsti(167,8-167,33)
              (= (FStar.Ghost.reveal uu___173 @x1 @x7) @x9))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Ghost.fsti(165,65-168,16)
             (and
              ;; def=FStar.Ghost.fsti(167,14-167,19); use=FStar.Ghost.fsti(167,24-167,33)
              (or
               label_2
               ;; def=FStar.Ghost.fsti(167,14-167,19); use=FStar.Ghost.fsti(167,24-167,33)
               (Valid
                ;; def=FStar.Ghost.fsti(167,14-167,19); use=FStar.Ghost.fsti(167,24-167,33)
                (ApplyTT (ApplyTT @x3 @x8) (FStar.Ghost.reveal uu___173 @x1 @x7))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Ghost.fsti(165,65-168,16)
              (forall ((@x10 Term))
               (! (implies
                 (and
                  (HasType @x10 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 uu___173 @x3 @x8 @x1))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Ghost.fsti(165,65-168,16)
                  (= @x10 (FStar.Ghost.reveal uu___173 @x1 @x7))
                  ;; def=FStar.Ghost.fsti(167,6-167,33); use=FStar.Ghost.fsti(167,6-167,33)
                  (= (FStar.Ghost.reveal uu___173 @x1 @x7) @x10))
                 ;; def=FStar.Ghost.fsti(165,24-165,61); use=FStar.Ghost.fsti(168,2-168,16)
                 (or
                  label_3
                  ;; def=FStar.Ghost.fsti(165,24-165,61); use=FStar.Ghost.fsti(168,2-168,16)
                  (=
                   (FStar.Ghost.reveal
                    uu___174
                    @x2
                    (FStar.Ghost.return uu___174 @x2 (ApplyTT (ApplyTT @x5 @x8) @x10)))
                   (ApplyTT
                    (ApplyTT @x5 (FStar.Ghost.reveal uu___172 @x0 @x6))
                    (FStar.Ghost.reveal uu___173 @x1 @x7)))))
                :qid @query.6))))
            :qid @query.5)))
         :qid @query.4))))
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

; QUERY ID: (FStar.Ghost.elift2_pq, 1)
; STATUS: unsat
