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
(declare-fun s () Universe)
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (s: Type) (a: Type) (x: a).
;   (* - Could not prove post-condition *)
;   forall (s: s). (* - Could not prove post-condition *) x == (x, s)._1 /\ s == (x, s)._2
; Context: While encoding a query
; While typechecking the top-level declaration ‘let return’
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
      (and (HasType @x0 (Tm_type s)) (HasType @x1 (Tm_type a)) (HasType @x2 @x1))
      ;; def=PulseCore.HoareStateMonad.fst(24,2-24,15); use=PulseCore.HoareStateMonad.fst(24,2-24,15)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x0)
         ;; def=PulseCore.HoareStateMonad.fst(23,39-23,57); use=PulseCore.HoareStateMonad.fst(24,11-24,12)
         (and
          ;; def=PulseCore.HoareStateMonad.fst(23,39-23,45); use=PulseCore.HoareStateMonad.fst(24,11-24,12)
          (or
           label_1
           ;; def=PulseCore.HoareStateMonad.fst(23,39-23,45); use=PulseCore.HoareStateMonad.fst(24,11-24,12)
           (=
            @x2
            (FStar.Pervasives.Native.__proj__Mktuple2__item___1
             a
             s
             @x1
             @x0
             (FStar.Pervasives.Native.Mktuple2 a s @x1 @x0 @x2 @x3))))
          ;; def=PulseCore.HoareStateMonad.fst(23,49-23,57); use=PulseCore.HoareStateMonad.fst(24,11-24,12)
          (or
           label_2
           ;; def=PulseCore.HoareStateMonad.fst(23,49-23,57); use=PulseCore.HoareStateMonad.fst(24,11-24,12)
           (=
            @x3
            (FStar.Pervasives.Native.__proj__Mktuple2__item___2
             a
             s
             @x1
             @x0
             (FStar.Pervasives.Native.Mktuple2 a s @x1 @x0 @x2 @x3))))))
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

; QUERY ID: (PulseCore.HoareStateMonad.return, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun PulseCore.HoareStateMonad.ens_t (Universe Universe Term Term) Term)
(declare-fun PulseCore.HoareStateMonad.req_t (Universe Term) Term)
(declare-fun PulseCore.HoareStateMonad.st (Universe Universe Term Term Term Term) Term)
; _: s -> _: a -> _: s -> prop
(declare-fun Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d (Term Term Universe Universe) Term)
; s0: s{pre s0} -> res: (a & s){post s0 res._1 res._2}
(declare-fun Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 (Universe Term Term Universe Term Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_2da9f3b347459b65d2b2b88958ad0770 (Universe Universe Term Term Term Term) Term)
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
; interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d
;;; Fact-ids: Name PulseCore.HoareStateMonad.ens_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x1 @x2 @u3 @u4))
     (and
      ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2) (HasType @x7 @x1))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d.1))
      (IsTotFun @x0)
      ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d.2))
      ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x1 @x2 @u3 @u4)))
    :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d))
  :named PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d))
; interpretation_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(28,2-33,5); use=PulseCore.HoareStateMonad.fsti(28,2-33,5)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 @u1 @x2 @x3 @u4 @x5 @x6))
     (and
      ;; def=PulseCore.HoareStateMonad.fsti(28,2-33,5); use=PulseCore.HoareStateMonad.fsti(28,2-33,5)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 (Tm_refine_1817f777d5994383ef13cd5575240364 @u1 @x2 @x3))
         (HasType
          (ApplyTT @x0 @x7)
          (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u4 @u1 @x5 @x7 @x6 @x3)))
        :pattern ((ApplyTT @x0 @x7))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 @u1 @x2 @x3 @u4 @x5 @x6)))
    :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606))
  :named PulseCore.HoareStateMonad_interpretation_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606))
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
; Equation for PulseCore.HoareStateMonad.ens_t
;;; Fact-ids: Name PulseCore.HoareStateMonad.ens_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(20,4-20,9); use=PulseCore.HoareStateMonad.fsti(20,4-20,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.HoareStateMonad.ens_t @u0 @u1 @x2 @x3)
     (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x2 @x3 @u0 @u1))
    :pattern ((PulseCore.HoareStateMonad.ens_t @u0 @u1 @x2 @x3))
    :qid equation_PulseCore.HoareStateMonad.ens_t))
  :named equation_PulseCore.HoareStateMonad.ens_t))
; Equation for PulseCore.HoareStateMonad.req_t
;;; Fact-ids: Name PulseCore.HoareStateMonad.req_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(19,4-19,9); use=PulseCore.HoareStateMonad.fsti(19,4-19,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.HoareStateMonad.req_t @u0 @x1)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
    :pattern ((PulseCore.HoareStateMonad.req_t @u0 @x1))
    :qid equation_PulseCore.HoareStateMonad.req_t))
  :named equation_PulseCore.HoareStateMonad.req_t))
; Equation for PulseCore.HoareStateMonad.st
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(22,4-22,6); use=PulseCore.HoareStateMonad.fsti(22,4-22,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.HoareStateMonad.st @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 @u0 @x4 @x2 @u1 @x5 @x3))
    :pattern ((PulseCore.HoareStateMonad.st @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_PulseCore.HoareStateMonad.st))
  :named equation_PulseCore.HoareStateMonad.st))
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
; haseq for Tm_refine_2da9f3b347459b65d2b2b88958ad0770
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.HoareStateMonad.fsti(29,7-33,5)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x4 @x5))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 @u1)
        (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_2da9f3b347459b65d2b2b88958ad0770))
  :named haseqTm_refine_2da9f3b347459b65d2b2b88958ad0770))
; kinding_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d
;;; Fact-ids: Name PulseCore.HoareStateMonad.ens_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d))
  :named kinding_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d))
; kinding_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(28,2-33,5); use=PulseCore.HoareStateMonad.fsti(28,2-33,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 @u0 @x1 @x2 @u3 @x4 @x5)
     (Tm_type (U_max @u3 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 @u0 @x1 @x2 @u3 @x4 @x5)
       (Tm_type (U_max @u3 @u0))))
    :qid kinding_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606))
  :named kinding_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606))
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
; refinement_interpretation
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.HoareStateMonad.fsti(29,7-33,5)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x6 @x7))
      ;; def=PulseCore.HoareStateMonad.fsti(31,12-31,33); use=PulseCore.HoareStateMonad.fsti(31,12-31,33)
      (Valid
       ;; def=PulseCore.HoareStateMonad.fsti(31,12-31,33); use=PulseCore.HoareStateMonad.fsti(31,12-31,33)
       (ApplyTT
        (ApplyTT
         (ApplyTT @x4 @x5)
         (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u2 @u3 @x6 @x7 @x1))
        (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u2 @u3 @x6 @x7 @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_2da9f3b347459b65d2b2b88958ad0770))
  :named refinement_interpretation_Tm_refine_2da9f3b347459b65d2b2b88958ad0770))
; refinement kinding
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
; refinement kinding
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.HoareStateMonad.fsti(29,7-33,5)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_2da9f3b347459b65d2b2b88958ad0770))
  :named refinement_kinding_Tm_refine_2da9f3b347459b65d2b2b88958ad0770))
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
;;; Fact-ids: Name PulseCore.HoareStateMonad.ens_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(20,4-20,9); use=PulseCore.HoareStateMonad.fsti(20,4-20,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
     (HasType (PulseCore.HoareStateMonad.ens_t @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :pattern ((PulseCore.HoareStateMonad.ens_t @u0 @u1 @x2 @x3))
    :qid typing_PulseCore.HoareStateMonad.ens_t))
  :named typing_PulseCore.HoareStateMonad.ens_t))
; free var typing
;;; Fact-ids: Name PulseCore.HoareStateMonad.req_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(19,4-19,9); use=PulseCore.HoareStateMonad.fsti(19,4-19,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (PulseCore.HoareStateMonad.req_t @u0 @x1) (Tm_type @u0)))
    :pattern ((PulseCore.HoareStateMonad.req_t @u0 @x1))
    :qid typing_PulseCore.HoareStateMonad.req_t))
  :named typing_PulseCore.HoareStateMonad.req_t))
; free var typing
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(22,4-22,6); use=PulseCore.HoareStateMonad.fsti(22,4-22,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (PulseCore.HoareStateMonad.req_t @u0 @x2))
      (HasType @x5 (PulseCore.HoareStateMonad.ens_t @u0 @u1 @x2 @x3)))
     (HasType (PulseCore.HoareStateMonad.st @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type (U_max @u1 @u0))))
    :pattern ((PulseCore.HoareStateMonad.st @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.HoareStateMonad.st))
  :named typing_PulseCore.HoareStateMonad.st))
(push) ;; push{1
; universe local constant
(declare-fun s () Universe)
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: a -> req_t s
(declare-fun Tm_arrow_ecffaffc5178e08b84ddd74214972022 (Term Universe Term Universe) Term)
; kinding_Tm_arrow_ecffaffc5178e08b84ddd74214972022
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fst(28,8-32,26); use=PulseCore.HoareStateMonad.fst(32,14-32,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_ecffaffc5178e08b84ddd74214972022 @x0 @u1 @x2 @u3) (Tm_type (U_max @u3 @u1)))
    :pattern
     ((HasType (Tm_arrow_ecffaffc5178e08b84ddd74214972022 @x0 @u1 @x2 @u3) (Tm_type (U_max @u3 @u1))))
    :qid kinding_Tm_arrow_ecffaffc5178e08b84ddd74214972022))
  :named kinding_Tm_arrow_ecffaffc5178e08b84ddd74214972022))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fst(28,8-32,26); use=PulseCore.HoareStateMonad.fst(32,14-32,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_ecffaffc5178e08b84ddd74214972022 @x2 @u3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_ecffaffc5178e08b84ddd74214972022 @x2 @u3 @x4 @u5)))
    :qid PulseCore.HoareStateMonad_pre_typing_Tm_arrow_ecffaffc5178e08b84ddd74214972022))
  :named PulseCore.HoareStateMonad_pre_typing_Tm_arrow_ecffaffc5178e08b84ddd74214972022))
; interpretation_Tm_arrow_ecffaffc5178e08b84ddd74214972022
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fst(28,8-32,26); use=PulseCore.HoareStateMonad.fst(32,14-32,26)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ecffaffc5178e08b84ddd74214972022 @x1 @u2 @x3 @u4))
     (and
      ;; def=PulseCore.HoareStateMonad.fst(28,8-32,26); use=PulseCore.HoareStateMonad.fst(32,14-32,26)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (PulseCore.HoareStateMonad.req_t @u2 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_ecffaffc5178e08b84ddd74214972022.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ecffaffc5178e08b84ddd74214972022 @x1 @u2 @x3 @u4)))
    :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_ecffaffc5178e08b84ddd74214972022))
  :named PulseCore.HoareStateMonad_interpretation_Tm_arrow_ecffaffc5178e08b84ddd74214972022))
; _: a -> ens_t s b
(declare-fun
 Tm_arrow_ead86d63062917e8c6af1c71963198c1
 (Term Universe Universe Term Term Universe)
 Term)
; kinding_Tm_arrow_ead86d63062917e8c6af1c71963198c1
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fst(28,8-33,28); use=PulseCore.HoareStateMonad.fst(33,14-33,28)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (HasType
     (Tm_arrow_ead86d63062917e8c6af1c71963198c1 @x0 @u1 @u2 @x3 @x4 @u5)
     (Tm_type (U_max (U_max @u5 @u1) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_ead86d63062917e8c6af1c71963198c1 @x0 @u1 @u2 @x3 @x4 @u5)
       (Tm_type (U_max (U_max @u5 @u1) @u2))))
    :qid kinding_Tm_arrow_ead86d63062917e8c6af1c71963198c1))
  :named kinding_Tm_arrow_ead86d63062917e8c6af1c71963198c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fst(28,8-33,28); use=PulseCore.HoareStateMonad.fst(33,14-33,28)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_ead86d63062917e8c6af1c71963198c1 @x2 @u3 @u4 @x5 @x6 @u7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_ead86d63062917e8c6af1c71963198c1 @x2 @u3 @u4 @x5 @x6 @u7)))
    :qid PulseCore.HoareStateMonad_pre_typing_Tm_arrow_ead86d63062917e8c6af1c71963198c1))
  :named PulseCore.HoareStateMonad_pre_typing_Tm_arrow_ead86d63062917e8c6af1c71963198c1))
; interpretation_Tm_arrow_ead86d63062917e8c6af1c71963198c1
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fst(28,8-33,28); use=PulseCore.HoareStateMonad.fst(33,14-33,28)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ead86d63062917e8c6af1c71963198c1 @x1 @u2 @u3 @x4 @x5 @u6))
     (and
      ;; def=PulseCore.HoareStateMonad.fst(28,8-33,28); use=PulseCore.HoareStateMonad.fst(33,14-33,28)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 @x1)
         (HasType (ApplyTT @x0 @x7) (PulseCore.HoareStateMonad.ens_t @u2 @u3 @x4 @x5)))
        :pattern ((ApplyTT @x0 @x7))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_ead86d63062917e8c6af1c71963198c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ead86d63062917e8c6af1c71963198c1 @x1 @u2 @u3 @x4 @x5 @u6)))
    :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_ead86d63062917e8c6af1c71963198c1))
  :named PulseCore.HoareStateMonad_interpretation_Tm_arrow_ead86d63062917e8c6af1c71963198c1))
; x: a -> st b (req_g x) (ens_g x)
(declare-fun
 Tm_arrow_caf75db7dedb80d36761c486211a193d
 (Term Universe Universe Term Term Term Term Universe)
 Term)
; kinding_Tm_arrow_caf75db7dedb80d36761c486211a193d
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fst(28,8-35,41); use=PulseCore.HoareStateMonad.fst(35,12-35,41)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe))
   (! (HasType
     (Tm_arrow_caf75db7dedb80d36761c486211a193d @x0 @u1 @u2 @x3 @x4 @x5 @x6 @u7)
     (Tm_type (U_max (U_max @u7 @u1) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_caf75db7dedb80d36761c486211a193d @x0 @u1 @u2 @x3 @x4 @x5 @x6 @u7)
       (Tm_type (U_max (U_max @u7 @u1) @u2))))
    :qid kinding_Tm_arrow_caf75db7dedb80d36761c486211a193d))
  :named kinding_Tm_arrow_caf75db7dedb80d36761c486211a193d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fst(28,8-35,41); use=PulseCore.HoareStateMonad.fst(35,12-35,41)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@u9 Universe))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_caf75db7dedb80d36761c486211a193d @x2 @u3 @u4 @x5 @x6 @x7 @x8 @u9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_caf75db7dedb80d36761c486211a193d @x2 @u3 @u4 @x5 @x6 @x7 @x8 @u9)))
    :qid PulseCore.HoareStateMonad_pre_typing_Tm_arrow_caf75db7dedb80d36761c486211a193d))
  :named PulseCore.HoareStateMonad_pre_typing_Tm_arrow_caf75db7dedb80d36761c486211a193d))
; interpretation_Tm_arrow_caf75db7dedb80d36761c486211a193d
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fst(28,8-35,41); use=PulseCore.HoareStateMonad.fst(35,12-35,41)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@u8 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_caf75db7dedb80d36761c486211a193d @x1 @u2 @u3 @x4 @x5 @x6 @x7 @u8))
     (and
      ;; def=PulseCore.HoareStateMonad.fst(28,8-35,41); use=PulseCore.HoareStateMonad.fst(35,12-35,41)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 @x1)
         (HasType
          (ApplyTT @x0 @x9)
          (PulseCore.HoareStateMonad.st @u2 @u3 @x4 @x5 (ApplyTT @x6 @x9) (ApplyTT @x7 @x9))))
        :pattern ((ApplyTT @x0 @x9))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_caf75db7dedb80d36761c486211a193d.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_caf75db7dedb80d36761c486211a193d @x1 @u2 @u3 @x4 @x5 @x6 @x7 @u8)))
    :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_caf75db7dedb80d36761c486211a193d))
  :named PulseCore.HoareStateMonad_interpretation_Tm_arrow_caf75db7dedb80d36761c486211a193d))
(declare-fun
 Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(28,2-28,17); use=PulseCore.HoareStateMonad.fst(39,2-39,38)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type @u1))
    :pattern
     ((HasType
       (Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type @u1)))
    :qid refinement_kinding_Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06))
  :named refinement_kinding_Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(28,2-28,17); use=PulseCore.HoareStateMonad.fst(39,2-39,38)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 @x6)
      ;; def=PulseCore.HoareStateMonad.fst(37,13-37,21); use=PulseCore.HoareStateMonad.fst(39,2-39,38)
      (Valid
       ;; def=PulseCore.HoareStateMonad.fst(37,13-37,21); use=PulseCore.HoareStateMonad.fst(39,2-39,38)
       (ApplyTT @x4 @x1))
      ;; def=PulseCore.HoareStateMonad.fst(37,25-37,70); use=PulseCore.HoareStateMonad.fst(39,2-39,38)
      (forall ((@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x9 @x5)
          (HasType @x10 @x6)
          ;; def=PulseCore.HoareStateMonad.fst(37,39-37,52); use=PulseCore.HoareStateMonad.fst(39,2-39,38)
          (Valid
           ;; def=PulseCore.HoareStateMonad.fst(37,39-37,52); use=PulseCore.HoareStateMonad.fst(39,2-39,38)
           (ApplyTT (ApplyTT (ApplyTT @x7 @x1) @x9) @x10)))
         ;; def=PulseCore.HoareStateMonad.fst(37,57-37,69); use=PulseCore.HoareStateMonad.fst(39,2-39,38)
         (Valid
          ;; def=PulseCore.HoareStateMonad.fst(37,57-37,69); use=PulseCore.HoareStateMonad.fst(39,2-39,38)
          (ApplyTT (ApplyTT @x8 @x9) @x10)))
        :qid refinement_interpretation_Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06))
  :named refinement_interpretation_Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06))
; haseq for Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(28,2-28,17); use=PulseCore.HoareStateMonad.fst(39,2-39,38)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u1 (Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq @u1 @x4)))
    :pattern
     ((Valid
       (Prims.hasEq @u1 (Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06 @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_95e6e057f398b11b0fa0b01d8d0dcb06))
  :named haseqTm_refine_95e6e057f398b11b0fa0b01d8d0dcb06))


(declare-fun
 Tm_refine_d957acbcc694daf6547dd7cd5fb10fe8
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.HoareStateMonad.fst(39,11-39,38)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_d957acbcc694daf6547dd7cd5fb10fe8 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_d957acbcc694daf6547dd7cd5fb10fe8 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_d957acbcc694daf6547dd7cd5fb10fe8))
  :named refinement_kinding_Tm_refine_d957acbcc694daf6547dd7cd5fb10fe8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.HoareStateMonad.fst(39,11-39,38)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d957acbcc694daf6547dd7cd5fb10fe8 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x7 @x8))
      ;; def=PulseCore.HoareStateMonad.fsti(31,12-31,33); use=PulseCore.HoareStateMonad.fst(39,11-39,38)
      (Valid
       ;; def=PulseCore.HoareStateMonad.fsti(31,12-31,33); use=PulseCore.HoareStateMonad.fst(39,11-39,38)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT @x4 @x5) @x6)
         (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u2 @u3 @x7 @x8 @x1))
        (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u2 @u3 @x7 @x8 @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d957acbcc694daf6547dd7cd5fb10fe8 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_d957acbcc694daf6547dd7cd5fb10fe8))
  :named refinement_interpretation_Tm_refine_d957acbcc694daf6547dd7cd5fb10fe8))
; haseq for Tm_refine_d957acbcc694daf6547dd7cd5fb10fe8
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.HoareStateMonad.fst(39,11-39,38)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Tm_refine_d957acbcc694daf6547dd7cd5fb10fe8 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x5 @x6))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 @u1)
        (Tm_refine_d957acbcc694daf6547dd7cd5fb10fe8 @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_d957acbcc694daf6547dd7cd5fb10fe8))
  :named haseqTm_refine_d957acbcc694daf6547dd7cd5fb10fe8))
; Encoding query formula : forall (s: Type)
;   (a: Type)
;   (b: Type)
;   (req_f: PulseCore.HoareStateMonad.req_t s)
;   (ens_f: PulseCore.HoareStateMonad.ens_t s a)
;   (req_g: (_: a -> PulseCore.HoareStateMonad.req_t s))
;   (ens_g: (_: a -> PulseCore.HoareStateMonad.ens_t s b))
;   (f: PulseCore.HoareStateMonad.st a req_f ens_f)
;   (g: (x: a -> PulseCore.HoareStateMonad.st b (req_g x) (ens_g x))).
;   (* - Could not prove post-condition *)
;   forall (s0: s{req_f s0 /\ (forall (x: a) (s1: s). ens_f s0 x s1 ==> req_g x s1)}).
;     (* - Could not prove post-condition *)
;     (req_f s0 /\ (forall (x: a) (s1: s). ens_f s0 x s1 ==> req_g x s1) ==> req_f s0) /\
;     (forall (any_result: s0: s{req_f s0 /\ (forall (x: a) (s1: s). ens_f s0 x s1 ==> req_g x s1)}).
;         s0 == any_result ==>
;         (forall (any_result: res: (a & s){ens_f s0 res._1 res._2}).
;             f s0 == any_result ==>
;             (forall (b: a) (b: s).
;                 any_result == (b, b) ==>
;                 req_g b b /\
;                 (forall (any_result: s).
;                     b == any_result ==>
;                     (forall (any_result: res: (b & s){ens_g b b res._1 res._2}).
;                         g b b == any_result ==>
;                         ens_g b b (g b b)._1 (g b b)._2 ==>
;                         req_f s0 /\
;                         (exists (x: a) (s1: s).
;                             ens_f s0 x s1 /\ req_g x s1 /\ ens_g x s1 (g b b)._1 (g b b)._2))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bind’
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
      (@x8 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type s))
       (HasType @x1 (Tm_type a))
       (HasType @x2 (Tm_type b))
       (HasType @x3 (PulseCore.HoareStateMonad.req_t s @x0))
       (HasType @x4 (PulseCore.HoareStateMonad.ens_t s a @x0 @x1))
       (HasType @x5 (Tm_arrow_ecffaffc5178e08b84ddd74214972022 @x1 s @x0 a))
       (HasType @x6 (Tm_arrow_ead86d63062917e8c6af1c71963198c1 @x1 s b @x0 @x2 a))
       (HasType @x7 (PulseCore.HoareStateMonad.st s a @x0 @x1 @x3 @x4))
       (HasType @x8 (Tm_arrow_caf75db7dedb80d36761c486211a193d @x1 s b @x0 @x2 @x5 @x6 a)))
      ;; def=PulseCore.HoareStateMonad.fst(39,2-39,38); use=PulseCore.HoareStateMonad.fst(39,2-39,38)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 (Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06 a s @x3 @x1 @x0 @x4 @x5))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.HoareStateMonad.fst(39,11-39,38)
         (and
          (implies
           ;; def=PulseCore.HoareStateMonad.fst(37,13-37,70); use=PulseCore.HoareStateMonad.fst(39,26-39,28)
           (and
            ;; def=PulseCore.HoareStateMonad.fst(37,13-37,21); use=PulseCore.HoareStateMonad.fst(39,26-39,28)
            (Valid
             ;; def=PulseCore.HoareStateMonad.fst(37,13-37,21); use=PulseCore.HoareStateMonad.fst(39,26-39,28)
             (ApplyTT @x3 @x9))
            ;; def=PulseCore.HoareStateMonad.fst(37,25-37,70); use=PulseCore.HoareStateMonad.fst(39,26-39,28)
            (forall ((@x10 Term) (@x11 Term))
             (! (implies
               (and
                (HasType @x10 @x1)
                (HasType @x11 @x0)
                ;; def=PulseCore.HoareStateMonad.fst(37,39-37,52); use=PulseCore.HoareStateMonad.fst(39,26-39,28)
                (Valid
                 ;; def=PulseCore.HoareStateMonad.fst(37,39-37,52); use=PulseCore.HoareStateMonad.fst(39,26-39,28)
                 (ApplyTT (ApplyTT (ApplyTT @x4 @x9) @x10) @x11)))
               ;; def=PulseCore.HoareStateMonad.fst(37,57-37,69); use=PulseCore.HoareStateMonad.fst(39,26-39,28)
               (Valid
                ;; def=PulseCore.HoareStateMonad.fst(37,57-37,69); use=PulseCore.HoareStateMonad.fst(39,26-39,28)
                (ApplyTT (ApplyTT @x5 @x10) @x11)))
              :qid @query.2)))
           ;; def=PulseCore.HoareStateMonad.fsti(28,9-28,15); use=PulseCore.HoareStateMonad.fst(39,26-39,28)
           (or
            label_1
            ;; def=PulseCore.HoareStateMonad.fsti(28,9-28,15); use=PulseCore.HoareStateMonad.fst(39,26-39,28)
            (Valid
             ;; def=PulseCore.HoareStateMonad.fsti(28,9-28,15); use=PulseCore.HoareStateMonad.fst(39,26-39,28)
             (ApplyTT @x3 @x9))))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.HoareStateMonad.fst(39,11-39,38)
          (forall ((@x10 Term))
           (! (implies
             (and
              (HasType @x10 (Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06 a s @x3 @x1 @x0 @x4 @x5))
              ;; def=PulseCore.HoareStateMonad.fsti(28,2-28,4); use=PulseCore.HoareStateMonad.fst(39,11-39,38)
              (= @x9 @x10))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.HoareStateMonad.fst(39,11-39,38)
             (forall ((@x11 Term))
              (! (implies
                (and
                 (HasType @x11 (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 a s @x4 @x9 @x1 @x0))
                 ;; def=PulseCore.HoareStateMonad.fst(39,16-39,28); use=PulseCore.HoareStateMonad.fst(39,16-39,28)
                 (= (ApplyTT @x7 @x9) @x11))
                ;; def=Prims.fst(381,28-381,49); use=PulseCore.HoareStateMonad.fst(39,11-39,38)
                (forall ((@x12 Term))
                 (! (implies
                   (HasType @x12 @x1)
                   ;; def=Prims.fst(381,28-381,49); use=PulseCore.HoareStateMonad.fst(39,11-39,38)
                   (forall ((@x13 Term))
                    (! (implies
                      (and
                       (HasType @x13 @x0)
                       ;; def=PulseCore.HoareStateMonad.fst(39,16-39,21); use=PulseCore.HoareStateMonad.fst(39,16-39,21)
                       (= @x11 (FStar.Pervasives.Native.Mktuple2 a s @x1 @x0 @x12 @x13)))
                      ;; def=Prims.fst(427,77-427,89); use=PulseCore.HoareStateMonad.fst(39,11-39,38)
                      (and
                       ;; def=PulseCore.HoareStateMonad.fsti(28,9-28,15); use=PulseCore.HoareStateMonad.fst(39,36-39,38)
                       (or
                        label_2
                        ;; def=PulseCore.HoareStateMonad.fsti(28,9-28,15); use=PulseCore.HoareStateMonad.fst(39,36-39,38)
                        (Valid
                         ;; def=PulseCore.HoareStateMonad.fsti(28,9-28,15); use=PulseCore.HoareStateMonad.fst(39,36-39,38)
                         (ApplyTT (ApplyTT @x5 @x12) @x13)))
                       ;; def=Prims.fst(419,66-419,102); use=PulseCore.HoareStateMonad.fst(39,11-39,38)
                       (forall ((@x14 Term))
                        (! (implies
                          (and
                           (HasType @x14 @x0)
                           ;; def=PulseCore.HoareStateMonad.fsti(28,2-28,4); use=PulseCore.HoareStateMonad.fst(39,11-39,38)
                           (= @x13 @x14))
                          ;; def=Prims.fst(419,66-419,102); use=PulseCore.HoareStateMonad.fst(39,11-39,38)
                          (forall ((@x15 Term))
                           (! (implies
                             (and
                              (HasType
                               @x15
                               (Tm_refine_d957acbcc694daf6547dd7cd5fb10fe8 b s @x6 @x12 @x13 @x2 @x0))
                              ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.HoareStateMonad.fst(39,11-39,38)
                              (= (ApplyTT (ApplyTT @x8 @x12) @x13) @x15)
                              ;; def=PulseCore.HoareStateMonad.fsti(31,12-31,33); use=PulseCore.HoareStateMonad.fst(39,32-39,38)
                              (Valid
                               ;; def=PulseCore.HoareStateMonad.fsti(31,12-31,33); use=PulseCore.HoareStateMonad.fst(39,32-39,38)
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT (ApplyTT @x6 @x12) @x13)
                                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                                  b
                                  s
                                  @x2
                                  @x0
                                  (ApplyTT (ApplyTT @x8 @x12) @x13)))
                                (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                                 b
                                 s
                                 @x2
                                 @x0
                                 (ApplyTT (ApplyTT @x8 @x12) @x13)))))
                             ;; def=PulseCore.HoareStateMonad.fst(38,18-38,95); use=PulseCore.HoareStateMonad.fst(39,32-39,38)
                             (and
                              ;; def=PulseCore.HoareStateMonad.fst(38,18-38,26); use=PulseCore.HoareStateMonad.fst(39,32-39,38)
                              (or
                               label_3
                               ;; def=PulseCore.HoareStateMonad.fst(38,18-38,26); use=PulseCore.HoareStateMonad.fst(39,32-39,38)
                               (Valid
                                ;; def=PulseCore.HoareStateMonad.fst(38,18-38,26); use=PulseCore.HoareStateMonad.fst(39,32-39,38)
                                (ApplyTT @x3 @x9)))
                              ;; def=PulseCore.HoareStateMonad.fst(38,30-38,95); use=PulseCore.HoareStateMonad.fst(39,32-39,38)
                              (or
                               label_4
                               ;; def=PulseCore.HoareStateMonad.fst(38,30-38,95); use=PulseCore.HoareStateMonad.fst(39,32-39,38)
                               (exists ((@x16 Term) (@x17 Term))
                                (! (and
                                  (HasType @x16 @x1)
                                  (HasType @x17 @x0)
                                  ;; def=PulseCore.HoareStateMonad.fst(38,44-38,57); use=PulseCore.HoareStateMonad.fst(39,32-39,38)
                                  (Valid
                                   ;; def=PulseCore.HoareStateMonad.fst(38,44-38,57); use=PulseCore.HoareStateMonad.fst(39,32-39,38)
                                   (ApplyTT (ApplyTT (ApplyTT @x4 @x9) @x16) @x17))
                                  ;; def=PulseCore.HoareStateMonad.fst(38,61-38,73); use=PulseCore.HoareStateMonad.fst(39,32-39,38)
                                  (Valid
                                   ;; def=PulseCore.HoareStateMonad.fst(38,61-38,73); use=PulseCore.HoareStateMonad.fst(39,32-39,38)
                                   (ApplyTT (ApplyTT @x5 @x16) @x17))
                                  ;; def=PulseCore.HoareStateMonad.fst(38,77-38,94); use=PulseCore.HoareStateMonad.fst(39,32-39,38)
                                  (Valid
                                   ;; def=PulseCore.HoareStateMonad.fst(38,77-38,94); use=PulseCore.HoareStateMonad.fst(39,32-39,38)
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT (ApplyTT @x6 @x16) @x17)
                                     (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                                      b
                                      s
                                      @x2
                                      @x0
                                      (ApplyTT (ApplyTT @x8 @x12) @x13)))
                                    (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                                     b
                                     s
                                     @x2
                                     @x0
                                     (ApplyTT (ApplyTT @x8 @x12) @x13)))))
                                 :qid @query.9)))))
                            :qid @query.8)))
                         :qid @query.7))))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.HoareStateMonad.bind, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
(push) ;; push{1
; universe local constant
(declare-fun s () Universe)
; universe local constant
(declare-fun a () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)







(declare-fun
 Tm_abs_1babc226b00576705e203d3d573e094c
 (Universe Term Term Universe Term Term Term)
 Term)
; typing_Tm_abs_1babc226b00576705e203d3d573e094c
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fst(54,11-54,14); use=PulseCore.HoareStateMonad.fst(54,11-54,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_1babc226b00576705e203d3d573e094c @u0 @x1 @x2 @u3 @x4 @x5 @x6)
     (Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 @u0 @x1 @x2 @u3 @x4 @x5))
    :pattern ((Tm_abs_1babc226b00576705e203d3d573e094c @u0 @x1 @x2 @u3 @x4 @x5 @x6))
    :qid typing_Tm_abs_1babc226b00576705e203d3d573e094c))
  :named typing_Tm_abs_1babc226b00576705e203d3d573e094c))
; interpretation_Tm_abs_1babc226b00576705e203d3d573e094c
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fst(54,11-54,14); use=PulseCore.HoareStateMonad.fst(54,11-54,14)
  (forall
    ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_1babc226b00576705e203d3d573e094c @u1 @x2 @x3 @u4 @x5 @x6 @x7) @x0)
     (ApplyTT @x7 @x0))
    :pattern ((ApplyTT (Tm_abs_1babc226b00576705e203d3d573e094c @u1 @x2 @x3 @u4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_1babc226b00576705e203d3d573e094c))
  :named interpretation_Tm_abs_1babc226b00576705e203d3d573e094c))





; Encoding query formula : forall (s: Type)
;   (a: Type)
;   (req_f: PulseCore.HoareStateMonad.req_t s)
;   (ens_f: PulseCore.HoareStateMonad.ens_t s a)
;   (req_g: PulseCore.HoareStateMonad.req_t s)
;   (ens_g: PulseCore.HoareStateMonad.ens_t s a)
;   (f: PulseCore.HoareStateMonad.st a req_f ens_f).
;   (forall (p: Prims.pure_post (PulseCore.HoareStateMonad.st a req_g ens_g)).
;       (forall (s: s). req_g s ==> req_f s) /\
;       (forall (s0: s) (x: a) (s1: s). req_g s0 /\ ens_f s0 x s1 ==> ens_g s0 x s1) /\
;       (forall (pure_result: PulseCore.HoareStateMonad.st a req_g ens_g). p pure_result) ==>
;       (forall (s: s0: s{req_g s0}).
;           (* - Could not prove post-condition *)
;           (req_g s ==> req_f s) /\
;           (forall (any_result: s0: s{req_g s0}).
;               s == any_result ==>
;               (forall (any_result: res: (a & s){ens_f s res._1 res._2}).
;                   f s == any_result ==> ens_f s (f s)._1 (f s)._2 ==> ens_g s (f s)._1 (f s)._2))) /\
;       (forall (any_result: PulseCore.HoareStateMonad.st a req_g ens_g).
;           any_result == (fun s -> f s) ==>
;           (forall (return_val: PulseCore.HoareStateMonad.st a req_g ens_g).
;               return_val == any_result ==> p return_val))) /\
;   (forall (p: Prims.pure_post (PulseCore.HoareStateMonad.st a req_g ens_g)).
;       (forall (s: s). req_g s ==> req_f s) /\
;       (forall (s0: s) (x: a) (s1: s). req_g s0 /\ ens_f s0 x s1 ==> ens_g s0 x s1) /\
;       (forall (pure_result: PulseCore.HoareStateMonad.st a req_g ens_g). p pure_result) ==>
;       (forall (s: s). req_g s ==> req_f s) /\
;       (forall (s0: s) (x: a) (s1: s). req_g s0 /\ ens_f s0 x s1 ==> ens_g s0 x s1) /\
;       (forall (pure_result: PulseCore.HoareStateMonad.st a req_g ens_g).
;           pure_result == (fun s -> f s) ==>
;           (forall (return_val: PulseCore.HoareStateMonad.st a req_g ens_g).
;               return_val == pure_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let weaken’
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
       (HasType @x0 (Tm_type s))
       (HasType @x1 (Tm_type a))
       (HasType @x2 (PulseCore.HoareStateMonad.req_t s @x0))
       (HasType @x3 (PulseCore.HoareStateMonad.ens_t s a @x0 @x1))
       (HasType @x4 (PulseCore.HoareStateMonad.req_t s @x0))
       (HasType @x5 (PulseCore.HoareStateMonad.ens_t s a @x0 @x1))
       (HasType @x6 (PulseCore.HoareStateMonad.st s a @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType
            @x7
            (Prims.pure_post (U_max a s) (PulseCore.HoareStateMonad.st s a @x0 @x1 @x4 @x5)))
           ;; def=PulseCore.HoareStateMonad.fst(51,8-51,39); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 @x0)
               ;; def=PulseCore.HoareStateMonad.fst(51,19-51,26); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (Valid
                ;; def=PulseCore.HoareStateMonad.fst(51,19-51,26); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
                (ApplyTT @x4 @x8)))
              ;; def=PulseCore.HoareStateMonad.fst(51,31-51,38); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
              (Valid
               ;; def=PulseCore.HoareStateMonad.fst(51,31-51,38); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (ApplyTT @x2 @x8)))
             :qid @query.2))
           ;; def=PulseCore.HoareStateMonad.fst(52,8-52,71); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
           (forall ((@x8 Term) (@x9 Term) (@x10 Term))
            (! (implies
              (and
               (HasType @x8 @x0)
               (HasType @x9 @x1)
               (HasType @x10 @x0)
               ;; def=PulseCore.HoareStateMonad.fst(52,26-52,34); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (Valid
                ;; def=PulseCore.HoareStateMonad.fst(52,26-52,34); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
                (ApplyTT @x4 @x8))
               ;; def=PulseCore.HoareStateMonad.fst(52,38-52,51); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (Valid
                ;; def=PulseCore.HoareStateMonad.fst(52,38-52,51); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
                (ApplyTT (ApplyTT (ApplyTT @x3 @x8) @x9) @x10)))
              ;; def=PulseCore.HoareStateMonad.fst(52,57-52,70); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
              (Valid
               ;; def=PulseCore.HoareStateMonad.fst(52,57-52,70); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (ApplyTT (ApplyTT (ApplyTT @x5 @x8) @x9) @x10)))
             :qid @query.3))
           ;; def=Prims.fst(409,36-409,97); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
           (forall ((@x8 Term))
            (! (implies
              (or label_1 (HasType @x8 (PulseCore.HoareStateMonad.st s a @x0 @x1 @x4 @x5)))
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (ApplyTT @x7 @x8)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
                (ApplyTT @x7 @x8)))
             :qid @query.4)))
          ;; def=Prims.fst(427,77-427,89); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
          (and
           ;; def=PulseCore.HoareStateMonad.fst(54,2-54,14); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
           (forall ((@x8 Term))
            (! (implies
              (HasType @x8 (Tm_refine_1817f777d5994383ef13cd5575240364 s @x4 @x0))
              ;; def=Prims.fst(427,77-427,89); use=PulseCore.HoareStateMonad.fst(54,11-54,14)
              (and
               (implies
                ;; def=PulseCore.HoareStateMonad.fsti(28,9-28,15); use=PulseCore.HoareStateMonad.fst(54,13-54,14)
                (Valid
                 ;; def=PulseCore.HoareStateMonad.fsti(28,9-28,15); use=PulseCore.HoareStateMonad.fst(54,13-54,14)
                 (ApplyTT @x4 @x8))
                ;; def=PulseCore.HoareStateMonad.fsti(28,9-28,15); use=PulseCore.HoareStateMonad.fst(54,13-54,14)
                (or
                 label_2
                 ;; def=PulseCore.HoareStateMonad.fsti(28,9-28,15); use=PulseCore.HoareStateMonad.fst(54,13-54,14)
                 (Valid
                  ;; def=PulseCore.HoareStateMonad.fsti(28,9-28,15); use=PulseCore.HoareStateMonad.fst(54,13-54,14)
                  (ApplyTT @x2 @x8))))
               ;; def=Prims.fst(419,66-419,102); use=PulseCore.HoareStateMonad.fst(54,11-54,14)
               (forall ((@x9 Term))
                (! (implies
                  (and
                   (HasType @x9 (Tm_refine_1817f777d5994383ef13cd5575240364 s @x4 @x0))
                   ;; def=PulseCore.HoareStateMonad.fsti(28,2-28,4); use=PulseCore.HoareStateMonad.fst(54,11-54,14)
                   (= @x8 @x9))
                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.HoareStateMonad.fst(54,11-54,14)
                  (forall ((@x10 Term))
                   (! (implies
                     (and
                      (HasType @x10 (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 a s @x3 @x8 @x1 @x0))
                      ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.HoareStateMonad.fst(54,11-54,14)
                      (= (ApplyTT @x6 @x8) @x10)
                      ;; def=PulseCore.HoareStateMonad.fsti(31,12-31,33); use=PulseCore.HoareStateMonad.fst(54,11-54,14)
                      (Valid
                       ;; def=PulseCore.HoareStateMonad.fsti(31,12-31,33); use=PulseCore.HoareStateMonad.fst(54,11-54,14)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT @x3 @x8)
                         (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                          a
                          s
                          @x1
                          @x0
                          (ApplyTT @x6 @x8)))
                        (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                         a
                         s
                         @x1
                         @x0
                         (ApplyTT @x6 @x8)))))
                     ;; def=PulseCore.HoareStateMonad.fsti(31,12-31,33); use=PulseCore.HoareStateMonad.fst(54,11-54,14)
                     (or
                      label_3
                      ;; def=PulseCore.HoareStateMonad.fsti(31,12-31,33); use=PulseCore.HoareStateMonad.fst(54,11-54,14)
                      (Valid
                       ;; def=PulseCore.HoareStateMonad.fsti(31,12-31,33); use=PulseCore.HoareStateMonad.fst(54,11-54,14)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT @x5 @x8)
                         (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                          a
                          s
                          @x1
                          @x0
                          (ApplyTT @x6 @x8)))
                        (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                         a
                         s
                         @x1
                         @x0
                         (ApplyTT @x6 @x8))))))
                    :qid @query.7)))
                 :qid @query.6))))
             :qid @query.5))
           ;; def=Prims.fst(419,66-419,102); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 (PulseCore.HoareStateMonad.st s a @x0 @x1 @x4 @x5))
               ;; def=PulseCore.HoareStateMonad.fst(49,11-54,14); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (= @x8 (Tm_abs_1babc226b00576705e203d3d573e094c s @x4 @x0 a @x5 @x1 @x6)))
              ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
              (forall ((@x9 Term))
               (! (implies
                 (and
                  (HasType @x9 (PulseCore.HoareStateMonad.st s a @x0 @x1 @x4 @x5))
                  ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                  (= @x9 @x8))
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (Valid
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (ApplyTT @x7 @x9)))
                :qid @query.9)))
             :qid @query.8))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType
            @x7
            (Prims.pure_post (U_max a s) (PulseCore.HoareStateMonad.st s a @x0 @x1 @x4 @x5)))
           ;; def=PulseCore.HoareStateMonad.fsti(64,8-64,39); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 @x0)
               ;; def=PulseCore.HoareStateMonad.fsti(64,19-64,26); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (Valid
                ;; def=PulseCore.HoareStateMonad.fsti(64,19-64,26); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
                (ApplyTT @x4 @x8)))
              ;; def=PulseCore.HoareStateMonad.fsti(64,31-64,38); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
              (Valid
               ;; def=PulseCore.HoareStateMonad.fsti(64,31-64,38); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (ApplyTT @x2 @x8)))
             :qid @query.11))
           ;; def=PulseCore.HoareStateMonad.fsti(65,8-65,71); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
           (forall ((@x8 Term) (@x9 Term) (@x10 Term))
            (! (implies
              (and
               (HasType @x8 @x0)
               (HasType @x9 @x1)
               (HasType @x10 @x0)
               ;; def=PulseCore.HoareStateMonad.fsti(65,26-65,34); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (Valid
                ;; def=PulseCore.HoareStateMonad.fsti(65,26-65,34); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
                (ApplyTT @x4 @x8))
               ;; def=PulseCore.HoareStateMonad.fsti(65,38-65,51); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (Valid
                ;; def=PulseCore.HoareStateMonad.fsti(65,38-65,51); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
                (ApplyTT (ApplyTT (ApplyTT @x3 @x8) @x9) @x10)))
              ;; def=PulseCore.HoareStateMonad.fsti(65,57-65,70); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
              (Valid
               ;; def=PulseCore.HoareStateMonad.fsti(65,57-65,70); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (ApplyTT (ApplyTT (ApplyTT @x5 @x8) @x9) @x10)))
             :qid @query.12))
           ;; def=Prims.fst(409,36-409,97); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
           (forall ((@x8 Term))
            (! (implies
              (or label_4 (HasType @x8 (PulseCore.HoareStateMonad.st s a @x0 @x1 @x4 @x5)))
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (ApplyTT @x7 @x8)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
                (ApplyTT @x7 @x8)))
             :qid @query.13)))
          ;; def=Prims.fst(409,29-409,97); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
          (and
           ;; def=PulseCore.HoareStateMonad.fst(51,8-51,39); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 @x0)
               ;; def=PulseCore.HoareStateMonad.fst(51,19-51,26); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (Valid
                ;; def=PulseCore.HoareStateMonad.fst(51,19-51,26); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
                (ApplyTT @x4 @x8)))
              ;; def=PulseCore.HoareStateMonad.fst(51,31-51,38); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
              (or
               label_5
               ;; def=PulseCore.HoareStateMonad.fst(51,31-51,38); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (Valid
                ;; def=PulseCore.HoareStateMonad.fst(51,31-51,38); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
                (ApplyTT @x2 @x8))))
             :qid @query.14))
           ;; def=PulseCore.HoareStateMonad.fst(52,8-52,71); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
           (forall ((@x8 Term) (@x9 Term) (@x10 Term))
            (! (implies
              (and
               (HasType @x8 @x0)
               (HasType @x9 @x1)
               (HasType @x10 @x0)
               ;; def=PulseCore.HoareStateMonad.fst(52,26-52,34); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (Valid
                ;; def=PulseCore.HoareStateMonad.fst(52,26-52,34); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
                (ApplyTT @x4 @x8))
               ;; def=PulseCore.HoareStateMonad.fst(52,38-52,51); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (Valid
                ;; def=PulseCore.HoareStateMonad.fst(52,38-52,51); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
                (ApplyTT (ApplyTT (ApplyTT @x3 @x8) @x9) @x10)))
              ;; def=PulseCore.HoareStateMonad.fst(52,57-52,70); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
              (or
               label_6
               ;; def=PulseCore.HoareStateMonad.fst(52,57-52,70); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (Valid
                ;; def=PulseCore.HoareStateMonad.fst(52,57-52,70); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
                (ApplyTT (ApplyTT (ApplyTT @x5 @x8) @x9) @x10))))
             :qid @query.15))
           ;; def=Prims.fst(409,36-409,97); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 (PulseCore.HoareStateMonad.st s a @x0 @x1 @x4 @x5))
               ;; def=PulseCore.HoareStateMonad.fst(54,2-54,14); use=PulseCore.HoareStateMonad.fst(54,2-54,14)
               (= @x8 (Tm_abs_1babc226b00576705e203d3d573e094c s @x4 @x0 a @x5 @x1 @x6)))
              ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
              (forall ((@x9 Term))
               (! (implies
                 (and
                  (HasType @x9 (PulseCore.HoareStateMonad.st s a @x0 @x1 @x4 @x5))
                  ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                  (= @x9 @x8))
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (Valid
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (ApplyTT @x7 @x9)))
                :qid @query.17)))
             :qid @query.16))))
         :qid @query.10))))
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

; QUERY ID: (PulseCore.HoareStateMonad.weaken, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; free var typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named typing_Prims.eqtype))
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
(declare-fun s () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (s: Type) (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (s: s). (* - Could not prove post-condition *) s == (s, s)._2 /\ (s, s)._1 == s
; Context: While encoding a query
; While typechecking the top-level declaration ‘let get’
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
      (and (HasType @x0 (Tm_type s)) (HasType @x1 Prims.unit))
      ;; def=PulseCore.HoareStateMonad.fst(58,2-58,15); use=PulseCore.HoareStateMonad.fst(58,2-58,15)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 @x0)
         ;; def=PulseCore.HoareStateMonad.fst(57,39-57,58); use=PulseCore.HoareStateMonad.fst(58,11-58,12)
         (and
          ;; def=PulseCore.HoareStateMonad.fst(57,39-57,47); use=PulseCore.HoareStateMonad.fst(58,11-58,12)
          (or
           label_1
           ;; def=PulseCore.HoareStateMonad.fst(57,39-57,47); use=PulseCore.HoareStateMonad.fst(58,11-58,12)
           (=
            @x2
            (FStar.Pervasives.Native.__proj__Mktuple2__item___2
             s
             s
             @x0
             @x0
             (FStar.Pervasives.Native.Mktuple2 s s @x0 @x0 @x2 @x2))))
          ;; def=PulseCore.HoareStateMonad.fst(57,51-57,58); use=PulseCore.HoareStateMonad.fst(58,11-58,12)
          (or
           label_2
           ;; def=PulseCore.HoareStateMonad.fst(57,51-57,58); use=PulseCore.HoareStateMonad.fst(58,11-58,12)
           (=
            (FStar.Pervasives.Native.__proj__Mktuple2__item___1
             s
             s
             @x0
             @x0
             (FStar.Pervasives.Native.Mktuple2 s s @x0 @x0 @x2 @x2))
            @x2))))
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

; QUERY ID: (PulseCore.HoareStateMonad.get, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun s () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (s: Type) (v: s).
;   (* - Could not prove post-condition *)
;   forall (_: s). (* - Could not prove post-condition *) v == ((), v)._2
; Context: While encoding a query
; While typechecking the top-level declaration ‘let put’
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
      (and (HasType @x0 (Tm_type s)) (HasType @x1 @x0))
      ;; def=PulseCore.HoareStateMonad.fst(62,2-62,16); use=PulseCore.HoareStateMonad.fst(62,2-62,16)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 @x0)
         ;; def=PulseCore.HoareStateMonad.fst(61,43-61,50); use=PulseCore.HoareStateMonad.fst(62,11-62,13)
         (or
          label_1
          ;; def=PulseCore.HoareStateMonad.fst(61,43-61,50); use=PulseCore.HoareStateMonad.fst(62,11-62,13)
          (=
           @x1
           (FStar.Pervasives.Native.__proj__Mktuple2__item___2
            U_zero
            s
            Prims.unit
            @x0
            (FStar.Pervasives.Native.Mktuple2 U_zero s Prims.unit @x0 Tm_unit @x1)))))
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

; QUERY ID: (PulseCore.HoareStateMonad.put, 1)
; STATUS: unsat
