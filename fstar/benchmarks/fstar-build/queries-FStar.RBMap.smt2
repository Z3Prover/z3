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

(push) ;; push{1
(push) ;; push{2
; Constructor
(declare-fun
 FStar.Pervasives.Native.Mktuple5
 (Universe Universe Universe Universe Universe Term Term Term Term Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@3 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@4 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_4 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_5 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_c (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_d (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_e (Term) Term)
; Constructor
(declare-fun
 FStar.Pervasives.Native.tuple5
 (Universe Universe Universe Universe Universe Term Term Term Term Term)
 Term)
; token
(declare-fun FStar.Pervasives.Native.tuple5@tok (Universe Universe Universe Universe Universe) Term)
; Constructor
(declare-fun FStar.RBMap.B () Term)
; data constructor proxy: FStar.RBMap.B
(declare-fun FStar.RBMap.B@tok () Term)
; Constructor
(declare-fun FStar.RBMap.L (Term Term) Term)
; Projector
(declare-fun FStar.RBMap.L_@a (Term) Term)
; Projector
(declare-fun FStar.RBMap.L_@b (Term) Term)
; Constructor
(declare-fun FStar.RBMap.N (Term Term Term) Term)
; Projector
(declare-fun FStar.RBMap.N_@_0 (Term) Term)
; Projector
(declare-fun FStar.RBMap.N_@a (Term) Term)
; Projector
(declare-fun FStar.RBMap.N_@b (Term) Term)
; Constructor
(declare-fun FStar.RBMap.R () Term)
; data constructor proxy: FStar.RBMap.R
(declare-fun FStar.RBMap.R@tok () Term)
; Constructor
(declare-fun FStar.RBMap.color () Term)
; Constructor
(declare-fun FStar.RBMap.t (Term Term) Term)
; token
(declare-fun FStar.RBMap.t@tok () Term)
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
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple5 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 193)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple5
    (FStar.Pervasives.Native.Mktuple5_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@2 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@3 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@4 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_c __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_d __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_e __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_2 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_3 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_4 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_5 __@x0)))))
; Discriminator definition
(define-fun is-FStar.RBMap.B ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 130) (= __@x0 FStar.RBMap.B)))
; Discriminator definition
(define-fun is-FStar.RBMap.L ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 158)
  (= __@x0 (FStar.RBMap.L (FStar.RBMap.L_@a __@x0) (FStar.RBMap.L_@b __@x0)))))
; Discriminator definition
(define-fun is-FStar.RBMap.N ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 163)
  (=
   __@x0
   (FStar.RBMap.N (FStar.RBMap.N_@a __@x0) (FStar.RBMap.N_@b __@x0) (FStar.RBMap.N_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.RBMap.R ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 128) (= __@x0 FStar.RBMap.R)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
; Assumption: FStar.Pervasives.Native.tuple5__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
     (! (implies
       (and
        (HasType @x5 (Tm_type @u0))
        (HasType @x6 (Tm_type @u1))
        (HasType @x7 (Tm_type @u2))
        (HasType @x8 (Tm_type @u3))
        (HasType @x9 (Tm_type @u4))
        (Valid (Prims.hasEq @u0 @x5))
        (Valid (Prims.hasEq @u1 @x6))
        (Valid (Prims.hasEq @u2 @x7))
        (Valid (Prims.hasEq @u3 @x8))
        (Valid (Prims.hasEq @u4 @x9)))
       (Valid
        (Prims.hasEq
         (U_max (U_max (U_max (U_max @u0 @u4) @u3) @u2) @u1)
         (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))))
      :pattern
       ((Prims.hasEq
         (U_max (U_max (U_max (U_max @u0 @u4) @u3) @u2) @u1)
         (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)))
      :qid assumption_FStar.Pervasives.Native.tuple5__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.tuple5__uu___haseq))
  :named assumption_FStar.Pervasives.Native.tuple5__uu___haseq))
; Assumption: FStar.RBMap.color__uu___haseq
;;; Fact-ids: Name FStar.RBMap.color__uu___haseq; Namespace FStar.RBMap
(assert
 (! (Valid (Prims.hasEq U_zero FStar.RBMap.color)) :named assumption_FStar.RBMap.color__uu___haseq))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     193
     (Term_constr_id
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14)))
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple5))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple5))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (=
     186
     (Term_constr_id (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)))
    :pattern ((FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple5))
  :named constructor_distinct_FStar.Pervasives.Native.tuple5))
; Constructor distinct
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! (= 130 (Term_constr_id FStar.RBMap.B)) :named constructor_distinct_FStar.RBMap.B))
; Constructor distinct
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(27,4-27,5); use=FStar.RBMap.fst(27,4-27,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 158 (Term_constr_id (FStar.RBMap.L @x0 @x1)))
    :pattern ((FStar.RBMap.L @x0 @x1))
    :qid constructor_distinct_FStar.RBMap.L))
  :named constructor_distinct_FStar.RBMap.L))
; Constructor distinct
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 163 (Term_constr_id (FStar.RBMap.N @x0 @x1 @x2)))
    :pattern ((FStar.RBMap.N @x0 @x1 @x2))
    :qid constructor_distinct_FStar.RBMap.N))
  :named constructor_distinct_FStar.RBMap.N))
; Constructor distinct
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! (= 128 (Term_constr_id FStar.RBMap.R)) :named constructor_distinct_FStar.RBMap.R))
; Constructor distinct
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! (= 122 (Term_constr_id FStar.RBMap.color)) :named constructor_distinct_FStar.RBMap.color))
; Constructor distinct
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(26,5-26,6); use=FStar.RBMap.fst(26,5-26,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 151 (Term_constr_id (FStar.RBMap.t @x0 @x1)))
    :pattern ((FStar.RBMap.t @x0 @x1))
    :qid constructor_distinct_FStar.RBMap.t))
  :named constructor_distinct_FStar.RBMap.t))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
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
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple5
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15)
      (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x16 @x17 @x18 @x19 @x20))
     (and
      (HasTypeFuel @u0 @x16 (Tm_type @u1))
      (HasTypeFuel @u0 @x17 (Tm_type @u2))
      (HasTypeFuel @u0 @x18 (Tm_type @u3))
      (HasTypeFuel @u0 @x19 (Tm_type @u4))
      (HasTypeFuel @u0 @x20 (Tm_type @u5))
      (HasTypeFuel @u0 @x11 @x16)
      (HasTypeFuel @u0 @x12 @x17)
      (HasTypeFuel @u0 @x13 @x18)
      (HasTypeFuel @u0 @x14 @x19)
      (HasTypeFuel @u0 @x15 @x20)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple5
        @u1
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15)
       (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x16 @x17 @x18 @x19 @x20)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple5))
  :named data_elim_FStar.Pervasives.Native.Mktuple5))
; data constructor typing elim
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(27,4-27,5); use=FStar.RBMap.fst(27,4-27,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.RBMap.L @x1 @x2) (FStar.RBMap.t @x3 @x4))
     (and (HasTypeFuel @u0 @x3 (Tm_type U_zero)) (HasTypeFuel @u0 @x4 (Tm_type U_zero))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.RBMap.L @x1 @x2) (FStar.RBMap.t @x3 @x4)))
    :qid data_elim_FStar.RBMap.L))
  :named data_elim_FStar.RBMap.L))
; data constructor typing elim
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.RBMap.N @x1 @x2 @x3) (FStar.RBMap.t @x4 @x5))
     (and
      (HasTypeFuel @u0 @x4 (Tm_type U_zero))
      (HasTypeFuel @u0 @x5 (Tm_type U_zero))
      (HasTypeFuel
       @u0
       @x3
       (FStar.Pervasives.Native.tuple5
        U_zero
        U_zero
        U_zero
        U_zero
        U_zero
        FStar.RBMap.color
        (FStar.RBMap.t @x4 @x5)
        @x4
        @x5
        (FStar.RBMap.t @x4 @x5)))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.RBMap.N @x1 @x2 @x3) (FStar.RBMap.t @x4 @x5)))
    :qid data_elim_FStar.RBMap.N))
  :named data_elim_FStar.RBMap.N))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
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
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x8 (Tm_type @u3))
      (HasTypeFuel @u0 @x9 (Tm_type @u4))
      (HasTypeFuel @u0 @x10 (Tm_type @u5))
      (HasTypeFuel @u0 @x11 @x6)
      (HasTypeFuel @u0 @x12 @x7)
      (HasTypeFuel @u0 @x13 @x8)
      (HasTypeFuel @u0 @x14 @x9)
      (HasTypeFuel @u0 @x15 @x10))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple5
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15)
      (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple5
        @u1
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15)
       (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple5@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple5@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(24,19-24,20); use=FStar.RBMap.fst(24,19-24,20)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.RBMap.B FStar.RBMap.color)
    :pattern ((HasTypeFuel @u0 FStar.RBMap.B FStar.RBMap.color))
    :qid data_typing_intro_FStar.RBMap.B@tok))
  :named data_typing_intro_FStar.RBMap.B@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(27,4-27,5); use=FStar.RBMap.fst(27,4-27,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x1 (Tm_type U_zero)) (HasTypeFuel @u0 @x2 (Tm_type U_zero)))
     (HasTypeFuel @u0 (FStar.RBMap.L @x1 @x2) (FStar.RBMap.t @x1 @x2)))
    :pattern ((HasTypeFuel @u0 (FStar.RBMap.L @x1 @x2) (FStar.RBMap.t @x1 @x2)))
    :qid data_typing_intro_FStar.RBMap.L@tok))
  :named data_typing_intro_FStar.RBMap.L@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      (HasTypeFuel @u0 @x2 (Tm_type U_zero))
      (HasTypeFuel
       @u0
       @x3
       (FStar.Pervasives.Native.tuple5
        U_zero
        U_zero
        U_zero
        U_zero
        U_zero
        FStar.RBMap.color
        (FStar.RBMap.t @x1 @x2)
        @x1
        @x2
        (FStar.RBMap.t @x1 @x2))))
     (HasTypeFuel @u0 (FStar.RBMap.N @x1 @x2 @x3) (FStar.RBMap.t @x1 @x2)))
    :pattern ((HasTypeFuel @u0 (FStar.RBMap.N @x1 @x2 @x3) (FStar.RBMap.t @x1 @x2)))
    :qid data_typing_intro_FStar.RBMap.N@tok))
  :named data_typing_intro_FStar.RBMap.N@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(24,15-24,16); use=FStar.RBMap.fst(24,15-24,16)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.RBMap.R FStar.RBMap.color)
    :pattern ((HasTypeFuel @u0 FStar.RBMap.R FStar.RBMap.color))
    :qid data_typing_intro_FStar.RBMap.R@tok))
  :named data_typing_intro_FStar.RBMap.R@tok))
; equality for proxy
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! (= FStar.RBMap.B@tok FStar.RBMap.B) :named equality_tok_FStar.RBMap.B@tok))
; equality for proxy
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! (= FStar.RBMap.R@tok FStar.RBMap.R) :named equality_tok_FStar.RBMap.R@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (= 187 (Term_constr_id (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4)))
    :pattern ((FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4))
    :qid fresh_token_FStar.Pervasives.Native.tuple5@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple5@tok))
; fresh token
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! (= 152 (Term_constr_id FStar.RBMap.t@tok)) :named fresh_token_FStar.RBMap.t@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple5 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11))
     (and
      (is-FStar.Pervasives.Native.Mktuple5 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple5_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple5_@1 @x1))
      (= @u4 (FStar.Pervasives.Native.Mktuple5_@2 @x1))
      (= @u5 (FStar.Pervasives.Native.Mktuple5_@3 @x1))
      (= @u6 (FStar.Pervasives.Native.Mktuple5_@4 @x1))
      (= @x7 (FStar.Pervasives.Native.Mktuple5_@_a @x1))
      (= @x8 (FStar.Pervasives.Native.Mktuple5_@_b @x1))
      (= @x9 (FStar.Pervasives.Native.Mktuple5_@_c @x1))
      (= @x10 (FStar.Pervasives.Native.Mktuple5_@_d @x1))
      (= @x11 (FStar.Pervasives.Native.Mktuple5_@_e @x1))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple5 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple5))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple5))
; inversion axiom
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(24,5-24,10); use=FStar.RBMap.fst(24,5-24,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.RBMap.color)
     (or (is-FStar.RBMap.R @x1) (is-FStar.RBMap.B @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.RBMap.color))
    :qid fuel_guarded_inversion_FStar.RBMap.color))
  :named fuel_guarded_inversion_FStar.RBMap.color))
; inversion axiom
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(26,5-26,6); use=FStar.RBMap.fst(26,5-26,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.RBMap.t @x2 @x3))
     (or
      (and (is-FStar.RBMap.L @x1) (= @x2 (FStar.RBMap.L_@a @x1)) (= @x3 (FStar.RBMap.L_@b @x1)))
      (and (is-FStar.RBMap.N @x1) (= @x2 (FStar.RBMap.N_@a @x1)) (= @x3 (FStar.RBMap.N_@b @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.RBMap.t @x2 @x3)))
    :qid fuel_guarded_inversion_FStar.RBMap.t))
  :named fuel_guarded_inversion_FStar.RBMap.t))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4))
     :pattern ((FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok))
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@x5 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok.1))
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@x5 Term)
      (@x6 Term))
    (! (IsTotFun
      (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6))
     :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok.2))
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term))
    (! (IsTotFun
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
       @x7))
     :pattern
      ((ApplyTT
        (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
        @x7))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok.3))
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term))
    (! (IsTotFun
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
        @x7)
       @x8))
     :pattern
      ((ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
         @x7)
        @x8))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok.4))
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term))
    (! (implies
      (and
       (HasType @x5 (Tm_type @u0))
       (HasType @x6 (Tm_type @u1))
       (HasType @x7 (Tm_type @u2))
       (HasType @x8 (Tm_type @u3))
       (HasType @x9 (Tm_type @u4)))
      (HasType
       (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type (U_max (U_max (U_max (U_max @u0 @u4) @u3) @u2) @u1))))
     :pattern ((FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok.5)))
  :named kinding_FStar.Pervasives.Native.tuple5@tok))
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! (HasType FStar.RBMap.color (Tm_type U_zero)) :named kinding_FStar.RBMap.color@tok))
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! (and
   (IsTotFun FStar.RBMap.t@tok)
   ;; def=FStar.RBMap.fst(26,5-26,6); use=FStar.RBMap.fst(26,5-26,6)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT FStar.RBMap.t@tok @x0))
     :pattern ((ApplyTT FStar.RBMap.t@tok @x0))
     :qid kinding_FStar.RBMap.t@tok))
   ;; def=FStar.RBMap.fst(26,5-26,6); use=FStar.RBMap.fst(26,5-26,6)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Tm_type U_zero)))
      (HasType (FStar.RBMap.t @x0 @x1) (Tm_type U_zero)))
     :pattern ((FStar.RBMap.t @x0 @x1))
     :qid kinding_FStar.RBMap.t@tok.1)))
  :named kinding_FStar.RBMap.t@tok))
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
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@0
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @u0)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@1
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @u1)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@2
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @u2)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@3
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @u3)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@4
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @u4)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@4))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@4))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_1
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x10)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_2
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x11)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_3
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x12)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_4
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x13)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_4))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_4))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_5
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x14)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_5))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_5))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_a
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x5)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_b
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x6)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_c
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x7)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_c))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_c))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_d
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x8)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_d))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_d))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_e
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x9)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_e))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_e))
; Projection inverse
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(27,4-27,5); use=FStar.RBMap.fst(27,4-27,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.RBMap.L_@a (FStar.RBMap.L @x0 @x1)) @x0)
    :pattern ((FStar.RBMap.L @x0 @x1))
    :qid projection_inverse_FStar.RBMap.L_@a))
  :named projection_inverse_FStar.RBMap.L_@a))
; Projection inverse
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(27,4-27,5); use=FStar.RBMap.fst(27,4-27,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.RBMap.L_@b (FStar.RBMap.L @x0 @x1)) @x1)
    :pattern ((FStar.RBMap.L @x0 @x1))
    :qid projection_inverse_FStar.RBMap.L_@b))
  :named projection_inverse_FStar.RBMap.L_@b))
; Projection inverse
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.RBMap.N_@_0 (FStar.RBMap.N @x0 @x1 @x2)) @x2)
    :pattern ((FStar.RBMap.N @x0 @x1 @x2))
    :qid projection_inverse_FStar.RBMap.N_@_0))
  :named projection_inverse_FStar.RBMap.N_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.RBMap.N_@a (FStar.RBMap.N @x0 @x1 @x2)) @x0)
    :pattern ((FStar.RBMap.N @x0 @x1 @x2))
    :qid projection_inverse_FStar.RBMap.N_@a))
  :named projection_inverse_FStar.RBMap.N_@a))
; Projection inverse
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.RBMap.N_@b (FStar.RBMap.N @x0 @x1 @x2)) @x1)
    :pattern ((FStar.RBMap.N @x0 @x1 @x2))
    :qid projection_inverse_FStar.RBMap.N_@b))
  :named projection_inverse_FStar.RBMap.N_@b))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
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
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple5
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15)
      (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x16 @x17 @x18 @x19 @x20))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x11
        (FStar.Pervasives.Native.Mktuple5
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x12
        (FStar.Pervasives.Native.Mktuple5
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x13
        (FStar.Pervasives.Native.Mktuple5
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x14
        (FStar.Pervasives.Native.Mktuple5
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x15
        (FStar.Pervasives.Native.Mktuple5
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple5
        @u1
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15)
       (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x16 @x17 @x18 @x19 @x20)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple5))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple5))
; subterm ordering
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.RBMap.N @x1 @x2 @x3) (FStar.RBMap.t @x4 @x5))
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x3 (FStar.RBMap.N @x1 @x2 @x3))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.RBMap.N @x1 @x2 @x3) (FStar.RBMap.t @x4 @x5)))
    :qid subterm_ordering_FStar.RBMap.N))
  :named subterm_ordering_FStar.RBMap.N))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (=
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
        @x7)
       @x8)
      @x9)
     (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
         @x7)
        @x8)
       @x9))
    :pattern ((FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
    :qid token_correspondence_FStar.Pervasives.Native.tuple5@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple5@tok))
; name-token correspondence
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(26,5-26,6); use=FStar.RBMap.fst(26,5-26,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT FStar.RBMap.t@tok @x0) @x1) (FStar.RBMap.t @x0 @x1))
    :pattern ((ApplyTT (ApplyTT FStar.RBMap.t@tok @x0) @x1))
    :pattern ((FStar.RBMap.t @x0 @x1))
    :qid token_correspondence_FStar.RBMap.t@tok))
  :named token_correspondence_FStar.RBMap.t@tok))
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
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! (HasType FStar.RBMap.B@tok FStar.RBMap.color) :named typing_tok_FStar.RBMap.B@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! (HasType FStar.RBMap.R@tok FStar.RBMap.color) :named typing_tok_FStar.RBMap.R@tok))
(push) ;; push{3
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0) (b: Type0).
;   Prims.hasEq a /\ Prims.hasEq b /\
;   (forall (a: Type0) (b: Type0). {:pattern Prims.hasEq (FStar.RBMap.t a b)}
;       Prims.hasEq a /\ Prims.hasEq b ==> Prims.hasEq (FStar.RBMap.t a b)) ==>
;   (forall (_0: FStar.RBMap.color & FStar.RBMap.t a b & a & b & FStar.RBMap.t a b).
;       (* - Failed to prove that the type\n    ‘FStar.RBMap.t’\n    supports decidable equality because of this argument.\n  - Add either the ‘noeq’ or ‘unopteq’ qualifier *)
;       Prims.hasEq (FStar.RBMap.color & FStar.RBMap.t a b & a & b & FStar.RBMap.t a b))
; Context: While encoding a query
; While typechecking the top-level declaration ‘type FStar.RBMap.t’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       ;; def=FStar.RBMap.fst(26,0-28,38); use=FStar.RBMap.fst(26,0-28,38)
       (Valid
        ;; def=FStar.RBMap.fst(26,0-28,38); use=FStar.RBMap.fst(26,0-28,38)
        (Prims.hasEq U_zero @x0))
       ;; def=FStar.RBMap.fst(26,0-28,38); use=FStar.RBMap.fst(26,0-28,38)
       (Valid
        ;; def=FStar.RBMap.fst(26,0-28,38); use=FStar.RBMap.fst(26,0-28,38)
        (Prims.hasEq U_zero @x1))
       ;; def=FStar.RBMap.fst(26,0-28,38); use=FStar.RBMap.fst(26,0-28,38)
       (forall ((@x2 Term) (@x3 Term))
        (! (implies
          (and
           (HasType @x2 (Tm_type U_zero))
           (HasType @x3 (Tm_type U_zero))
           ;; def=FStar.RBMap.fst(26,0-28,38); use=FStar.RBMap.fst(26,0-28,38)
           (Valid
            ;; def=FStar.RBMap.fst(26,0-28,38); use=FStar.RBMap.fst(26,0-28,38)
            (Prims.hasEq U_zero @x2))
           ;; def=FStar.RBMap.fst(26,0-28,38); use=FStar.RBMap.fst(26,0-28,38)
           (Valid
            ;; def=FStar.RBMap.fst(26,0-28,38); use=FStar.RBMap.fst(26,0-28,38)
            (Prims.hasEq U_zero @x3)))
          ;; def=FStar.RBMap.fst(26,0-28,38); use=FStar.RBMap.fst(26,0-28,38)
          (Valid
           ;; def=FStar.RBMap.fst(26,0-28,38); use=FStar.RBMap.fst(26,0-28,38)
           (Prims.hasEq U_zero (FStar.RBMap.t @x2 @x3))))
         :pattern ((Prims.hasEq U_zero (FStar.RBMap.t @x2 @x3)))
         :qid @query.1)))
      ;; def=FStar.RBMap.fst(26,0-28,38); use=FStar.RBMap.fst(26,0-28,38)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (FStar.Pervasives.Native.tuple5
           U_zero
           U_zero
           U_zero
           U_zero
           U_zero
           FStar.RBMap.color
           (FStar.RBMap.t @x0 @x1)
           @x0
           @x1
           (FStar.RBMap.t @x0 @x1)))
         ;; def=FStar.RBMap.fst(26,0-28,38); use=FStar.RBMap.fst(28,9-28,38)
         (or
          label_1
          ;; def=FStar.RBMap.fst(26,0-28,38); use=FStar.RBMap.fst(26,0-28,38)
          (Valid
           ;; def=FStar.RBMap.fst(26,0-28,38); use=FStar.RBMap.fst(26,0-28,38)
           (Prims.hasEq
            U_zero
            (FStar.Pervasives.Native.tuple5
             U_zero
             U_zero
             U_zero
             U_zero
             U_zero
             FStar.RBMap.color
             (FStar.RBMap.t @x0 @x1)
             @x0
             @x1
             (FStar.RBMap.t @x0 @x1))))))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.RBMap.t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 3}pop
(pop) ;; 2}pop
(pop) ;; 1}pop
; Constructor
(declare-fun
 FStar.Pervasives.Native.Mktuple5
 (Universe Universe Universe Universe Universe Term Term Term Term Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@3 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@4 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_4 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_5 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_c (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_d (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_e (Term) Term)
; Constructor
(declare-fun
 FStar.Pervasives.Native.tuple5
 (Universe Universe Universe Universe Universe Term Term Term Term Term)
 Term)
; token
(declare-fun FStar.Pervasives.Native.tuple5@tok (Universe Universe Universe Universe Universe) Term)
; Constructor
(declare-fun FStar.RBMap.B () Term)
; data constructor proxy: FStar.RBMap.B
(declare-fun FStar.RBMap.B@tok () Term)
; Constructor
(declare-fun FStar.RBMap.L (Term Term) Term)
; Projector
(declare-fun FStar.RBMap.L_@a (Term) Term)
; Projector
(declare-fun FStar.RBMap.L_@b (Term) Term)
; Constructor
(declare-fun FStar.RBMap.N (Term Term Term) Term)
; Projector
(declare-fun FStar.RBMap.N_@_0 (Term) Term)
; Projector
(declare-fun FStar.RBMap.N_@a (Term) Term)
; Projector
(declare-fun FStar.RBMap.N_@b (Term) Term)
; Constructor
(declare-fun FStar.RBMap.R () Term)
; data constructor proxy: FStar.RBMap.R
(declare-fun FStar.RBMap.R@tok () Term)
; Constructor
(declare-fun FStar.RBMap.color () Term)
; Constructor
(declare-fun FStar.RBMap.t (Term Term) Term)
; token
(declare-fun FStar.RBMap.t@tok () Term)
(declare-fun FStar.RBMap.uu___is_N (Term Term Term) Term)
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
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Tm_refine_7277e05eb52482ac72eb2f472cda1546 (Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple5 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 193)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple5
    (FStar.Pervasives.Native.Mktuple5_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@2 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@3 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@4 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_c __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_d __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_e __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_2 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_3 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_4 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_5 __@x0)))))
; Discriminator definition
(define-fun is-FStar.RBMap.B ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 130) (= __@x0 FStar.RBMap.B)))
; Discriminator definition
(define-fun is-FStar.RBMap.L ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 174)
  (= __@x0 (FStar.RBMap.L (FStar.RBMap.L_@a __@x0) (FStar.RBMap.L_@b __@x0)))))
; Discriminator definition
(define-fun is-FStar.RBMap.N ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 179)
  (=
   __@x0
   (FStar.RBMap.N (FStar.RBMap.N_@a __@x0) (FStar.RBMap.N_@b __@x0) (FStar.RBMap.N_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.RBMap.R ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 128) (= __@x0 FStar.RBMap.R)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
; Assumption: FStar.Pervasives.Native.tuple5__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
     (! (implies
       (and
        (HasType @x5 (Tm_type @u0))
        (HasType @x6 (Tm_type @u1))
        (HasType @x7 (Tm_type @u2))
        (HasType @x8 (Tm_type @u3))
        (HasType @x9 (Tm_type @u4))
        (Valid (Prims.hasEq @u0 @x5))
        (Valid (Prims.hasEq @u1 @x6))
        (Valid (Prims.hasEq @u2 @x7))
        (Valid (Prims.hasEq @u3 @x8))
        (Valid (Prims.hasEq @u4 @x9)))
       (Valid
        (Prims.hasEq
         (U_max (U_max (U_max (U_max @u0 @u4) @u3) @u2) @u1)
         (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))))
      :pattern
       ((Prims.hasEq
         (U_max (U_max (U_max (U_max @u0 @u4) @u3) @u2) @u1)
         (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)))
      :qid assumption_FStar.Pervasives.Native.tuple5__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.tuple5__uu___haseq))
  :named assumption_FStar.Pervasives.Native.tuple5__uu___haseq))
; Assumption: FStar.RBMap.color__uu___haseq
;;; Fact-ids: Name FStar.RBMap.color__uu___haseq; Namespace FStar.RBMap
(assert
 (! (Valid (Prims.hasEq U_zero FStar.RBMap.color)) :named assumption_FStar.RBMap.color__uu___haseq))
; Assumption: FStar.RBMap.t__uu___haseq
;;; Fact-ids: Name FStar.RBMap.t__uu___haseq; Namespace FStar.RBMap
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (Valid (Prims.hasEq U_zero @x0))
      (Valid (Prims.hasEq U_zero @x1)))
     (Valid (Prims.hasEq U_zero (FStar.RBMap.t @x0 @x1))))
    :pattern ((Prims.hasEq U_zero (FStar.RBMap.t @x0 @x1)))
    :qid assumption_FStar.RBMap.t__uu___haseq))
  :named assumption_FStar.RBMap.t__uu___haseq))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     193
     (Term_constr_id
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14)))
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple5))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple5))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (=
     186
     (Term_constr_id (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)))
    :pattern ((FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple5))
  :named constructor_distinct_FStar.Pervasives.Native.tuple5))
; Constructor distinct
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! (= 130 (Term_constr_id FStar.RBMap.B)) :named constructor_distinct_FStar.RBMap.B))
; Constructor distinct
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(27,4-27,5); use=FStar.RBMap.fst(27,4-27,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 174 (Term_constr_id (FStar.RBMap.L @x0 @x1)))
    :pattern ((FStar.RBMap.L @x0 @x1))
    :qid constructor_distinct_FStar.RBMap.L))
  :named constructor_distinct_FStar.RBMap.L))
; Constructor distinct
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 179 (Term_constr_id (FStar.RBMap.N @x0 @x1 @x2)))
    :pattern ((FStar.RBMap.N @x0 @x1 @x2))
    :qid constructor_distinct_FStar.RBMap.N))
  :named constructor_distinct_FStar.RBMap.N))
; Constructor distinct
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! (= 128 (Term_constr_id FStar.RBMap.R)) :named constructor_distinct_FStar.RBMap.R))
; Constructor distinct
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! (= 122 (Term_constr_id FStar.RBMap.color)) :named constructor_distinct_FStar.RBMap.color))
; Constructor distinct
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(26,5-26,6); use=FStar.RBMap.fst(26,5-26,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 167 (Term_constr_id (FStar.RBMap.t @x0 @x1)))
    :pattern ((FStar.RBMap.t @x0 @x1))
    :qid constructor_distinct_FStar.RBMap.t))
  :named constructor_distinct_FStar.RBMap.t))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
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
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple5
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15)
      (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x16 @x17 @x18 @x19 @x20))
     (and
      (HasTypeFuel @u0 @x16 (Tm_type @u1))
      (HasTypeFuel @u0 @x17 (Tm_type @u2))
      (HasTypeFuel @u0 @x18 (Tm_type @u3))
      (HasTypeFuel @u0 @x19 (Tm_type @u4))
      (HasTypeFuel @u0 @x20 (Tm_type @u5))
      (HasTypeFuel @u0 @x11 @x16)
      (HasTypeFuel @u0 @x12 @x17)
      (HasTypeFuel @u0 @x13 @x18)
      (HasTypeFuel @u0 @x14 @x19)
      (HasTypeFuel @u0 @x15 @x20)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple5
        @u1
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15)
       (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x16 @x17 @x18 @x19 @x20)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple5))
  :named data_elim_FStar.Pervasives.Native.Mktuple5))
; data constructor typing elim
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(27,4-27,5); use=FStar.RBMap.fst(27,4-27,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.RBMap.L @x1 @x2) (FStar.RBMap.t @x3 @x4))
     (and (HasTypeFuel @u0 @x3 (Tm_type U_zero)) (HasTypeFuel @u0 @x4 (Tm_type U_zero))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.RBMap.L @x1 @x2) (FStar.RBMap.t @x3 @x4)))
    :qid data_elim_FStar.RBMap.L))
  :named data_elim_FStar.RBMap.L))
; data constructor typing elim
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.RBMap.N @x1 @x2 @x3) (FStar.RBMap.t @x4 @x5))
     (and
      (HasTypeFuel @u0 @x4 (Tm_type U_zero))
      (HasTypeFuel @u0 @x5 (Tm_type U_zero))
      (HasTypeFuel
       @u0
       @x3
       (FStar.Pervasives.Native.tuple5
        U_zero
        U_zero
        U_zero
        U_zero
        U_zero
        FStar.RBMap.color
        (FStar.RBMap.t @x4 @x5)
        @x4
        @x5
        (FStar.RBMap.t @x4 @x5)))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.RBMap.N @x1 @x2 @x3) (FStar.RBMap.t @x4 @x5)))
    :qid data_elim_FStar.RBMap.N))
  :named data_elim_FStar.RBMap.N))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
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
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x8 (Tm_type @u3))
      (HasTypeFuel @u0 @x9 (Tm_type @u4))
      (HasTypeFuel @u0 @x10 (Tm_type @u5))
      (HasTypeFuel @u0 @x11 @x6)
      (HasTypeFuel @u0 @x12 @x7)
      (HasTypeFuel @u0 @x13 @x8)
      (HasTypeFuel @u0 @x14 @x9)
      (HasTypeFuel @u0 @x15 @x10))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple5
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15)
      (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple5
        @u1
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15)
       (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple5@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple5@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(24,19-24,20); use=FStar.RBMap.fst(24,19-24,20)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.RBMap.B FStar.RBMap.color)
    :pattern ((HasTypeFuel @u0 FStar.RBMap.B FStar.RBMap.color))
    :qid data_typing_intro_FStar.RBMap.B@tok))
  :named data_typing_intro_FStar.RBMap.B@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(27,4-27,5); use=FStar.RBMap.fst(27,4-27,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x1 (Tm_type U_zero)) (HasTypeFuel @u0 @x2 (Tm_type U_zero)))
     (HasTypeFuel @u0 (FStar.RBMap.L @x1 @x2) (FStar.RBMap.t @x1 @x2)))
    :pattern ((HasTypeFuel @u0 (FStar.RBMap.L @x1 @x2) (FStar.RBMap.t @x1 @x2)))
    :qid data_typing_intro_FStar.RBMap.L@tok))
  :named data_typing_intro_FStar.RBMap.L@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      (HasTypeFuel @u0 @x2 (Tm_type U_zero))
      (HasTypeFuel
       @u0
       @x3
       (FStar.Pervasives.Native.tuple5
        U_zero
        U_zero
        U_zero
        U_zero
        U_zero
        FStar.RBMap.color
        (FStar.RBMap.t @x1 @x2)
        @x1
        @x2
        (FStar.RBMap.t @x1 @x2))))
     (HasTypeFuel @u0 (FStar.RBMap.N @x1 @x2 @x3) (FStar.RBMap.t @x1 @x2)))
    :pattern ((HasTypeFuel @u0 (FStar.RBMap.N @x1 @x2 @x3) (FStar.RBMap.t @x1 @x2)))
    :qid data_typing_intro_FStar.RBMap.N@tok))
  :named data_typing_intro_FStar.RBMap.N@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(24,15-24,16); use=FStar.RBMap.fst(24,15-24,16)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.RBMap.R FStar.RBMap.color)
    :pattern ((HasTypeFuel @u0 FStar.RBMap.R FStar.RBMap.color))
    :qid data_typing_intro_FStar.RBMap.R@tok))
  :named data_typing_intro_FStar.RBMap.R@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.RBMap.uu___is_N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.RBMap.uu___is_N @x0 @x1 @x2) (BoxBool (is-FStar.RBMap.N @x2)))
    :pattern ((FStar.RBMap.uu___is_N @x0 @x1 @x2))
    :qid disc_equation_FStar.RBMap.N))
  :named disc_equation_FStar.RBMap.N))
; equality for proxy
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! (= FStar.RBMap.B@tok FStar.RBMap.B) :named equality_tok_FStar.RBMap.B@tok))
; equality for proxy
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! (= FStar.RBMap.R@tok FStar.RBMap.R) :named equality_tok_FStar.RBMap.R@tok))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (= 187 (Term_constr_id (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4)))
    :pattern ((FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4))
    :qid fresh_token_FStar.Pervasives.Native.tuple5@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple5@tok))
; fresh token
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! (= 168 (Term_constr_id FStar.RBMap.t@tok)) :named fresh_token_FStar.RBMap.t@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple5 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11))
     (and
      (is-FStar.Pervasives.Native.Mktuple5 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple5_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple5_@1 @x1))
      (= @u4 (FStar.Pervasives.Native.Mktuple5_@2 @x1))
      (= @u5 (FStar.Pervasives.Native.Mktuple5_@3 @x1))
      (= @u6 (FStar.Pervasives.Native.Mktuple5_@4 @x1))
      (= @x7 (FStar.Pervasives.Native.Mktuple5_@_a @x1))
      (= @x8 (FStar.Pervasives.Native.Mktuple5_@_b @x1))
      (= @x9 (FStar.Pervasives.Native.Mktuple5_@_c @x1))
      (= @x10 (FStar.Pervasives.Native.Mktuple5_@_d @x1))
      (= @x11 (FStar.Pervasives.Native.Mktuple5_@_e @x1))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple5 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple5))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple5))
; inversion axiom
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(24,5-24,10); use=FStar.RBMap.fst(24,5-24,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.RBMap.color)
     (or (is-FStar.RBMap.R @x1) (is-FStar.RBMap.B @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.RBMap.color))
    :qid fuel_guarded_inversion_FStar.RBMap.color))
  :named fuel_guarded_inversion_FStar.RBMap.color))
; inversion axiom
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(26,5-26,6); use=FStar.RBMap.fst(26,5-26,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.RBMap.t @x2 @x3))
     (or
      (and (is-FStar.RBMap.L @x1) (= @x2 (FStar.RBMap.L_@a @x1)) (= @x3 (FStar.RBMap.L_@b @x1)))
      (and (is-FStar.RBMap.N @x1) (= @x2 (FStar.RBMap.N_@a @x1)) (= @x3 (FStar.RBMap.N_@b @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.RBMap.t @x2 @x3)))
    :qid fuel_guarded_inversion_FStar.RBMap.t))
  :named fuel_guarded_inversion_FStar.RBMap.t))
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
; haseq for Tm_refine_7277e05eb52482ac72eb2f472cda1546
;;; Fact-ids: Name FStar.RBMap.__proj__N__item___0; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.RBMap.t @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1))))
    :qid haseqTm_refine_7277e05eb52482ac72eb2f472cda1546))
  :named haseqTm_refine_7277e05eb52482ac72eb2f472cda1546))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4))
     :pattern ((FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok))
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@x5 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok.1))
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@x5 Term)
      (@x6 Term))
    (! (IsTotFun
      (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6))
     :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok.2))
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term))
    (! (IsTotFun
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
       @x7))
     :pattern
      ((ApplyTT
        (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
        @x7))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok.3))
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term))
    (! (IsTotFun
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
        @x7)
       @x8))
     :pattern
      ((ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
         @x7)
        @x8))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok.4))
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term))
    (! (implies
      (and
       (HasType @x5 (Tm_type @u0))
       (HasType @x6 (Tm_type @u1))
       (HasType @x7 (Tm_type @u2))
       (HasType @x8 (Tm_type @u3))
       (HasType @x9 (Tm_type @u4)))
      (HasType
       (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type (U_max (U_max (U_max (U_max @u0 @u4) @u3) @u2) @u1))))
     :pattern ((FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok.5)))
  :named kinding_FStar.Pervasives.Native.tuple5@tok))
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! (HasType FStar.RBMap.color (Tm_type U_zero)) :named kinding_FStar.RBMap.color@tok))
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! (and
   (IsTotFun FStar.RBMap.t@tok)
   ;; def=FStar.RBMap.fst(26,5-26,6); use=FStar.RBMap.fst(26,5-26,6)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT FStar.RBMap.t@tok @x0))
     :pattern ((ApplyTT FStar.RBMap.t@tok @x0))
     :qid kinding_FStar.RBMap.t@tok))
   ;; def=FStar.RBMap.fst(26,5-26,6); use=FStar.RBMap.fst(26,5-26,6)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Tm_type U_zero)))
      (HasType (FStar.RBMap.t @x0 @x1) (Tm_type U_zero)))
     :pattern ((FStar.RBMap.t @x0 @x1))
     :qid kinding_FStar.RBMap.t@tok.1)))
  :named kinding_FStar.RBMap.t@tok))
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
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@0
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @u0)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@1
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @u1)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@2
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @u2)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@3
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @u3)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@4
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @u4)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@4))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@4))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_1
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x10)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_2
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x11)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_3
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x12)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_4
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x13)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_4))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_4))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_5
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x14)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_5))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_5))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_a
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x5)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_b
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x6)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_c
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x7)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_c))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_c))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_d
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x8)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_d))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_d))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_e
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x9)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_e))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_e))
; Projection inverse
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(27,4-27,5); use=FStar.RBMap.fst(27,4-27,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.RBMap.L_@a (FStar.RBMap.L @x0 @x1)) @x0)
    :pattern ((FStar.RBMap.L @x0 @x1))
    :qid projection_inverse_FStar.RBMap.L_@a))
  :named projection_inverse_FStar.RBMap.L_@a))
; Projection inverse
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(27,4-27,5); use=FStar.RBMap.fst(27,4-27,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.RBMap.L_@b (FStar.RBMap.L @x0 @x1)) @x1)
    :pattern ((FStar.RBMap.L @x0 @x1))
    :qid projection_inverse_FStar.RBMap.L_@b))
  :named projection_inverse_FStar.RBMap.L_@b))
; Projection inverse
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.RBMap.N_@_0 (FStar.RBMap.N @x0 @x1 @x2)) @x2)
    :pattern ((FStar.RBMap.N @x0 @x1 @x2))
    :qid projection_inverse_FStar.RBMap.N_@_0))
  :named projection_inverse_FStar.RBMap.N_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.RBMap.N_@a (FStar.RBMap.N @x0 @x1 @x2)) @x0)
    :pattern ((FStar.RBMap.N @x0 @x1 @x2))
    :qid projection_inverse_FStar.RBMap.N_@a))
  :named projection_inverse_FStar.RBMap.N_@a))
; Projection inverse
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.RBMap.N_@b (FStar.RBMap.N @x0 @x1 @x2)) @x1)
    :pattern ((FStar.RBMap.N @x0 @x1 @x2))
    :qid projection_inverse_FStar.RBMap.N_@b))
  :named projection_inverse_FStar.RBMap.N_@b))
; refinement_interpretation
;;; Fact-ids: Name FStar.RBMap.__proj__N__item___0; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBMap.t @x2 @x3))
      ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
      (BoxBool_proj_0 (FStar.RBMap.uu___is_N @x2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_7277e05eb52482ac72eb2f472cda1546))
  :named refinement_interpretation_Tm_refine_7277e05eb52482ac72eb2f472cda1546))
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
;;; Fact-ids: Name FStar.RBMap.__proj__N__item___0; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7277e05eb52482ac72eb2f472cda1546))
  :named refinement_kinding_Tm_refine_7277e05eb52482ac72eb2f472cda1546))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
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
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple5
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15)
      (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x16 @x17 @x18 @x19 @x20))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x11
        (FStar.Pervasives.Native.Mktuple5
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x12
        (FStar.Pervasives.Native.Mktuple5
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x13
        (FStar.Pervasives.Native.Mktuple5
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x14
        (FStar.Pervasives.Native.Mktuple5
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x15
        (FStar.Pervasives.Native.Mktuple5
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple5
        @u1
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15)
       (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x16 @x17 @x18 @x19 @x20)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple5))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple5))
; subterm ordering
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.RBMap.N @x1 @x2 @x3) (FStar.RBMap.t @x4 @x5))
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x3 (FStar.RBMap.N @x1 @x2 @x3))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.RBMap.N @x1 @x2 @x3) (FStar.RBMap.t @x4 @x5)))
    :qid subterm_ordering_FStar.RBMap.N))
  :named subterm_ordering_FStar.RBMap.N))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (=
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
        @x7)
       @x8)
      @x9)
     (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
         @x7)
        @x8)
       @x9))
    :pattern ((FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
    :qid token_correspondence_FStar.Pervasives.Native.tuple5@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple5@tok))
; name-token correspondence
;;; Fact-ids: Name FStar.RBMap.t; Namespace FStar.RBMap; Name FStar.RBMap.L; Namespace FStar.RBMap; Name FStar.RBMap.N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(26,5-26,6); use=FStar.RBMap.fst(26,5-26,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT FStar.RBMap.t@tok @x0) @x1) (FStar.RBMap.t @x0 @x1))
    :pattern ((ApplyTT (ApplyTT FStar.RBMap.t@tok @x0) @x1))
    :pattern ((FStar.RBMap.t @x0 @x1))
    :qid token_correspondence_FStar.RBMap.t@tok))
  :named token_correspondence_FStar.RBMap.t@tok))
; free var typing
;;; Fact-ids: Name FStar.RBMap.uu___is_N; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (FStar.RBMap.t @x0 @x1)))
     (HasType (FStar.RBMap.uu___is_N @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.RBMap.uu___is_N @x0 @x1 @x2))
    :qid typing_FStar.RBMap.uu___is_N))
  :named typing_FStar.RBMap.uu___is_N))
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
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! (HasType FStar.RBMap.B@tok FStar.RBMap.color) :named typing_tok_FStar.RBMap.B@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.RBMap.color; Namespace FStar.RBMap; Name FStar.RBMap.R; Namespace FStar.RBMap; Name FStar.RBMap.B; Namespace FStar.RBMap
(assert
 (! (HasType FStar.RBMap.R@tok FStar.RBMap.color) :named typing_tok_FStar.RBMap.R@tok))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0) (b: Type0) (projectee: _: FStar.RBMap.t a b {N? _}).
;   (* - Could not prove post-condition *) ~(N? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__N__item___0’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1))
       ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
       (not
        ;; def=FStar.RBMap.fst(28,4-28,5); use=FStar.RBMap.fst(28,4-28,5)
        (BoxBool_proj_0 (FStar.RBMap.uu___is_N @x0 @x1 @x2))))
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

; QUERY ID: (FStar.RBMap.__proj__N__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall ('a: Type0) ('b: Type0) (m: FStar.RBMap.t 'a 'b {N? m}).
;   (* - Could not prove post-condition *)
;   forall (b: m: FStar.RBMap.t 'a 'b {N? m}). m == b ==> ~(N? b) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let blackroot’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(45,45-47,20)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1))
          ;; def=FStar.RBMap.fst(45,15-46,24); use=FStar.RBMap.fst(46,6-46,28)
          (= @x2 @x3)
          ;; def=FStar.RBMap.fst(46,6-46,24); use=FStar.RBMap.fst(46,6-46,24)
          (not
           ;; def=FStar.RBMap.fst(46,6-46,24); use=FStar.RBMap.fst(46,6-46,24)
           (BoxBool_proj_0 (FStar.RBMap.uu___is_N @x0 @x1 @x3))))
         label_1)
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

; QUERY ID: (FStar.RBMap.blackroot, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.Class.Eq.Raw.Mkdeq (Universe Term Term) Term)
; Projector
(declare-fun FStar.Class.Eq.Raw.Mkdeq_@0 (Term) Universe)
; Projector
(declare-fun FStar.Class.Eq.Raw.Mkdeq_@a (Term) Term)
; Projector
(declare-fun FStar.Class.Eq.Raw.Mkdeq_@eq (Term) Term)
; Constructor
(declare-fun FStar.Class.Eq.Raw.deq (Universe Term) Term)
; token
(declare-fun FStar.Class.Eq.Raw.deq@tok (Universe) Term)
; Constructor
(declare-fun FStar.Class.Ord.Raw.Mkord (Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Class.Ord.Raw.Mkord_@0 (Term) Universe)
; Projector
(declare-fun FStar.Class.Ord.Raw.Mkord_@a (Term) Term)
; Projector
(declare-fun FStar.Class.Ord.Raw.Mkord_@cmp (Term) Term)
; Projector
(declare-fun FStar.Class.Ord.Raw.Mkord_@super (Term) Term)
(declare-fun FStar.Class.Ord.Raw.op_Greater_Question (Universe Term Term Term Term) Term)
(declare-fun FStar.Class.Ord.Raw.op_Less_Question (Universe Term Term Term Term) Term)
; Constructor
(declare-fun FStar.Class.Ord.Raw.ord (Universe Term) Term)
; token
(declare-fun FStar.Class.Ord.Raw.ord@tok (Universe) Term)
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
; Constructor
(declare-fun FStar.Order.order () Term)
(declare-fun FStar.RBMap.balance (Term Term Term Term Term Term Term) Term)
(declare-fun FStar.RBMap.uu___is_L (Term Term Term) Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: 'a -> _: 'a -> order
(declare-fun Tm_arrow_27cc418849843b85d0602c792e95b965 (Term Universe) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_89658856f370356e96101c71b04a880c (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Class.Eq.Raw.Mkdeq ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 110)
  (=
   __@x0
   (FStar.Class.Eq.Raw.Mkdeq
    (FStar.Class.Eq.Raw.Mkdeq_@0 __@x0)
    (FStar.Class.Eq.Raw.Mkdeq_@a __@x0)
    (FStar.Class.Eq.Raw.Mkdeq_@eq __@x0)))))
; Discriminator definition
(define-fun is-FStar.Class.Ord.Raw.Mkord ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 110)
  (=
   __@x0
   (FStar.Class.Ord.Raw.Mkord
    (FStar.Class.Ord.Raw.Mkord_@0 __@x0)
    (FStar.Class.Ord.Raw.Mkord_@a __@x0)
    (FStar.Class.Ord.Raw.Mkord_@super __@x0)
    (FStar.Class.Ord.Raw.Mkord_@cmp __@x0)))))
; Discriminator definition
(define-fun is-FStar.Order.Eq ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 109) (= __@x0 FStar.Order.Eq)))
; Discriminator definition
(define-fun is-FStar.Order.Gt ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 111) (= __@x0 FStar.Order.Gt)))
; Discriminator definition
(define-fun is-FStar.Order.Lt ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 107) (= __@x0 FStar.Order.Lt)))
; interpretation_Tm_arrow_89658856f370356e96101c71b04a880c
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u2))
     (and
      ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_89658856f370356e96101c71b04a880c.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_89658856f370356e96101c71b04a880c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u2)))
    :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_89658856f370356e96101c71b04a880c))
  :named FStar.List.Tot.Properties_interpretation_Tm_arrow_89658856f370356e96101c71b04a880c))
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
; Assumption: FStar.Order.order__uu___haseq
;;; Fact-ids: Name FStar.Order.order__uu___haseq; Namespace FStar.Order
(assert
 (! (Valid (Prims.hasEq U_zero FStar.Order.order)) :named assumption_FStar.Order.order__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 110 (Term_constr_id (FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2)))
    :pattern ((FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Class.Eq.Raw.Mkdeq))
  :named constructor_distinct_FStar.Class.Eq.Raw.Mkdeq))
; Constructor distinct
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 101 (Term_constr_id (FStar.Class.Eq.Raw.deq @u0 @x1)))
    :pattern ((FStar.Class.Eq.Raw.deq @u0 @x1))
    :qid constructor_distinct_FStar.Class.Eq.Raw.deq))
  :named constructor_distinct_FStar.Class.Eq.Raw.deq))
; Constructor distinct
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 110 (Term_constr_id (FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.Class.Ord.Raw.Mkord))
  :named constructor_distinct_FStar.Class.Ord.Raw.Mkord))
; Constructor distinct
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 101 (Term_constr_id (FStar.Class.Ord.Raw.ord @u0 @x1)))
    :pattern ((FStar.Class.Ord.Raw.ord @u0 @x1))
    :qid constructor_distinct_FStar.Class.Ord.Raw.ord))
  :named constructor_distinct_FStar.Class.Ord.Raw.ord))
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
; data constructor typing elim
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3)
      (FStar.Class.Eq.Raw.deq @u1 @x4))
     (and
      (HasTypeFuel @u0 @x4 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_89658856f370356e96101c71b04a880c @x4 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3)
       (FStar.Class.Eq.Raw.deq @u1 @x4)))
    :qid data_elim_FStar.Class.Eq.Raw.Mkdeq))
  :named data_elim_FStar.Class.Eq.Raw.Mkdeq))
; data constructor typing elim
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Class.Ord.Raw.Mkord @u1 @x2 @x3 @x4)
      (FStar.Class.Ord.Raw.ord @u1 @x5))
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Class.Eq.Raw.deq @u1 @x5))
      (HasTypeFuel @u0 @x4 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x5 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Class.Ord.Raw.Mkord @u1 @x2 @x3 @x4)
       (FStar.Class.Ord.Raw.ord @u1 @x5)))
    :qid data_elim_FStar.Class.Ord.Raw.Mkord))
  :named data_elim_FStar.Class.Ord.Raw.Mkord))
; data constructor typing intro
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_89658856f370356e96101c71b04a880c @x2 @u1)))
     (HasTypeFuel @u0 (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3) (FStar.Class.Eq.Raw.deq @u1 @x2)))
    :pattern
     ((HasTypeFuel @u0 (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3) (FStar.Class.Eq.Raw.deq @u1 @x2)))
    :qid data_typing_intro_FStar.Class.Eq.Raw.Mkdeq@tok))
  :named data_typing_intro_FStar.Class.Eq.Raw.Mkdeq@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Class.Eq.Raw.deq @u1 @x2))
      (HasTypeFuel @u0 @x4 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x2 @u1)))
     (HasTypeFuel @u0 (FStar.Class.Ord.Raw.Mkord @u1 @x2 @x3 @x4) (FStar.Class.Ord.Raw.ord @u1 @x2)))
    :pattern
     ((HasTypeFuel @u0 (FStar.Class.Ord.Raw.Mkord @u1 @x2 @x3 @x4) (FStar.Class.Ord.Raw.ord @u1 @x2)))
    :qid data_typing_intro_FStar.Class.Ord.Raw.Mkord@tok))
  :named data_typing_intro_FStar.Class.Ord.Raw.Mkord@tok))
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
; Discriminator equation
;;; Fact-ids: Name FStar.RBMap.uu___is_L; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(27,4-27,5); use=FStar.RBMap.fst(27,4-27,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.RBMap.uu___is_L @x0 @x1 @x2) (BoxBool (is-FStar.RBMap.L @x2)))
    :pattern ((FStar.RBMap.uu___is_L @x0 @x1 @x2))
    :qid disc_equation_FStar.RBMap.L))
  :named disc_equation_FStar.RBMap.L))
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
; Equation for FStar.RBMap.balance
;;; Fact-ids: Name FStar.RBMap.balance; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(36,4-36,11); use=FStar.RBMap.fst(36,4-36,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.RBMap.balance @x0 @x1 @x2 @x3 @x4 @x5 @x6)
     (let
       ((@lb7
         (FStar.Pervasives.Native.Mktuple5
          U_zero
          U_zero
          U_zero
          U_zero
          U_zero
          FStar.RBMap.color
          (FStar.RBMap.t @x0 @x1)
          @x0
          @x1
          (FStar.RBMap.t @x0 @x1)
          @x2
          @x3
          @x4
          @x5
          @x6)))
      (ite
       (and
        (is-FStar.RBMap.B (FStar.Pervasives.Native.Mktuple5_@_1 @lb7))
        (is-FStar.RBMap.N (FStar.Pervasives.Native.Mktuple5_@_2 @lb7))
        (is-FStar.RBMap.R
         (FStar.Pervasives.Native.Mktuple5_@_1
          (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7))))
        (is-FStar.RBMap.N
         (FStar.Pervasives.Native.Mktuple5_@_2
          (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7))))
        (is-FStar.RBMap.R
         (FStar.Pervasives.Native.Mktuple5_@_1
          (FStar.RBMap.N_@_0
           (FStar.Pervasives.Native.Mktuple5_@_2
            (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)))))))
       (FStar.RBMap.N
        @x0
        @x1
        (FStar.Pervasives.Native.Mktuple5
         U_zero
         U_zero
         U_zero
         U_zero
         U_zero
         FStar.RBMap.color
         (FStar.RBMap.t @x0 @x1)
         @x0
         @x1
         (FStar.RBMap.t @x0 @x1)
         FStar.RBMap.R@tok
         (FStar.RBMap.N
          @x0
          @x1
          (FStar.Pervasives.Native.Mktuple5
           U_zero
           U_zero
           U_zero
           U_zero
           U_zero
           FStar.RBMap.color
           (FStar.RBMap.t @x0 @x1)
           @x0
           @x1
           (FStar.RBMap.t @x0 @x1)
           FStar.RBMap.B@tok
           (FStar.Pervasives.Native.Mktuple5_@_2
            (FStar.RBMap.N_@_0
             (FStar.Pervasives.Native.Mktuple5_@_2
              (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)))))
           (FStar.Pervasives.Native.Mktuple5_@_3
            (FStar.RBMap.N_@_0
             (FStar.Pervasives.Native.Mktuple5_@_2
              (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)))))
           (FStar.Pervasives.Native.Mktuple5_@_4
            (FStar.RBMap.N_@_0
             (FStar.Pervasives.Native.Mktuple5_@_2
              (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)))))
           (FStar.Pervasives.Native.Mktuple5_@_5
            (FStar.RBMap.N_@_0
             (FStar.Pervasives.Native.Mktuple5_@_2
              (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)))))))
         (FStar.Pervasives.Native.Mktuple5_@_3
          (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)))
         (FStar.Pervasives.Native.Mktuple5_@_4
          (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)))
         (FStar.RBMap.N
          @x0
          @x1
          (FStar.Pervasives.Native.Mktuple5
           U_zero
           U_zero
           U_zero
           U_zero
           U_zero
           FStar.RBMap.color
           (FStar.RBMap.t @x0 @x1)
           @x0
           @x1
           (FStar.RBMap.t @x0 @x1)
           FStar.RBMap.B@tok
           (FStar.Pervasives.Native.Mktuple5_@_5
            (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)))
           (FStar.Pervasives.Native.Mktuple5_@_3 @lb7)
           (FStar.Pervasives.Native.Mktuple5_@_4 @lb7)
           (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))))
       (ite
        (and
         (is-FStar.RBMap.B (FStar.Pervasives.Native.Mktuple5_@_1 @lb7))
         (is-FStar.RBMap.N (FStar.Pervasives.Native.Mktuple5_@_5 @lb7))
         (is-FStar.RBMap.R
          (FStar.Pervasives.Native.Mktuple5_@_1
           (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7))))
         (is-FStar.RBMap.N
          (FStar.Pervasives.Native.Mktuple5_@_2
           (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7))))
         (is-FStar.RBMap.R
          (FStar.Pervasives.Native.Mktuple5_@_1
           (FStar.RBMap.N_@_0
            (FStar.Pervasives.Native.Mktuple5_@_2
             (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))))))
        (FStar.RBMap.N
         @x0
         @x1
         (FStar.Pervasives.Native.Mktuple5
          U_zero
          U_zero
          U_zero
          U_zero
          U_zero
          FStar.RBMap.color
          (FStar.RBMap.t @x0 @x1)
          @x0
          @x1
          (FStar.RBMap.t @x0 @x1)
          FStar.RBMap.R@tok
          (FStar.RBMap.N
           @x0
           @x1
           (FStar.Pervasives.Native.Mktuple5
            U_zero
            U_zero
            U_zero
            U_zero
            U_zero
            FStar.RBMap.color
            (FStar.RBMap.t @x0 @x1)
            @x0
            @x1
            (FStar.RBMap.t @x0 @x1)
            FStar.RBMap.B@tok
            (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)
            (FStar.Pervasives.Native.Mktuple5_@_3 @lb7)
            (FStar.Pervasives.Native.Mktuple5_@_4 @lb7)
            (FStar.Pervasives.Native.Mktuple5_@_2
             (FStar.RBMap.N_@_0
              (FStar.Pervasives.Native.Mktuple5_@_2
               (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))))))
          (FStar.Pervasives.Native.Mktuple5_@_3
           (FStar.RBMap.N_@_0
            (FStar.Pervasives.Native.Mktuple5_@_2
             (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))))
          (FStar.Pervasives.Native.Mktuple5_@_4
           (FStar.RBMap.N_@_0
            (FStar.Pervasives.Native.Mktuple5_@_2
             (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))))
          (FStar.RBMap.N
           @x0
           @x1
           (FStar.Pervasives.Native.Mktuple5
            U_zero
            U_zero
            U_zero
            U_zero
            U_zero
            FStar.RBMap.color
            (FStar.RBMap.t @x0 @x1)
            @x0
            @x1
            (FStar.RBMap.t @x0 @x1)
            FStar.RBMap.B@tok
            (FStar.Pervasives.Native.Mktuple5_@_5
             (FStar.RBMap.N_@_0
              (FStar.Pervasives.Native.Mktuple5_@_2
               (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))))
            (FStar.Pervasives.Native.Mktuple5_@_3
             (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))
            (FStar.Pervasives.Native.Mktuple5_@_4
             (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))
            (FStar.Pervasives.Native.Mktuple5_@_5
             (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))))))
        (ite
         (and
          (is-FStar.RBMap.B (FStar.Pervasives.Native.Mktuple5_@_1 @lb7))
          (is-FStar.RBMap.N (FStar.Pervasives.Native.Mktuple5_@_2 @lb7))
          (is-FStar.RBMap.R
           (FStar.Pervasives.Native.Mktuple5_@_1
            (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7))))
          (is-FStar.RBMap.N
           (FStar.Pervasives.Native.Mktuple5_@_5
            (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7))))
          (is-FStar.RBMap.R
           (FStar.Pervasives.Native.Mktuple5_@_1
            (FStar.RBMap.N_@_0
             (FStar.Pervasives.Native.Mktuple5_@_5
              (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)))))))
         (FStar.RBMap.N
          @x0
          @x1
          (FStar.Pervasives.Native.Mktuple5
           U_zero
           U_zero
           U_zero
           U_zero
           U_zero
           FStar.RBMap.color
           (FStar.RBMap.t @x0 @x1)
           @x0
           @x1
           (FStar.RBMap.t @x0 @x1)
           FStar.RBMap.R@tok
           (FStar.RBMap.N
            @x0
            @x1
            (FStar.Pervasives.Native.Mktuple5
             U_zero
             U_zero
             U_zero
             U_zero
             U_zero
             FStar.RBMap.color
             (FStar.RBMap.t @x0 @x1)
             @x0
             @x1
             (FStar.RBMap.t @x0 @x1)
             FStar.RBMap.B@tok
             (FStar.Pervasives.Native.Mktuple5_@_2
              (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)))
             (FStar.Pervasives.Native.Mktuple5_@_3
              (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)))
             (FStar.Pervasives.Native.Mktuple5_@_4
              (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)))
             (FStar.Pervasives.Native.Mktuple5_@_2
              (FStar.RBMap.N_@_0
               (FStar.Pervasives.Native.Mktuple5_@_5
                (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)))))))
           (FStar.Pervasives.Native.Mktuple5_@_3
            (FStar.RBMap.N_@_0
             (FStar.Pervasives.Native.Mktuple5_@_5
              (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)))))
           (FStar.Pervasives.Native.Mktuple5_@_4
            (FStar.RBMap.N_@_0
             (FStar.Pervasives.Native.Mktuple5_@_5
              (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)))))
           (FStar.RBMap.N
            @x0
            @x1
            (FStar.Pervasives.Native.Mktuple5
             U_zero
             U_zero
             U_zero
             U_zero
             U_zero
             FStar.RBMap.color
             (FStar.RBMap.t @x0 @x1)
             @x0
             @x1
             (FStar.RBMap.t @x0 @x1)
             FStar.RBMap.B@tok
             (FStar.Pervasives.Native.Mktuple5_@_5
              (FStar.RBMap.N_@_0
               (FStar.Pervasives.Native.Mktuple5_@_5
                (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)))))
             (FStar.Pervasives.Native.Mktuple5_@_3 @lb7)
             (FStar.Pervasives.Native.Mktuple5_@_4 @lb7)
             (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))))
         (ite
          (and
           (is-FStar.RBMap.B (FStar.Pervasives.Native.Mktuple5_@_1 @lb7))
           (is-FStar.RBMap.N (FStar.Pervasives.Native.Mktuple5_@_5 @lb7))
           (is-FStar.RBMap.R
            (FStar.Pervasives.Native.Mktuple5_@_1
             (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7))))
           (is-FStar.RBMap.N
            (FStar.Pervasives.Native.Mktuple5_@_5
             (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7))))
           (is-FStar.RBMap.R
            (FStar.Pervasives.Native.Mktuple5_@_1
             (FStar.RBMap.N_@_0
              (FStar.Pervasives.Native.Mktuple5_@_5
               (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))))))
          (FStar.RBMap.N
           @x0
           @x1
           (FStar.Pervasives.Native.Mktuple5
            U_zero
            U_zero
            U_zero
            U_zero
            U_zero
            FStar.RBMap.color
            (FStar.RBMap.t @x0 @x1)
            @x0
            @x1
            (FStar.RBMap.t @x0 @x1)
            FStar.RBMap.R@tok
            (FStar.RBMap.N
             @x0
             @x1
             (FStar.Pervasives.Native.Mktuple5
              U_zero
              U_zero
              U_zero
              U_zero
              U_zero
              FStar.RBMap.color
              (FStar.RBMap.t @x0 @x1)
              @x0
              @x1
              (FStar.RBMap.t @x0 @x1)
              FStar.RBMap.B@tok
              (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)
              (FStar.Pervasives.Native.Mktuple5_@_3 @lb7)
              (FStar.Pervasives.Native.Mktuple5_@_4 @lb7)
              (FStar.Pervasives.Native.Mktuple5_@_2
               (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))))
            (FStar.Pervasives.Native.Mktuple5_@_3
             (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))
            (FStar.Pervasives.Native.Mktuple5_@_4
             (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))
            (FStar.RBMap.N
             @x0
             @x1
             (FStar.Pervasives.Native.Mktuple5
              U_zero
              U_zero
              U_zero
              U_zero
              U_zero
              FStar.RBMap.color
              (FStar.RBMap.t @x0 @x1)
              @x0
              @x1
              (FStar.RBMap.t @x0 @x1)
              FStar.RBMap.B@tok
              (FStar.Pervasives.Native.Mktuple5_@_2
               (FStar.RBMap.N_@_0
                (FStar.Pervasives.Native.Mktuple5_@_5
                 (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))))
              (FStar.Pervasives.Native.Mktuple5_@_3
               (FStar.RBMap.N_@_0
                (FStar.Pervasives.Native.Mktuple5_@_5
                 (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))))
              (FStar.Pervasives.Native.Mktuple5_@_4
               (FStar.RBMap.N_@_0
                (FStar.Pervasives.Native.Mktuple5_@_5
                 (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))))
              (FStar.Pervasives.Native.Mktuple5_@_5
               (FStar.RBMap.N_@_0
                (FStar.Pervasives.Native.Mktuple5_@_5
                 (FStar.RBMap.N_@_0 (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))))))))
          (FStar.RBMap.N
           @x0
           @x1
           (FStar.Pervasives.Native.Mktuple5
            U_zero
            U_zero
            U_zero
            U_zero
            U_zero
            FStar.RBMap.color
            (FStar.RBMap.t @x0 @x1)
            @x0
            @x1
            (FStar.RBMap.t @x0 @x1)
            (FStar.Pervasives.Native.Mktuple5_@_1 @lb7)
            (FStar.Pervasives.Native.Mktuple5_@_2 @lb7)
            (FStar.Pervasives.Native.Mktuple5_@_3 @lb7)
            (FStar.Pervasives.Native.Mktuple5_@_4 @lb7)
            (FStar.Pervasives.Native.Mktuple5_@_5 @lb7)))))))))
    :pattern ((FStar.RBMap.balance @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_FStar.RBMap.balance))
  :named equation_FStar.RBMap.balance))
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
; fresh token
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Class.Eq.Raw.deq@tok @u0)))
    :pattern ((FStar.Class.Eq.Raw.deq@tok @u0))
    :qid fresh_token_FStar.Class.Eq.Raw.deq@tok))
  :named fresh_token_FStar.Class.Eq.Raw.deq@tok))
; fresh token
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Class.Ord.Raw.ord@tok @u0)))
    :pattern ((FStar.Class.Ord.Raw.ord@tok @u0))
    :qid fresh_token_FStar.Class.Ord.Raw.ord@tok))
  :named fresh_token_FStar.Class.Ord.Raw.ord@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Class.Eq.Raw.deq @u2 @x3))
     (and
      (is-FStar.Class.Eq.Raw.Mkdeq @x1)
      (= @u2 (FStar.Class.Eq.Raw.Mkdeq_@0 @x1))
      (= @x3 (FStar.Class.Eq.Raw.Mkdeq_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Class.Eq.Raw.deq @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Class.Eq.Raw.deq))
  :named fuel_guarded_inversion_FStar.Class.Eq.Raw.deq))
; inversion axiom
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Class.Ord.Raw.ord @u2 @x3))
     (and
      (is-FStar.Class.Ord.Raw.Mkord @x1)
      (= @u2 (FStar.Class.Ord.Raw.Mkord_@0 @x1))
      (= @x3 (FStar.Class.Ord.Raw.Mkord_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Class.Ord.Raw.ord @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Class.Ord.Raw.ord))
  :named fuel_guarded_inversion_FStar.Class.Ord.Raw.ord))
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
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! (and
   ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Class.Eq.Raw.deq@tok @u0))
     :pattern ((FStar.Class.Eq.Raw.deq@tok @u0))
     :qid kinding_FStar.Class.Eq.Raw.deq@tok))
   ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Class.Eq.Raw.deq @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Class.Eq.Raw.deq @u0 @x1))
     :qid kinding_FStar.Class.Eq.Raw.deq@tok.1)))
  :named kinding_FStar.Class.Eq.Raw.deq@tok))
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! (and
   ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Class.Ord.Raw.ord@tok @u0))
     :pattern ((FStar.Class.Ord.Raw.ord@tok @u0))
     :qid kinding_FStar.Class.Ord.Raw.ord@tok))
   ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Class.Ord.Raw.ord @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Class.Ord.Raw.ord @u0 @x1))
     :qid kinding_FStar.Class.Ord.Raw.ord@tok.1)))
  :named kinding_FStar.Class.Ord.Raw.ord@tok))
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (HasType FStar.Order.order (Tm_type U_zero)) :named kinding_FStar.Order.order@tok))
; kinding_Tm_arrow_27cc418849843b85d0602c792e95b965
;;; Fact-ids: Name FStar.Order.compare_option; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(80,34-80,66); use=FStar.Order.fst(80,22-81,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_27cc418849843b85d0602c792e95b965 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_27cc418849843b85d0602c792e95b965 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_27cc418849843b85d0602c792e95b965))
  :named kinding_Tm_arrow_27cc418849843b85d0602c792e95b965))
; kinding_Tm_arrow_89658856f370356e96101c71b04a880c
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_89658856f370356e96101c71b04a880c @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_89658856f370356e96101c71b04a880c @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_89658856f370356e96101c71b04a880c))
  :named kinding_Tm_arrow_89658856f370356e96101c71b04a880c))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Class.Eq.Raw.Mkdeq_@0 (FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2))
    :qid projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@0))
  :named projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Class.Eq.Raw.Mkdeq_@a (FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2))
    :qid projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@a))
  :named projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Class.Eq.Raw.Mkdeq_@eq (FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2))
    :qid projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@eq))
  :named projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@eq))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Class.Ord.Raw.Mkord_@0 (FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3)) @u0)
    :pattern ((FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Class.Ord.Raw.Mkord_@0))
  :named projection_inverse_FStar.Class.Ord.Raw.Mkord_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Class.Ord.Raw.Mkord_@a (FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3)) @x1)
    :pattern ((FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Class.Ord.Raw.Mkord_@a))
  :named projection_inverse_FStar.Class.Ord.Raw.Mkord_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Class.Ord.Raw.Mkord_@cmp (FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3)) @x3)
    :pattern ((FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Class.Ord.Raw.Mkord_@cmp))
  :named projection_inverse_FStar.Class.Ord.Raw.Mkord_@cmp))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Class.Ord.Raw.Mkord_@super (FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3)) @x2)
    :pattern ((FStar.Class.Ord.Raw.Mkord @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Class.Ord.Raw.Mkord_@super))
  :named projection_inverse_FStar.Class.Ord.Raw.Mkord_@super))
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
; subterm ordering
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3)
      (FStar.Class.Eq.Raw.deq @u1 @x4))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x3
       (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3)
       (FStar.Class.Eq.Raw.deq @u1 @x4)))
    :qid subterm_ordering_FStar.Class.Eq.Raw.Mkdeq))
  :named subterm_ordering_FStar.Class.Eq.Raw.Mkdeq))
; subterm ordering
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Class.Ord.Raw.Mkord @u1 @x2 @x3 @x4)
      (FStar.Class.Ord.Raw.ord @u1 @x5))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Class.Ord.Raw.Mkord @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Class.Ord.Raw.Mkord @u1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Class.Ord.Raw.Mkord @u1 @x2 @x3 @x4)
       (FStar.Class.Ord.Raw.ord @u1 @x5)))
    :qid subterm_ordering_FStar.Class.Ord.Raw.Mkord))
  :named subterm_ordering_FStar.Class.Ord.Raw.Mkord))
; name-token correspondence
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.Class.Eq.Raw.deq@tok @u0) @x1) (FStar.Class.Eq.Raw.deq @u0 @x1))
    :pattern ((ApplyTT (FStar.Class.Eq.Raw.deq@tok @u0) @x1))
    :pattern ((FStar.Class.Eq.Raw.deq @u0 @x1))
    :qid token_correspondence_FStar.Class.Eq.Raw.deq@tok))
  :named token_correspondence_FStar.Class.Eq.Raw.deq@tok))
; name-token correspondence
;;; Fact-ids: Name FStar.Class.Ord.Raw.ord; Namespace FStar.Class.Ord.Raw; Name FStar.Class.Ord.Raw.Mkord; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(8,6-8,9); use=FStar.Class.Ord.Raw.fsti(8,6-8,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.Class.Ord.Raw.ord@tok @u0) @x1) (FStar.Class.Ord.Raw.ord @u0 @x1))
    :pattern ((ApplyTT (FStar.Class.Ord.Raw.ord@tok @u0) @x1))
    :pattern ((FStar.Class.Ord.Raw.ord @u0 @x1))
    :qid token_correspondence_FStar.Class.Ord.Raw.ord@tok))
  :named token_correspondence_FStar.Class.Ord.Raw.ord@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Class.Ord.Raw.op_Greater_Question; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(16,6-16,7); use=FStar.Class.Ord.Raw.fsti(16,6-16,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Class.Ord.Raw.ord @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.Class.Ord.Raw.op_Greater_Question @u0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.Class.Ord.Raw.op_Greater_Question @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Class.Ord.Raw.op_Greater_Question))
  :named typing_FStar.Class.Ord.Raw.op_Greater_Question))
; free var typing
;;; Fact-ids: Name FStar.Class.Ord.Raw.op_Less_Question; Namespace FStar.Class.Ord.Raw
(assert
 (! ;; def=FStar.Class.Ord.Raw.fsti(15,5-15,7); use=FStar.Class.Ord.Raw.fsti(15,5-15,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Class.Ord.Raw.ord @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.Class.Ord.Raw.op_Less_Question @u0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.Class.Ord.Raw.op_Less_Question @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Class.Ord.Raw.op_Less_Question))
  :named typing_FStar.Class.Ord.Raw.op_Less_Question))
; free var typing
;;; Fact-ids: Name FStar.RBMap.balance; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(36,4-36,11); use=FStar.RBMap.fst(36,4-36,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 FStar.RBMap.color)
      (HasType @x3 (FStar.RBMap.t @x0 @x1))
      (HasType @x4 @x0)
      (HasType @x5 @x1)
      (HasType @x6 (FStar.RBMap.t @x0 @x1)))
     (HasType (FStar.RBMap.balance @x0 @x1 @x2 @x3 @x4 @x5 @x6) (FStar.RBMap.t @x0 @x1)))
    :pattern ((FStar.RBMap.balance @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.RBMap.balance))
  :named typing_FStar.RBMap.balance))
; free var typing
;;; Fact-ids: Name FStar.RBMap.uu___is_L; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(27,4-27,5); use=FStar.RBMap.fst(27,4-27,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (FStar.RBMap.t @x0 @x1)))
     (HasType (FStar.RBMap.uu___is_L @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.RBMap.uu___is_L @x0 @x1 @x2))
    :qid typing_FStar.RBMap.uu___is_L))
  :named typing_FStar.RBMap.uu___is_L))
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
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(50,16-56,12); use=FStar.RBMap.fst(50,16-56,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46))
  :named refinement_kinding_Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(50,16-56,12); use=FStar.RBMap.fst(50,16-56,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBMap.t @x2 @x3))
      ;; def=FStar.RBMap.fst(51,4-56,12); use=FStar.RBMap.fst(51,4-56,12)
      ;; def=FStar.RBMap.fst(51,4-56,12); use=FStar.RBMap.fst(51,4-56,12)
      (Valid
       ;; def=FStar.RBMap.fst(51,4-56,12); use=FStar.RBMap.fst(51,4-56,12)
       (Prims.precedes U_zero U_zero (FStar.RBMap.t @x2 @x3) (FStar.RBMap.t @x2 @x3) @x1 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46))
  :named refinement_interpretation_Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46))
; haseq for Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(50,16-56,12); use=FStar.RBMap.fst(50,16-56,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.RBMap.t @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46 @x0 @x1 @x2))))
    :qid haseqTm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46))
  :named haseqTm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46))

; s: t 'a 'b {s << s} -> r: t 'a 'b {N? r}
(declare-fun Tm_arrow_efe77b2803621f0c456b93c123df2630 (Term Term Term) Term)
; kinding_Tm_arrow_efe77b2803621f0c456b93c123df2630
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(50,16-56,12); use=FStar.RBMap.fst(50,16-56,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_efe77b2803621f0c456b93c123df2630 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_efe77b2803621f0c456b93c123df2630 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_efe77b2803621f0c456b93c123df2630))
  :named kinding_Tm_arrow_efe77b2803621f0c456b93c123df2630))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(50,16-56,12); use=FStar.RBMap.fst(50,16-56,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_efe77b2803621f0c456b93c123df2630 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_efe77b2803621f0c456b93c123df2630 @x2 @x3 @x4)))
    :qid FStar.RBMap_pre_typing_Tm_arrow_efe77b2803621f0c456b93c123df2630))
  :named FStar.RBMap_pre_typing_Tm_arrow_efe77b2803621f0c456b93c123df2630))
; interpretation_Tm_arrow_efe77b2803621f0c456b93c123df2630
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(50,16-56,12); use=FStar.RBMap.fst(50,16-56,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_efe77b2803621f0c456b93c123df2630 @x1 @x2 @x3))
     (and
      ;; def=FStar.RBMap.fst(50,16-56,12); use=FStar.RBMap.fst(50,16-56,12)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46 @x1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x1 @x2)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.RBMap_interpretation_Tm_arrow_efe77b2803621f0c456b93c123df2630.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_efe77b2803621f0c456b93c123df2630 @x1 @x2 @x3)))
    :qid FStar.RBMap_interpretation_Tm_arrow_efe77b2803621f0c456b93c123df2630))
  :named FStar.RBMap_interpretation_Tm_arrow_efe77b2803621f0c456b93c123df2630))










; Encoding query formula : forall ('a: Type0)
;   ('b: Type0)
;   (_: FStar.Class.Ord.Raw.ord 'a)
;   (x: 'a)
;   (vx: 'b)
;   (s: FStar.RBMap.t 'a 'b)
;   (s: FStar.RBMap.t 'a 'b)
;   (add': (s: FStar.RBMap.t 'a 'b {s << s} -> r: FStar.RBMap.t 'a 'b {N? r})).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (r: FStar.RBMap.t 'a 'b {N? r})).
;     (forall (x: r: FStar.RBMap.t 'a 'b {N? r}). {:pattern Prims.guard_free (k x)} k x) ==>
;     (~(L? s) /\ ~(N? s) ==> Prims.l_False) /\
;     (s == FStar.RBMap.L ==> N? (FStar.RBMap.N (FStar.RBMap.R, FStar.RBMap.L, x, vx, FStar.RBMap.L))) /\
;     (~(L? s) ==>
;       (forall (b: FStar.RBMap.color)
;           (b: FStar.RBMap.t 'a 'b)
;           (b: 'a)
;           (b: 'b)
;           (b: FStar.RBMap.t 'a 'b).
;           s == FStar.RBMap.N (b, b, b, b, b) ==>
;           (forall (k: Prims.pure_post (r: FStar.RBMap.t 'a 'b {N? r})).
;               (forall (x: r: FStar.RBMap.t 'a 'b {N? r}). {:pattern Prims.guard_free (k x)} k x) ==>
;               (x <? b == true ==>
;                 b << s /\
;                 (forall (any_result: FStar.RBMap.t 'a 'b).
;                     b == any_result ==>
;                     (forall (any_result: r: FStar.RBMap.t 'a 'b {N? r}).
;                         add' b == any_result ==>
;                         (forall (return_val: r: FStar.RBMap.t 'a 'b {N? r}).
;                             return_val == add' b ==>
;                             add' b == return_val ==>
;                             (forall (any_result: FStar.RBMap.t 'a 'b).
;                                 FStar.RBMap.balance b (add' b) b b b == any_result ==>
;                                 N? (FStar.RBMap.balance b (add' b) b b b)))))) /\
;               (~(x <? b = true) ==>
;                 (forall (b: Prims.bool).
;                     x <? b == b ==>
;                     (forall (k: Prims.pure_post (r: FStar.RBMap.t 'a 'b {N? r})).
;                         (forall (x: r: FStar.RBMap.t 'a 'b {N? r}).
;                             {:pattern Prims.guard_free (k x)}
;                             k x) ==>
;                         (x >? b == true ==>
;                           b << s /\
;                           (forall (any_result: FStar.RBMap.t 'a 'b).
;                               b == any_result ==>
;                               (forall (any_result: r: FStar.RBMap.t 'a 'b {N? r}).
;                                   add' b == any_result ==>
;                                   (forall (return_val: r: FStar.RBMap.t 'a 'b {N? r}).
;                                       return_val == add' b ==>
;                                       add' b == return_val ==>
;                                       (forall (any_result: FStar.RBMap.t 'a 'b).
;                                           FStar.RBMap.balance b b b b (add' b) == any_result ==>
;                                           N? (FStar.RBMap.balance b b b b (add' b))))))) /\
;                         (~(x >? b = true) ==> (forall (b: Prims.bool). x >? b == b ==> N? s))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let add’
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
       (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x0))
       (HasType @x3 @x0)
       (HasType @x4 @x1)
       (HasType @x5 (FStar.RBMap.t @x0 @x1))
       (HasType @x6 (FStar.RBMap.t @x0 @x1))
       (HasType @x7 (Tm_arrow_efe77b2803621f0c456b93c123df2630 @x0 @x1 @x6)))
      ;; def=FStar.RBMap.fst(49,61-58,20); use=FStar.RBMap.fst(49,61-58,20)
      (forall ((@x8 Term))
       (! (implies
         (and
          (HasType @x8 (Prims.pure_post U_zero (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(51,4-56,12)
          (forall ((@x9 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(51,4-56,12)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(51,4-56,12)
             (ApplyTT @x8 @x9))
            :pattern ((ApplyTT @x8 @x9))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(51,4-56,12)
         (and
          (implies
           ;; def=FStar.RBMap.fst(50,16-50,17); use=FStar.RBMap.fst(51,10-51,11)
           (and
            ;; def=FStar.RBMap.fst(50,16-50,17); use=FStar.RBMap.fst(51,10-51,11)
            (not
             ;; def=FStar.RBMap.fst(50,16-50,17); use=FStar.RBMap.fst(51,10-51,11)
             (BoxBool_proj_0 (FStar.RBMap.uu___is_L @x0 @x1 @x6)))
            ;; def=FStar.RBMap.fst(50,16-50,17); use=FStar.RBMap.fst(51,10-51,11)
            (not
             ;; def=FStar.RBMap.fst(50,16-50,17); use=FStar.RBMap.fst(51,10-51,11)
             (BoxBool_proj_0 (FStar.RBMap.uu___is_N @x0 @x1 @x6))))
           label_1)
          (implies
           ;; def=FStar.RBMap.fst(50,16-52,7); use=FStar.RBMap.fst(51,10-52,7)
           (= @x6 (FStar.RBMap.L @x0 @x1))
           ;; def=FStar.RBMap.fst(50,41-50,45); use=FStar.RBMap.fst(52,11-52,29)
           (or
            label_2
            ;; def=FStar.RBMap.fst(50,41-50,45); use=FStar.RBMap.fst(52,11-52,29)
            (BoxBool_proj_0
             (FStar.RBMap.uu___is_N
              @x0
              @x1
              (FStar.RBMap.N
               @x0
               @x1
               (FStar.Pervasives.Native.Mktuple5
                U_zero
                U_zero
                U_zero
                U_zero
                U_zero
                FStar.RBMap.color
                (FStar.RBMap.t @x0 @x1)
                @x0
                @x1
                (FStar.RBMap.t @x0 @x1)
                FStar.RBMap.R@tok
                (FStar.RBMap.L @x0 @x1)
                @x3
                @x4
                (FStar.RBMap.L @x0 @x1)))))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(51,4-56,12)
           (not
            ;; def=FStar.RBMap.fst(50,16-50,17); use=FStar.RBMap.fst(51,10-51,11)
            (BoxBool_proj_0 (FStar.RBMap.uu___is_L @x0 @x1 @x6)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(51,4-56,12)
           (forall ((@x9 Term))
            (! (implies
              (HasType @x9 FStar.RBMap.color)
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(51,4-56,12)
              (forall ((@x10 Term))
               (! (implies
                 (HasType @x10 (FStar.RBMap.t @x0 @x1))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(51,4-56,12)
                 (forall ((@x11 Term))
                  (! (implies
                    (HasType @x11 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(51,4-56,12)
                    (forall ((@x12 Term))
                     (! (implies
                       (HasType @x12 @x1)
                       ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(51,4-56,12)
                       (forall ((@x13 Term))
                        (! (implies
                          (and
                           (HasType @x13 (FStar.RBMap.t @x0 @x1))
                           ;; def=FStar.RBMap.fst(50,16-53,24); use=FStar.RBMap.fst(51,10-53,24)
                           (=
                            @x6
                            (FStar.RBMap.N
                             @x0
                             @x1
                             (FStar.Pervasives.Native.Mktuple5
                              U_zero
                              U_zero
                              U_zero
                              U_zero
                              U_zero
                              FStar.RBMap.color
                              (FStar.RBMap.t @x0 @x1)
                              @x0
                              @x1
                              (FStar.RBMap.t @x0 @x1)
                              @x9
                              @x10
                              @x11
                              @x12
                              @x13))))
                          ;; def=FStar.RBMap.fst(49,61-58,20); use=FStar.RBMap.fst(49,61-58,20)
                          (forall ((@x14 Term))
                           (! (implies
                             (and
                              (HasType
                               @x14
                               (Prims.pure_post
                                U_zero
                                (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1)))
                              ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(51,4-56,12)
                              (forall ((@x15 Term))
                               (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(51,4-56,12)
                                (Valid
                                 ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(51,4-56,12)
                                 (ApplyTT @x14 @x15))
                                :pattern ((ApplyTT @x14 @x15))
                                :qid @query.9)))
                             ;; def=Prims.fst(355,2-355,39); use=FStar.RBMap.fst(51,4-56,12)
                             (and
                              (implies
                               ;; def=FStar.RBMap.fst(54,9-54,15); use=FStar.RBMap.fst(54,9-54,15)
                               (=
                                (FStar.Class.Ord.Raw.op_Less_Question U_zero @x0 @x2 @x3 @x11)
                                (BoxBool true))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(51,4-56,12)
                               (and
                                ;; def=FStar.RBMap.fst(51,4-56,12); use=FStar.RBMap.fst(54,37-54,38)
                                (or
                                 label_3
                                 ;; def=FStar.RBMap.fst(51,4-56,12); use=FStar.RBMap.fst(54,37-54,38)
                                 (Valid
                                  ;; def=FStar.RBMap.fst(51,4-56,12); use=FStar.RBMap.fst(54,37-54,38)
                                  (Prims.precedes
                                   U_zero
                                   U_zero
                                   (FStar.RBMap.t @x0 @x1)
                                   (FStar.RBMap.t @x0 @x1)
                                   @x10
                                   @x6)))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(51,4-56,12)
                                (forall ((@x15 Term))
                                 (! (implies
                                   (and
                                    (HasType @x15 (FStar.RBMap.t @x0 @x1))
                                    ;; def=FStar.RBMap.fst(50,16-53,13); use=FStar.RBMap.fst(51,4-56,12)
                                    (= @x10 @x15))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(51,4-56,12)
                                   (forall ((@x16 Term))
                                    (! (implies
                                      (and
                                       (HasType
                                        @x16
                                        (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1))
                                       ;; def=FStar.RBMap.fst(50,29-54,39); use=FStar.RBMap.fst(51,4-56,12)
                                       (= (ApplyTT @x7 @x10) @x16))
                                      ;; def=Prims.fst(322,2-322,58); use=FStar.RBMap.fst(51,4-56,12)
                                      (forall ((@x17 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x17
                                           (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1))
                                          ;; def=Prims.fst(322,26-322,41); use=FStar.RBMap.fst(51,4-56,12)
                                          (= @x17 (ApplyTT @x7 @x10))
                                          ;; def=FStar.RBMap.fst(36,14-54,39); use=FStar.RBMap.fst(51,4-56,12)
                                          (= (ApplyTT @x7 @x10) @x17))
                                         ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(51,4-56,12)
                                         (forall ((@x18 Term))
                                          (! (implies
                                            (and
                                             (HasType @x18 (FStar.RBMap.t @x0 @x1))
                                             ;; def=FStar.RBMap.fst(50,29-54,46); use=FStar.RBMap.fst(51,4-56,12)
                                             (=
                                              (FStar.RBMap.balance
                                               @x0
                                               @x1
                                               @x9
                                               (ApplyTT @x7 @x10)
                                               @x11
                                               @x12
                                               @x13)
                                              @x18))
                                            ;; def=FStar.RBMap.fst(50,41-50,45); use=FStar.RBMap.fst(54,21-54,46)
                                            (or
                                             label_4
                                             ;; def=FStar.RBMap.fst(50,41-50,45); use=FStar.RBMap.fst(54,21-54,46)
                                             (BoxBool_proj_0
                                              (FStar.RBMap.uu___is_N
                                               @x0
                                               @x1
                                               (FStar.RBMap.balance
                                                @x0
                                                @x1
                                                @x9
                                                (ApplyTT @x7 @x10)
                                                @x11
                                                @x12
                                                @x13)))))
                                           :qid @query.13)))
                                        :qid @query.12)))
                                     :qid @query.11)))
                                  :qid @query.10))))
                              (implies
                               ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(51,4-56,12)
                               (not
                                ;; def=FStar.RBMap.fst(54,9-54,15); use=FStar.RBMap.fst(54,9-54,15)
                                (=
                                 (FStar.Class.Ord.Raw.op_Less_Question U_zero @x0 @x2 @x3 @x11)
                                 (BoxBool true)))
                               ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(51,4-56,12)
                               (forall ((@x15 Term))
                                (! (implies
                                  (and
                                   (HasType @x15 Prims.bool)
                                   ;; def=FStar.RBMap.fst(54,9-56,12); use=FStar.RBMap.fst(54,9-56,12)
                                   (=
                                    (FStar.Class.Ord.Raw.op_Less_Question U_zero @x0 @x2 @x3 @x11)
                                    @x15))
                                  ;; def=FStar.RBMap.fst(49,61-58,20); use=FStar.RBMap.fst(49,61-58,20)
                                  (forall ((@x16 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x16
                                       (Prims.pure_post
                                        U_zero
                                        (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1)))
                                      ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(51,4-56,12)
                                      (forall ((@x17 Term))
                                       (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(51,4-56,12)
                                        (Valid
                                         ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(51,4-56,12)
                                         (ApplyTT @x16 @x17))
                                        :pattern ((ApplyTT @x16 @x17))
                                        :qid @query.16)))
                                     ;; def=Prims.fst(355,2-355,39); use=FStar.RBMap.fst(51,4-56,12)
                                     (and
                                      (implies
                                       ;; def=FStar.RBMap.fst(55,14-55,20); use=FStar.RBMap.fst(55,14-55,20)
                                       (=
                                        (FStar.Class.Ord.Raw.op_Greater_Question
                                         U_zero
                                         @x0
                                         @x2
                                         @x3
                                         @x11)
                                        (BoxBool true))
                                       ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(51,4-56,12)
                                       (and
                                        ;; def=FStar.RBMap.fst(51,4-56,12); use=FStar.RBMap.fst(55,49-55,50)
                                        (or
                                         label_5
                                         ;; def=FStar.RBMap.fst(51,4-56,12); use=FStar.RBMap.fst(55,49-55,50)
                                         (Valid
                                          ;; def=FStar.RBMap.fst(51,4-56,12); use=FStar.RBMap.fst(55,49-55,50)
                                          (Prims.precedes
                                           U_zero
                                           U_zero
                                           (FStar.RBMap.t @x0 @x1)
                                           (FStar.RBMap.t @x0 @x1)
                                           @x13
                                           @x6)))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(51,4-56,12)
                                        (forall ((@x17 Term))
                                         (! (implies
                                           (and
                                            (HasType @x17 (FStar.RBMap.t @x0 @x1))
                                            ;; def=FStar.RBMap.fst(50,16-53,23); use=FStar.RBMap.fst(51,4-56,12)
                                            (= @x13 @x17))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(51,4-56,12)
                                           (forall ((@x18 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x18
                                                (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1))
                                               ;; def=FStar.RBMap.fst(50,29-55,51); use=FStar.RBMap.fst(51,4-56,12)
                                               (= (ApplyTT @x7 @x13) @x18))
                                              ;; def=Prims.fst(322,2-322,58); use=FStar.RBMap.fst(51,4-56,12)
                                              (forall ((@x19 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x19
                                                   (Tm_refine_7277e05eb52482ac72eb2f472cda1546
                                                    @x0
                                                    @x1))
                                                  ;; def=Prims.fst(322,26-322,41); use=FStar.RBMap.fst(51,4-56,12)
                                                  (= @x19 (ApplyTT @x7 @x13))
                                                  ;; def=FStar.RBMap.fst(36,21-55,51); use=FStar.RBMap.fst(51,4-56,12)
                                                  (= (ApplyTT @x7 @x13) @x19))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(51,4-56,12)
                                                 (forall ((@x20 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x20 (FStar.RBMap.t @x0 @x1))
                                                     ;; def=FStar.RBMap.fst(50,29-55,51); use=FStar.RBMap.fst(51,4-56,12)
                                                     (=
                                                      (FStar.RBMap.balance
                                                       @x0
                                                       @x1
                                                       @x9
                                                       @x10
                                                       @x11
                                                       @x12
                                                       (ApplyTT @x7 @x13))
                                                      @x20))
                                                    ;; def=FStar.RBMap.fst(50,41-50,45); use=FStar.RBMap.fst(55,26-55,51)
                                                    (or
                                                     label_6
                                                     ;; def=FStar.RBMap.fst(50,41-50,45); use=FStar.RBMap.fst(55,26-55,51)
                                                     (BoxBool_proj_0
                                                      (FStar.RBMap.uu___is_N
                                                       @x0
                                                       @x1
                                                       (FStar.RBMap.balance
                                                        @x0
                                                        @x1
                                                        @x9
                                                        @x10
                                                        @x11
                                                        @x12
                                                        (ApplyTT @x7 @x13))))))
                                                   :qid @query.20)))
                                                :qid @query.19)))
                                             :qid @query.18)))
                                          :qid @query.17))))
                                      (implies
                                       ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(51,4-56,12)
                                       (not
                                        ;; def=FStar.RBMap.fst(55,14-55,20); use=FStar.RBMap.fst(55,14-55,20)
                                        (=
                                         (FStar.Class.Ord.Raw.op_Greater_Question
                                          U_zero
                                          @x0
                                          @x2
                                          @x3
                                          @x11)
                                         (BoxBool true)))
                                       ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(51,4-56,12)
                                       (forall ((@x17 Term))
                                        (! (implies
                                          (and
                                           (HasType @x17 Prims.bool)
                                           ;; def=FStar.RBMap.fst(55,14-56,12); use=FStar.RBMap.fst(55,14-56,12)
                                           (=
                                            (FStar.Class.Ord.Raw.op_Greater_Question
                                             U_zero
                                             @x0
                                             @x2
                                             @x3
                                             @x11)
                                            @x17))
                                          ;; def=FStar.RBMap.fst(50,41-50,45); use=FStar.RBMap.fst(56,11-56,12)
                                          (or
                                           label_7
                                           ;; def=FStar.RBMap.fst(50,41-50,45); use=FStar.RBMap.fst(56,11-56,12)
                                           (BoxBool_proj_0 (FStar.RBMap.uu___is_N @x0 @x1 @x6))))
                                         :qid @query.21)))))
                                    :qid @query.15)))
                                 :qid @query.14)))))
                            :qid @query.8)))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4)))
             :qid @query.3)))))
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

; QUERY ID: (FStar.RBMap.add, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x0))
       (HasType @x3 @x0)
       (HasType @x4 @x1)
       (HasType @x5 (FStar.RBMap.t @x0 @x1))
       (HasType @x6 (FStar.RBMap.t @x0 @x1))
       (HasType @x7 (Tm_arrow_efe77b2803621f0c456b93c123df2630 @x0 @x1 @x6)))
      ;; def=FStar.RBMap.fst(49,61-58,20); use=FStar.RBMap.fst(49,61-58,20)
      (forall ((@x8 Term))
       (! (implies
         (and
          (HasType @x8 (Prims.pure_post U_zero (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(51,4-56,12)
          (forall ((@x9 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(51,4-56,12)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(51,4-56,12)
             (ApplyTT @x8 @x9))
            :pattern ((ApplyTT @x8 @x9))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(51,4-56,12)
         (and
          (implies
           ;; def=FStar.RBMap.fst(50,16-50,17); use=FStar.RBMap.fst(51,10-51,11)
           (and
            ;; def=FStar.RBMap.fst(50,16-50,17); use=FStar.RBMap.fst(51,10-51,11)
            (not
             ;; def=FStar.RBMap.fst(50,16-50,17); use=FStar.RBMap.fst(51,10-51,11)
             (BoxBool_proj_0 (FStar.RBMap.uu___is_L @x0 @x1 @x6)))
            ;; def=FStar.RBMap.fst(50,16-50,17); use=FStar.RBMap.fst(51,10-51,11)
            (not
             ;; def=FStar.RBMap.fst(50,16-50,17); use=FStar.RBMap.fst(51,10-51,11)
             (BoxBool_proj_0 (FStar.RBMap.uu___is_N @x0 @x1 @x6))))
           label_1)
          (implies
           ;; def=FStar.RBMap.fst(50,16-52,7); use=FStar.RBMap.fst(51,10-52,7)
           (= @x6 (FStar.RBMap.L @x0 @x1))
           ;; def=FStar.RBMap.fst(50,41-50,45); use=FStar.RBMap.fst(52,11-52,29)
           (or
            label_2
            ;; def=FStar.RBMap.fst(50,41-50,45); use=FStar.RBMap.fst(52,11-52,29)
            (BoxBool_proj_0
             (FStar.RBMap.uu___is_N
              @x0
              @x1
              (FStar.RBMap.N
               @x0
               @x1
               (FStar.Pervasives.Native.Mktuple5
                U_zero
                U_zero
                U_zero
                U_zero
                U_zero
                FStar.RBMap.color
                (FStar.RBMap.t @x0 @x1)
                @x0
                @x1
                (FStar.RBMap.t @x0 @x1)
                FStar.RBMap.R@tok
                (FStar.RBMap.L @x0 @x1)
                @x3
                @x4
                (FStar.RBMap.L @x0 @x1)))))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(51,4-56,12)
           (not
            ;; def=FStar.RBMap.fst(50,16-50,17); use=FStar.RBMap.fst(51,10-51,11)
            (BoxBool_proj_0 (FStar.RBMap.uu___is_L @x0 @x1 @x6)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(51,4-56,12)
           (forall ((@x9 Term))
            (! (implies
              (HasType @x9 FStar.RBMap.color)
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(51,4-56,12)
              (forall ((@x10 Term))
               (! (implies
                 (HasType @x10 (FStar.RBMap.t @x0 @x1))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(51,4-56,12)
                 (forall ((@x11 Term))
                  (! (implies
                    (HasType @x11 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(51,4-56,12)
                    (forall ((@x12 Term))
                     (! (implies
                       (HasType @x12 @x1)
                       ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(51,4-56,12)
                       (forall ((@x13 Term))
                        (! (implies
                          (and
                           (HasType @x13 (FStar.RBMap.t @x0 @x1))
                           ;; def=FStar.RBMap.fst(50,16-53,24); use=FStar.RBMap.fst(51,10-53,24)
                           (=
                            @x6
                            (FStar.RBMap.N
                             @x0
                             @x1
                             (FStar.Pervasives.Native.Mktuple5
                              U_zero
                              U_zero
                              U_zero
                              U_zero
                              U_zero
                              FStar.RBMap.color
                              (FStar.RBMap.t @x0 @x1)
                              @x0
                              @x1
                              (FStar.RBMap.t @x0 @x1)
                              @x9
                              @x10
                              @x11
                              @x12
                              @x13))))
                          ;; def=FStar.RBMap.fst(49,61-58,20); use=FStar.RBMap.fst(49,61-58,20)
                          (forall ((@x14 Term))
                           (! (implies
                             (and
                              (HasType
                               @x14
                               (Prims.pure_post
                                U_zero
                                (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1)))
                              ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(51,4-56,12)
                              (forall ((@x15 Term))
                               (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(51,4-56,12)
                                (Valid
                                 ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(51,4-56,12)
                                 (ApplyTT @x14 @x15))
                                :pattern ((ApplyTT @x14 @x15))
                                :qid @query.9)))
                             ;; def=Prims.fst(355,2-355,39); use=FStar.RBMap.fst(51,4-56,12)
                             (and
                              (implies
                               ;; def=FStar.RBMap.fst(54,9-54,15); use=FStar.RBMap.fst(54,9-54,15)
                               (=
                                (FStar.Class.Ord.Raw.op_Less_Question U_zero @x0 @x2 @x3 @x11)
                                (BoxBool true))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(51,4-56,12)
                               (and
                                ;; def=FStar.RBMap.fst(51,4-56,12); use=FStar.RBMap.fst(54,37-54,38)
                                (or
                                 label_3
                                 ;; def=FStar.RBMap.fst(51,4-56,12); use=FStar.RBMap.fst(54,37-54,38)
                                 (Valid
                                  ;; def=FStar.RBMap.fst(51,4-56,12); use=FStar.RBMap.fst(54,37-54,38)
                                  (Prims.precedes
                                   U_zero
                                   U_zero
                                   (FStar.RBMap.t @x0 @x1)
                                   (FStar.RBMap.t @x0 @x1)
                                   @x10
                                   @x6)))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(51,4-56,12)
                                (forall ((@x15 Term))
                                 (! (implies
                                   (and
                                    (HasType @x15 (FStar.RBMap.t @x0 @x1))
                                    ;; def=FStar.RBMap.fst(50,16-53,13); use=FStar.RBMap.fst(51,4-56,12)
                                    (= @x10 @x15))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(51,4-56,12)
                                   (forall ((@x16 Term))
                                    (! (implies
                                      (and
                                       (HasType
                                        @x16
                                        (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1))
                                       ;; def=FStar.RBMap.fst(50,29-54,39); use=FStar.RBMap.fst(51,4-56,12)
                                       (= (ApplyTT @x7 @x10) @x16))
                                      ;; def=Prims.fst(322,2-322,58); use=FStar.RBMap.fst(51,4-56,12)
                                      (forall ((@x17 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x17
                                           (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1))
                                          ;; def=Prims.fst(322,26-322,41); use=FStar.RBMap.fst(51,4-56,12)
                                          (= @x17 (ApplyTT @x7 @x10))
                                          ;; def=FStar.RBMap.fst(36,14-54,39); use=FStar.RBMap.fst(51,4-56,12)
                                          (= (ApplyTT @x7 @x10) @x17))
                                         ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(51,4-56,12)
                                         (forall ((@x18 Term))
                                          (! (implies
                                            (and
                                             (HasType @x18 (FStar.RBMap.t @x0 @x1))
                                             ;; def=FStar.RBMap.fst(50,29-54,46); use=FStar.RBMap.fst(51,4-56,12)
                                             (=
                                              (FStar.RBMap.balance
                                               @x0
                                               @x1
                                               @x9
                                               (ApplyTT @x7 @x10)
                                               @x11
                                               @x12
                                               @x13)
                                              @x18))
                                            ;; def=FStar.RBMap.fst(50,41-50,45); use=FStar.RBMap.fst(54,21-54,46)
                                            (or
                                             label_4
                                             ;; def=FStar.RBMap.fst(50,41-50,45); use=FStar.RBMap.fst(54,21-54,46)
                                             (BoxBool_proj_0
                                              (FStar.RBMap.uu___is_N
                                               @x0
                                               @x1
                                               (FStar.RBMap.balance
                                                @x0
                                                @x1
                                                @x9
                                                (ApplyTT @x7 @x10)
                                                @x11
                                                @x12
                                                @x13)))))
                                           :qid @query.13)))
                                        :qid @query.12)))
                                     :qid @query.11)))
                                  :qid @query.10))))
                              (implies
                               ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(51,4-56,12)
                               (not
                                ;; def=FStar.RBMap.fst(54,9-54,15); use=FStar.RBMap.fst(54,9-54,15)
                                (=
                                 (FStar.Class.Ord.Raw.op_Less_Question U_zero @x0 @x2 @x3 @x11)
                                 (BoxBool true)))
                               ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(51,4-56,12)
                               (forall ((@x15 Term))
                                (! (implies
                                  (and
                                   (HasType @x15 Prims.bool)
                                   ;; def=FStar.RBMap.fst(54,9-56,12); use=FStar.RBMap.fst(54,9-56,12)
                                   (=
                                    (FStar.Class.Ord.Raw.op_Less_Question U_zero @x0 @x2 @x3 @x11)
                                    @x15))
                                  ;; def=FStar.RBMap.fst(49,61-58,20); use=FStar.RBMap.fst(49,61-58,20)
                                  (forall ((@x16 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x16
                                       (Prims.pure_post
                                        U_zero
                                        (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1)))
                                      ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(51,4-56,12)
                                      (forall ((@x17 Term))
                                       (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(51,4-56,12)
                                        (Valid
                                         ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(51,4-56,12)
                                         (ApplyTT @x16 @x17))
                                        :pattern ((ApplyTT @x16 @x17))
                                        :qid @query.16)))
                                     ;; def=Prims.fst(355,2-355,39); use=FStar.RBMap.fst(51,4-56,12)
                                     (and
                                      (implies
                                       ;; def=FStar.RBMap.fst(55,14-55,20); use=FStar.RBMap.fst(55,14-55,20)
                                       (=
                                        (FStar.Class.Ord.Raw.op_Greater_Question
                                         U_zero
                                         @x0
                                         @x2
                                         @x3
                                         @x11)
                                        (BoxBool true))
                                       ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(51,4-56,12)
                                       (and
                                        ;; def=FStar.RBMap.fst(51,4-56,12); use=FStar.RBMap.fst(55,49-55,50)
                                        (or
                                         label_5
                                         ;; def=FStar.RBMap.fst(51,4-56,12); use=FStar.RBMap.fst(55,49-55,50)
                                         (Valid
                                          ;; def=FStar.RBMap.fst(51,4-56,12); use=FStar.RBMap.fst(55,49-55,50)
                                          (Prims.precedes
                                           U_zero
                                           U_zero
                                           (FStar.RBMap.t @x0 @x1)
                                           (FStar.RBMap.t @x0 @x1)
                                           @x13
                                           @x6)))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(51,4-56,12)
                                        (forall ((@x17 Term))
                                         (! (implies
                                           (and
                                            (HasType @x17 (FStar.RBMap.t @x0 @x1))
                                            ;; def=FStar.RBMap.fst(50,16-53,23); use=FStar.RBMap.fst(51,4-56,12)
                                            (= @x13 @x17))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(51,4-56,12)
                                           (forall ((@x18 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x18
                                                (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1))
                                               ;; def=FStar.RBMap.fst(50,29-55,51); use=FStar.RBMap.fst(51,4-56,12)
                                               (= (ApplyTT @x7 @x13) @x18))
                                              ;; def=Prims.fst(322,2-322,58); use=FStar.RBMap.fst(51,4-56,12)
                                              (forall ((@x19 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x19
                                                   (Tm_refine_7277e05eb52482ac72eb2f472cda1546
                                                    @x0
                                                    @x1))
                                                  ;; def=Prims.fst(322,26-322,41); use=FStar.RBMap.fst(51,4-56,12)
                                                  (= @x19 (ApplyTT @x7 @x13))
                                                  ;; def=FStar.RBMap.fst(36,21-55,51); use=FStar.RBMap.fst(51,4-56,12)
                                                  (= (ApplyTT @x7 @x13) @x19))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(51,4-56,12)
                                                 (forall ((@x20 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x20 (FStar.RBMap.t @x0 @x1))
                                                     ;; def=FStar.RBMap.fst(50,29-55,51); use=FStar.RBMap.fst(51,4-56,12)
                                                     (=
                                                      (FStar.RBMap.balance
                                                       @x0
                                                       @x1
                                                       @x9
                                                       @x10
                                                       @x11
                                                       @x12
                                                       (ApplyTT @x7 @x13))
                                                      @x20))
                                                    ;; def=FStar.RBMap.fst(50,41-50,45); use=FStar.RBMap.fst(55,26-55,51)
                                                    (or
                                                     label_6
                                                     ;; def=FStar.RBMap.fst(50,41-50,45); use=FStar.RBMap.fst(55,26-55,51)
                                                     (BoxBool_proj_0
                                                      (FStar.RBMap.uu___is_N
                                                       @x0
                                                       @x1
                                                       (FStar.RBMap.balance
                                                        @x0
                                                        @x1
                                                        @x9
                                                        @x10
                                                        @x11
                                                        @x12
                                                        (ApplyTT @x7 @x13))))))
                                                   :qid @query.20)))
                                                :qid @query.19)))
                                             :qid @query.18)))
                                          :qid @query.17))))
                                      (implies
                                       ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(51,4-56,12)
                                       (not
                                        ;; def=FStar.RBMap.fst(55,14-55,20); use=FStar.RBMap.fst(55,14-55,20)
                                        (=
                                         (FStar.Class.Ord.Raw.op_Greater_Question
                                          U_zero
                                          @x0
                                          @x2
                                          @x3
                                          @x11)
                                         (BoxBool true)))
                                       ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(51,4-56,12)
                                       (forall ((@x17 Term))
                                        (! (implies
                                          (and
                                           (HasType @x17 Prims.bool)
                                           ;; def=FStar.RBMap.fst(55,14-56,12); use=FStar.RBMap.fst(55,14-56,12)
                                           (=
                                            (FStar.Class.Ord.Raw.op_Greater_Question
                                             U_zero
                                             @x0
                                             @x2
                                             @x3
                                             @x11)
                                            @x17))
                                          ;; def=FStar.RBMap.fst(50,41-50,45); use=FStar.RBMap.fst(56,11-56,12)
                                          (or
                                           label_7
                                           ;; def=FStar.RBMap.fst(50,41-50,45); use=FStar.RBMap.fst(56,11-56,12)
                                           (BoxBool_proj_0 (FStar.RBMap.uu___is_N @x0 @x1 @x6))))
                                         :qid @query.21)))))
                                    :qid @query.15)))
                                 :qid @query.14)))))
                            :qid @query.8)))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4)))
             :qid @query.3)))))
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

; QUERY ID: (FStar.RBMap.add, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.RBMap.add (Term Term Term Term Term Term) Term)
; Inner let rec
(declare-fun inner_let_rec_FStar.RBMap_223 () Term)
; Equation for FStar.RBMap.add
;;; Fact-ids: Name FStar.RBMap.add; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(49,4-49,7); use=FStar.RBMap.fst(49,4-49,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.RBMap.add @x0 @x1 @x2 @x3 @x4 @x5) inner_let_rec_FStar.RBMap_223)
    :pattern ((FStar.RBMap.add @x0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.RBMap.add))
  :named equation_FStar.RBMap.add))
; free var typing
;;; Fact-ids: Name FStar.RBMap.add; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(49,4-49,7); use=FStar.RBMap.fst(49,4-49,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x3 @x0)
      (HasType @x4 @x1)
      (HasType @x5 (FStar.RBMap.t @x0 @x1)))
     (HasType (FStar.RBMap.add @x0 @x1 @x2 @x3 @x4 @x5) (FStar.RBMap.t @x0 @x1)))
    :pattern ((FStar.RBMap.add @x0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.RBMap.add))
  :named typing_FStar.RBMap.add))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: 'a -> _: 'b -> bool
(declare-fun Tm_arrow_5794a2862ffe4390814de299ea1f1d61 (Term Term) Term)
; kinding_Tm_arrow_5794a2862ffe4390814de299ea1f1d61
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(60,18-60,52); use=FStar.RBMap.fst(60,36-60,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_5794a2862ffe4390814de299ea1f1d61))
  :named kinding_Tm_arrow_5794a2862ffe4390814de299ea1f1d61))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(60,18-60,52); use=FStar.RBMap.fst(60,36-60,52)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x2 @x3)))
    :qid FStar.RBMap_pre_typing_Tm_arrow_5794a2862ffe4390814de299ea1f1d61))
  :named FStar.RBMap_pre_typing_Tm_arrow_5794a2862ffe4390814de299ea1f1d61))
; interpretation_Tm_arrow_5794a2862ffe4390814de299ea1f1d61
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(60,18-60,52); use=FStar.RBMap.fst(60,36-60,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x1 @x2))
     (and
      ;; def=FStar.RBMap.fst(60,18-60,52); use=FStar.RBMap.fst(60,36-60,52)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.RBMap_interpretation_Tm_arrow_5794a2862ffe4390814de299ea1f1d61.1))
      (IsTotFun @x0)
      ;; def=FStar.RBMap.fst(60,18-60,52); use=FStar.RBMap.fst(60,36-60,52)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.RBMap_interpretation_Tm_arrow_5794a2862ffe4390814de299ea1f1d61.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x1 @x2)))
    :qid FStar.RBMap_interpretation_Tm_arrow_5794a2862ffe4390814de299ea1f1d61))
  :named FStar.RBMap_interpretation_Tm_arrow_5794a2862ffe4390814de299ea1f1d61))
(declare-fun Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(61,19-65,66); use=FStar.RBMap.fst(61,19-65,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46))
  :named refinement_kinding_Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(61,19-65,66); use=FStar.RBMap.fst(61,19-65,66)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBMap.t @x2 @x3))
      ;; def=FStar.RBMap.fst(62,4-65,66); use=FStar.RBMap.fst(62,4-65,66)
      ;; def=FStar.RBMap.fst(62,4-65,66); use=FStar.RBMap.fst(62,4-65,66)
      (Valid
       ;; def=FStar.RBMap.fst(62,4-65,66); use=FStar.RBMap.fst(62,4-65,66)
       (Prims.precedes U_zero U_zero (FStar.RBMap.t @x2 @x3) (FStar.RBMap.t @x2 @x3) @x1 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46))
  :named refinement_interpretation_Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46))
; haseq for Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(61,19-65,66); use=FStar.RBMap.fst(61,19-65,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.RBMap.t @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46 @x0 @x1 @x2))))
    :qid haseqTm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46))
  :named haseqTm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46))
; acc: t 'a 'b -> m: t 'a 'b {m << m} -> Tot (t 'a 'b)
(declare-fun Tm_arrow_455bca9166f9e12e156e805325c3f9fc (Term Term Term) Term)
; kinding_Tm_arrow_455bca9166f9e12e156e805325c3f9fc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(61,19-65,66); use=FStar.RBMap.fst(61,19-65,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_455bca9166f9e12e156e805325c3f9fc @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_455bca9166f9e12e156e805325c3f9fc @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_455bca9166f9e12e156e805325c3f9fc))
  :named kinding_Tm_arrow_455bca9166f9e12e156e805325c3f9fc))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(61,19-65,66); use=FStar.RBMap.fst(61,19-65,66)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_455bca9166f9e12e156e805325c3f9fc @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_455bca9166f9e12e156e805325c3f9fc @x2 @x3 @x4)))
    :qid FStar.RBMap_pre_typing_Tm_arrow_455bca9166f9e12e156e805325c3f9fc))
  :named FStar.RBMap_pre_typing_Tm_arrow_455bca9166f9e12e156e805325c3f9fc))
; interpretation_Tm_arrow_455bca9166f9e12e156e805325c3f9fc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(61,19-65,66); use=FStar.RBMap.fst(61,19-65,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_455bca9166f9e12e156e805325c3f9fc @x1 @x2 @x3))
     (and
      ;; def=FStar.RBMap.fst(61,19-65,66); use=FStar.RBMap.fst(61,19-65,66)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.RBMap.t @x1 @x2))
          (HasType @x5 (Tm_refine_c10ad4ac3fd145ae1fa4034e4ab6dd46 @x1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) (FStar.RBMap.t @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.RBMap_interpretation_Tm_arrow_455bca9166f9e12e156e805325c3f9fc.1))
      (IsTotFun @x0)
      ;; def=FStar.RBMap.fst(61,19-65,66); use=FStar.RBMap.fst(61,19-65,66)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (FStar.RBMap.t @x1 @x2)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.RBMap_interpretation_Tm_arrow_455bca9166f9e12e156e805325c3f9fc.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_455bca9166f9e12e156e805325c3f9fc @x1 @x2 @x3)))
    :qid FStar.RBMap_interpretation_Tm_arrow_455bca9166f9e12e156e805325c3f9fc))
  :named FStar.RBMap_interpretation_Tm_arrow_455bca9166f9e12e156e805325c3f9fc))
; Encoding query formula : forall ('a: Type0)
;   ('b: Type0)
;   (_: FStar.Class.Ord.Raw.ord 'a)
;   (predicate: (_: 'a -> _: 'b -> Prims.bool))
;   (set: FStar.RBMap.t 'a 'b)
;   (acc: FStar.RBMap.t 'a 'b)
;   (m: FStar.RBMap.t 'a 'b)
;   (aux:
;   (acc: FStar.RBMap.t 'a 'b -> m: FStar.RBMap.t 'a 'b {m << m} -> Prims.Tot (FStar.RBMap.t 'a 'b))).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (FStar.RBMap.t 'a 'b)).
;     (forall (x: FStar.RBMap.t 'a 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;     (~(L? m) /\ ~(N? m) ==> Prims.l_False) /\
;     (~(L? m) ==>
;       (forall (b: FStar.RBMap.color)
;           (b: FStar.RBMap.t 'a 'b)
;           (b: 'a)
;           (b: 'b)
;           (b: FStar.RBMap.t 'a 'b).
;           m == FStar.RBMap.N (b, b, b, b, b) ==>
;           (forall (k: Prims.pure_post (FStar.RBMap.t 'a 'b)).
;               (forall (x: FStar.RBMap.t 'a 'b). {:pattern Prims.guard_free (k x)}
;                   ((match predicate b b with
;                       | true -> FStar.RBMap.add b b acc
;                       | _ -> acc) ==
;                     x ==>
;                     b << m /\
;                     (forall (any_result: FStar.RBMap.t 'a 'b).
;                         b == any_result ==>
;                         (forall (any_result: FStar.RBMap.t 'a 'b).
;                             aux (match predicate b b with
;                                 | true -> FStar.RBMap.add b b acc
;                                 | _ -> acc)
;                               b ==
;                             any_result ==>
;                             b << m))) ==>
;                   k x) ==>
;               (predicate b b == true ==> (forall (any_result: FStar.RBMap.t 'a 'b). k any_result)) /\
;               (~(predicate b b = true) ==>
;                 (forall (b: Prims.bool).
;                     predicate b b == b ==> (forall (any_result: FStar.RBMap.t 'a 'b). k any_result))
;               ))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let filter’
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
       (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x0))
       (HasType @x3 (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x0 @x1))
       (HasType @x4 (FStar.RBMap.t @x0 @x1))
       (HasType @x5 (FStar.RBMap.t @x0 @x1))
       (HasType @x6 (FStar.RBMap.t @x0 @x1))
       (HasType @x7 (Tm_arrow_455bca9166f9e12e156e805325c3f9fc @x0 @x1 @x6)))
      ;; def=FStar.RBMap.fst(60,79-66,23); use=FStar.RBMap.fst(60,79-66,23)
      (forall ((@x8 Term))
       (! (implies
         (and
          (HasType @x8 (Prims.pure_post U_zero (FStar.RBMap.t @x0 @x1)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(62,4-65,66)
          (forall ((@x9 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(62,4-65,66)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(62,4-65,66)
             (ApplyTT @x8 @x9))
            :pattern ((ApplyTT @x8 @x9))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(62,4-65,66)
         (and
          (implies
           ;; def=FStar.RBMap.fst(61,19-61,20); use=FStar.RBMap.fst(62,10-62,11)
           (and
            ;; def=FStar.RBMap.fst(61,19-61,20); use=FStar.RBMap.fst(62,10-62,11)
            (not
             ;; def=FStar.RBMap.fst(61,19-61,20); use=FStar.RBMap.fst(62,10-62,11)
             (BoxBool_proj_0 (FStar.RBMap.uu___is_L @x0 @x1 @x6)))
            ;; def=FStar.RBMap.fst(61,19-61,20); use=FStar.RBMap.fst(62,10-62,11)
            (not
             ;; def=FStar.RBMap.fst(61,19-61,20); use=FStar.RBMap.fst(62,10-62,11)
             (BoxBool_proj_0 (FStar.RBMap.uu___is_N @x0 @x1 @x6))))
           label_1)
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(62,4-65,66)
           (not
            ;; def=FStar.RBMap.fst(61,19-61,20); use=FStar.RBMap.fst(62,10-62,11)
            (BoxBool_proj_0 (FStar.RBMap.uu___is_L @x0 @x1 @x6)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(62,4-65,66)
           (forall ((@x9 Term))
            (! (implies
              (HasType @x9 FStar.RBMap.color)
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(62,4-65,66)
              (forall ((@x10 Term))
               (! (implies
                 (HasType @x10 (FStar.RBMap.t @x0 @x1))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(62,4-65,66)
                 (forall ((@x11 Term))
                  (! (implies
                    (HasType @x11 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(62,4-65,66)
                    (forall ((@x12 Term))
                     (! (implies
                       (HasType @x12 @x1)
                       ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(62,4-65,66)
                       (forall ((@x13 Term))
                        (! (implies
                          (and
                           (HasType @x13 (FStar.RBMap.t @x0 @x1))
                           ;; def=FStar.RBMap.fst(61,19-64,24); use=FStar.RBMap.fst(62,10-64,24)
                           (=
                            @x6
                            (FStar.RBMap.N
                             @x0
                             @x1
                             (FStar.Pervasives.Native.Mktuple5
                              U_zero
                              U_zero
                              U_zero
                              U_zero
                              U_zero
                              FStar.RBMap.color
                              (FStar.RBMap.t @x0 @x1)
                              @x0
                              @x1
                              (FStar.RBMap.t @x0 @x1)
                              @x9
                              @x10
                              @x11
                              @x12
                              @x13))))
                          ;; def=Prims.fst(368,4-368,99); use=FStar.RBMap.fst(62,4-65,66)
                          (forall ((@x14 Term))
                           (! (implies
                             (and
                              (HasType @x14 (Prims.pure_post U_zero (FStar.RBMap.t @x0 @x1)))
                              ;; def=Prims.fst(368,4-368,99); use=FStar.RBMap.fst(62,4-65,66)
                              (forall ((@x15 Term))
                               (! (implies
                                 (implies
                                  ;; def=FStar.RBMap.fst(61,15-65,61); use=FStar.RBMap.fst(62,4-65,66)
                                  (=
                                   (let ((@lb16 (ApplyTT (ApplyTT @x3 @x11) @x12)))
                                    (ite
                                     (= @lb16 (BoxBool true))
                                     (FStar.RBMap.add @x0 @x1 @x2 @x11 @x12 @x5)
                                     @x5))
                                   @x15)
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(62,4-65,66)
                                  (and
                                   ;; def=FStar.RBMap.fst(62,4-65,66); use=FStar.RBMap.fst(65,62-65,63)
                                   (or
                                    label_2
                                    ;; def=FStar.RBMap.fst(62,4-65,66); use=FStar.RBMap.fst(65,62-65,63)
                                    (Valid
                                     ;; def=FStar.RBMap.fst(62,4-65,66); use=FStar.RBMap.fst(65,62-65,63)
                                     (Prims.precedes
                                      U_zero
                                      U_zero
                                      (FStar.RBMap.t @x0 @x1)
                                      (FStar.RBMap.t @x0 @x1)
                                      @x10
                                      @x6)))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(62,4-65,66)
                                   (forall ((@x16 Term))
                                    (! (implies
                                      (and
                                       (HasType @x16 (FStar.RBMap.t @x0 @x1))
                                       ;; def=FStar.RBMap.fst(61,19-64,13); use=FStar.RBMap.fst(62,4-65,66)
                                       (= @x10 @x16))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(62,4-65,66)
                                      (forall ((@x17 Term))
                                       (! (implies
                                         (and
                                          (HasType @x17 (FStar.RBMap.t @x0 @x1))
                                          ;; def=FStar.RBMap.fst(61,15-65,64); use=FStar.RBMap.fst(62,4-65,66)
                                          (=
                                           (ApplyTT
                                            (ApplyTT
                                             @x7
                                             (let ((@lb18 (ApplyTT (ApplyTT @x3 @x11) @x12)))
                                              (ite
                                               (= @lb18 (BoxBool true))
                                               (FStar.RBMap.add @x0 @x1 @x2 @x11 @x12 @x5)
                                               @x5)))
                                            @x10)
                                           @x17))
                                         ;; def=FStar.RBMap.fst(62,4-65,66); use=FStar.RBMap.fst(65,65-65,66)
                                         (or
                                          label_3
                                          ;; def=FStar.RBMap.fst(62,4-65,66); use=FStar.RBMap.fst(65,65-65,66)
                                          (Valid
                                           ;; def=FStar.RBMap.fst(62,4-65,66); use=FStar.RBMap.fst(65,65-65,66)
                                           (Prims.precedes
                                            U_zero
                                            U_zero
                                            (FStar.RBMap.t @x0 @x1)
                                            (FStar.RBMap.t @x0 @x1)
                                            @x13
                                            @x6))))
                                        :qid @query.11)))
                                     :qid @query.10))))
                                 ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(62,4-65,66)
                                 (Valid
                                  ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(62,4-65,66)
                                  (ApplyTT @x14 @x15)))
                                :weight 0
                                :pattern ((ApplyTT @x14 @x15))
                                :qid @query.9)))
                             ;; def=Prims.fst(355,2-355,39); use=FStar.RBMap.fst(62,4-65,66)
                             (and
                              (implies
                               ;; def=FStar.RBMap.fst(65,19-65,33); use=FStar.RBMap.fst(65,19-65,33)
                               (= (ApplyTT (ApplyTT @x3 @x11) @x12) (BoxBool true))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(62,4-65,66)
                               (forall ((@x15 Term))
                                (! (implies
                                  (HasType @x15 (FStar.RBMap.t @x0 @x1))
                                  ;; def=Prims.fst(419,90-419,102); use=FStar.RBMap.fst(62,4-65,66)
                                  (Valid
                                   ;; def=Prims.fst(419,90-419,102); use=FStar.RBMap.fst(62,4-65,66)
                                   (ApplyTT @x14 @x15)))
                                 :qid @query.12)))
                              (implies
                               ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(62,4-65,66)
                               (not
                                ;; def=FStar.RBMap.fst(65,19-65,33); use=FStar.RBMap.fst(65,19-65,33)
                                (= (ApplyTT (ApplyTT @x3 @x11) @x12) (BoxBool true)))
                               ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(62,4-65,66)
                               (forall ((@x15 Term))
                                (! (implies
                                  (and
                                   (HasType @x15 Prims.bool)
                                   ;; def=FStar.RBMap.fst(65,19-65,60); use=FStar.RBMap.fst(65,19-65,60)
                                   (= (ApplyTT (ApplyTT @x3 @x11) @x12) @x15))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(62,4-65,66)
                                  (forall ((@x16 Term))
                                   (! (implies
                                     (HasType @x16 (FStar.RBMap.t @x0 @x1))
                                     ;; def=Prims.fst(419,90-419,102); use=FStar.RBMap.fst(62,4-65,66)
                                     (Valid
                                      ;; def=Prims.fst(419,90-419,102); use=FStar.RBMap.fst(62,4-65,66)
                                      (ApplyTT @x14 @x16)))
                                    :qid @query.14)))
                                 :qid @query.13)))))
                            :qid @query.8)))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4)))
             :qid @query.3)))))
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

; QUERY ID: (FStar.RBMap.filter, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x0))
       (HasType @x3 (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x0 @x1))
       (HasType @x4 (FStar.RBMap.t @x0 @x1))
       (HasType @x5 (FStar.RBMap.t @x0 @x1))
       (HasType @x6 (FStar.RBMap.t @x0 @x1))
       (HasType @x7 (Tm_arrow_455bca9166f9e12e156e805325c3f9fc @x0 @x1 @x6)))
      ;; def=FStar.RBMap.fst(60,79-66,23); use=FStar.RBMap.fst(60,79-66,23)
      (forall ((@x8 Term))
       (! (implies
         (and
          (HasType @x8 (Prims.pure_post U_zero (FStar.RBMap.t @x0 @x1)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(62,4-65,66)
          (forall ((@x9 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(62,4-65,66)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(62,4-65,66)
             (ApplyTT @x8 @x9))
            :pattern ((ApplyTT @x8 @x9))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(62,4-65,66)
         (and
          (implies
           ;; def=FStar.RBMap.fst(61,19-61,20); use=FStar.RBMap.fst(62,10-62,11)
           (and
            ;; def=FStar.RBMap.fst(61,19-61,20); use=FStar.RBMap.fst(62,10-62,11)
            (not
             ;; def=FStar.RBMap.fst(61,19-61,20); use=FStar.RBMap.fst(62,10-62,11)
             (BoxBool_proj_0 (FStar.RBMap.uu___is_L @x0 @x1 @x6)))
            ;; def=FStar.RBMap.fst(61,19-61,20); use=FStar.RBMap.fst(62,10-62,11)
            (not
             ;; def=FStar.RBMap.fst(61,19-61,20); use=FStar.RBMap.fst(62,10-62,11)
             (BoxBool_proj_0 (FStar.RBMap.uu___is_N @x0 @x1 @x6))))
           label_1)
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(62,4-65,66)
           (not
            ;; def=FStar.RBMap.fst(61,19-61,20); use=FStar.RBMap.fst(62,10-62,11)
            (BoxBool_proj_0 (FStar.RBMap.uu___is_L @x0 @x1 @x6)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(62,4-65,66)
           (forall ((@x9 Term))
            (! (implies
              (HasType @x9 FStar.RBMap.color)
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(62,4-65,66)
              (forall ((@x10 Term))
               (! (implies
                 (HasType @x10 (FStar.RBMap.t @x0 @x1))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(62,4-65,66)
                 (forall ((@x11 Term))
                  (! (implies
                    (HasType @x11 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(62,4-65,66)
                    (forall ((@x12 Term))
                     (! (implies
                       (HasType @x12 @x1)
                       ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(62,4-65,66)
                       (forall ((@x13 Term))
                        (! (implies
                          (and
                           (HasType @x13 (FStar.RBMap.t @x0 @x1))
                           ;; def=FStar.RBMap.fst(61,19-64,24); use=FStar.RBMap.fst(62,10-64,24)
                           (=
                            @x6
                            (FStar.RBMap.N
                             @x0
                             @x1
                             (FStar.Pervasives.Native.Mktuple5
                              U_zero
                              U_zero
                              U_zero
                              U_zero
                              U_zero
                              FStar.RBMap.color
                              (FStar.RBMap.t @x0 @x1)
                              @x0
                              @x1
                              (FStar.RBMap.t @x0 @x1)
                              @x9
                              @x10
                              @x11
                              @x12
                              @x13))))
                          ;; def=Prims.fst(368,4-368,99); use=FStar.RBMap.fst(62,4-65,66)
                          (forall ((@x14 Term))
                           (! (implies
                             (and
                              (HasType @x14 (Prims.pure_post U_zero (FStar.RBMap.t @x0 @x1)))
                              ;; def=Prims.fst(368,4-368,99); use=FStar.RBMap.fst(62,4-65,66)
                              (forall ((@x15 Term))
                               (! (implies
                                 (implies
                                  ;; def=FStar.RBMap.fst(61,15-65,61); use=FStar.RBMap.fst(62,4-65,66)
                                  (=
                                   (let ((@lb16 (ApplyTT (ApplyTT @x3 @x11) @x12)))
                                    (ite
                                     (= @lb16 (BoxBool true))
                                     (FStar.RBMap.add @x0 @x1 @x2 @x11 @x12 @x5)
                                     @x5))
                                   @x15)
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(62,4-65,66)
                                  (and
                                   ;; def=FStar.RBMap.fst(62,4-65,66); use=FStar.RBMap.fst(65,62-65,63)
                                   (or
                                    label_2
                                    ;; def=FStar.RBMap.fst(62,4-65,66); use=FStar.RBMap.fst(65,62-65,63)
                                    (Valid
                                     ;; def=FStar.RBMap.fst(62,4-65,66); use=FStar.RBMap.fst(65,62-65,63)
                                     (Prims.precedes
                                      U_zero
                                      U_zero
                                      (FStar.RBMap.t @x0 @x1)
                                      (FStar.RBMap.t @x0 @x1)
                                      @x10
                                      @x6)))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(62,4-65,66)
                                   (forall ((@x16 Term))
                                    (! (implies
                                      (and
                                       (HasType @x16 (FStar.RBMap.t @x0 @x1))
                                       ;; def=FStar.RBMap.fst(61,19-64,13); use=FStar.RBMap.fst(62,4-65,66)
                                       (= @x10 @x16))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(62,4-65,66)
                                      (forall ((@x17 Term))
                                       (! (implies
                                         (and
                                          (HasType @x17 (FStar.RBMap.t @x0 @x1))
                                          ;; def=FStar.RBMap.fst(61,15-65,64); use=FStar.RBMap.fst(62,4-65,66)
                                          (=
                                           (ApplyTT
                                            (ApplyTT
                                             @x7
                                             (let ((@lb18 (ApplyTT (ApplyTT @x3 @x11) @x12)))
                                              (ite
                                               (= @lb18 (BoxBool true))
                                               (FStar.RBMap.add @x0 @x1 @x2 @x11 @x12 @x5)
                                               @x5)))
                                            @x10)
                                           @x17))
                                         ;; def=FStar.RBMap.fst(62,4-65,66); use=FStar.RBMap.fst(65,65-65,66)
                                         (or
                                          label_3
                                          ;; def=FStar.RBMap.fst(62,4-65,66); use=FStar.RBMap.fst(65,65-65,66)
                                          (Valid
                                           ;; def=FStar.RBMap.fst(62,4-65,66); use=FStar.RBMap.fst(65,65-65,66)
                                           (Prims.precedes
                                            U_zero
                                            U_zero
                                            (FStar.RBMap.t @x0 @x1)
                                            (FStar.RBMap.t @x0 @x1)
                                            @x13
                                            @x6))))
                                        :qid @query.11)))
                                     :qid @query.10))))
                                 ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(62,4-65,66)
                                 (Valid
                                  ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(62,4-65,66)
                                  (ApplyTT @x14 @x15)))
                                :weight 0
                                :pattern ((ApplyTT @x14 @x15))
                                :qid @query.9)))
                             ;; def=Prims.fst(355,2-355,39); use=FStar.RBMap.fst(62,4-65,66)
                             (and
                              (implies
                               ;; def=FStar.RBMap.fst(65,19-65,33); use=FStar.RBMap.fst(65,19-65,33)
                               (= (ApplyTT (ApplyTT @x3 @x11) @x12) (BoxBool true))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(62,4-65,66)
                               (forall ((@x15 Term))
                                (! (implies
                                  (HasType @x15 (FStar.RBMap.t @x0 @x1))
                                  ;; def=Prims.fst(419,90-419,102); use=FStar.RBMap.fst(62,4-65,66)
                                  (Valid
                                   ;; def=Prims.fst(419,90-419,102); use=FStar.RBMap.fst(62,4-65,66)
                                   (ApplyTT @x14 @x15)))
                                 :qid @query.12)))
                              (implies
                               ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(62,4-65,66)
                               (not
                                ;; def=FStar.RBMap.fst(65,19-65,33); use=FStar.RBMap.fst(65,19-65,33)
                                (= (ApplyTT (ApplyTT @x3 @x11) @x12) (BoxBool true)))
                               ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(62,4-65,66)
                               (forall ((@x15 Term))
                                (! (implies
                                  (and
                                   (HasType @x15 Prims.bool)
                                   ;; def=FStar.RBMap.fst(65,19-65,60); use=FStar.RBMap.fst(65,19-65,60)
                                   (= (ApplyTT (ApplyTT @x3 @x11) @x12) @x15))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(62,4-65,66)
                                  (forall ((@x16 Term))
                                   (! (implies
                                     (HasType @x16 (FStar.RBMap.t @x0 @x1))
                                     ;; def=Prims.fst(419,90-419,102); use=FStar.RBMap.fst(62,4-65,66)
                                     (Valid
                                      ;; def=Prims.fst(419,90-419,102); use=FStar.RBMap.fst(62,4-65,66)
                                      (ApplyTT @x14 @x16)))
                                    :qid @query.14)))
                                 :qid @query.13)))))
                            :qid @query.8)))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4)))
             :qid @query.3)))))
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

; QUERY ID: (FStar.RBMap.filter, 1)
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
 FStar.Pervasives.Native.__proj__Mktuple5__item___2
 (Universe Universe Universe Universe Universe Term Term Term Term Term Term)
 Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.RBMap.__proj__N__item___0 (Term Term Term) Term)
(declare-fun FStar.RBMap.is_empty (Term Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.RBMap.is_empty
;;; Fact-ids: Name FStar.RBMap.is_empty; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(34,4-34,12); use=FStar.RBMap.fst(34,4-34,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.RBMap.is_empty @x0 @x1 @x2) (FStar.RBMap.uu___is_L @x0 @x1 @x2))
    :pattern ((FStar.RBMap.is_empty @x0 @x1 @x2))
    :qid equation_FStar.RBMap.is_empty))
  :named equation_FStar.RBMap.is_empty))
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,25-65,27); use=FStar.Pervasives.Native.fst(65,25-65,27)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple5__item___2
      @u0
      @u1
      @u2
      @u3
      @u4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10)
     (FStar.Pervasives.Native.Mktuple5_@_2 @x10))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___2
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple5_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple5_@_2))
; Projector equation
;;; Fact-ids: Name FStar.RBMap.__proj__N__item___0; Namespace FStar.RBMap
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.RBMap.__proj__N__item___0 @x0 @x1 @x2) (FStar.RBMap.N_@_0 @x2))
    :pattern ((FStar.RBMap.__proj__N__item___0 @x0 @x1 @x2))
    :qid proj_equation_FStar.RBMap.N_@_0))
  :named proj_equation_FStar.RBMap.N_@_0))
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
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,25-65,27); use=FStar.Pervasives.Native.fst(65,25-65,27)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (implies
     (and
      (HasType @x5 (Tm_type @u0))
      (HasType @x6 (Tm_type @u1))
      (HasType @x7 (Tm_type @u2))
      (HasType @x8 (Tm_type @u3))
      (HasType @x9 (Tm_type @u4))
      (HasType @x10 (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple5__item___2
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10)
      @x6))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___2
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple5__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple5__item___2))
; free var typing
;;; Fact-ids: Name FStar.RBMap.__proj__N__item___0; Namespace FStar.RBMap
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (Tm_refine_7277e05eb52482ac72eb2f472cda1546 @x0 @x1)))
     (HasType
      (FStar.RBMap.__proj__N__item___0 @x0 @x1 @x2)
      (FStar.Pervasives.Native.tuple5
       U_zero
       U_zero
       U_zero
       U_zero
       U_zero
       FStar.RBMap.color
       (FStar.RBMap.t @x0 @x1)
       @x0
       @x1
       (FStar.RBMap.t @x0 @x1))))
    :pattern ((FStar.RBMap.__proj__N__item___0 @x0 @x1 @x2))
    :qid typing_FStar.RBMap.__proj__N__item___0))
  :named typing_FStar.RBMap.__proj__N__item___0))
; free var typing
;;; Fact-ids: Name FStar.RBMap.is_empty; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(34,4-34,12); use=FStar.RBMap.fst(34,4-34,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (FStar.RBMap.t @x0 @x1)))
     (HasType (FStar.RBMap.is_empty @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.RBMap.is_empty @x0 @x1 @x2))
    :qid typing_FStar.RBMap.is_empty))
  :named typing_FStar.RBMap.is_empty))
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
(push) ;; push{1
; a : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_0 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_0
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_0 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_0))
; b : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_1 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_1
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_1 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_1))
; uu___2 : FStar.Class.Ord.Raw.ord a (FStar.Class.Ord.Raw.ord a)
(declare-fun x_d9583e64aa7f9ce262d15ee355506c4e_2 () Term)
; binder_x_d9583e64aa7f9ce262d15ee355506c4e_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_d9583e64aa7f9ce262d15ee355506c4e_2
   (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_d9583e64aa7f9ce262d15ee355506c4e_2))
; m : m: FStar.RBMap.t a b {Prims.op_Negation (FStar.RBMap.is_empty m)} (m: FStar.RBMap.t a b {Prims.op_Negation (FStar.RBMap.is_empty m)})
(declare-fun x_8cee9ca3b9da49e9d562782543c5275a_3 () Term)
(declare-fun Tm_refine_fe3899e3d5e8c648509bbfdfd6f38599 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_fe3899e3d5e8c648509bbfdfd6f38599 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_fe3899e3d5e8c648509bbfdfd6f38599))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(68,38-68,67); use=FStar.RBMap.fst(68,38-68,67)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_fe3899e3d5e8c648509bbfdfd6f38599)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1))
      (not
       (BoxBool_proj_0
        (FStar.RBMap.is_empty
         x_f9b4393cc603a1faf096d292b75c2298_0
         x_f9b4393cc603a1faf096d292b75c2298_1
         @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_fe3899e3d5e8c648509bbfdfd6f38599))
    :qid refinement_interpretation_Tm_refine_fe3899e3d5e8c648509bbfdfd6f38599))
  :named refinement_interpretation_Tm_refine_fe3899e3d5e8c648509bbfdfd6f38599))
; haseq for Tm_refine_fe3899e3d5e8c648509bbfdfd6f38599
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_fe3899e3d5e8c648509bbfdfd6f38599))
   (Valid
    (Prims.hasEq
     U_zero
     (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1))))
  :named haseqTm_refine_fe3899e3d5e8c648509bbfdfd6f38599))
; binder_x_8cee9ca3b9da49e9d562782543c5275a_3
;;; Fact-ids: 
(assert
 (! (HasType x_8cee9ca3b9da49e9d562782543c5275a_3 Tm_refine_fe3899e3d5e8c648509bbfdfd6f38599)
  :named binder_x_8cee9ca3b9da49e9d562782543c5275a_3))
(declare-fun Tm_refine_7ef62e04025bd3ed582796634bfdf999 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(68,28-73,26); use=FStar.RBMap.fst(68,28-73,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7ef62e04025bd3ed582796634bfdf999 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7ef62e04025bd3ed582796634bfdf999 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7ef62e04025bd3ed582796634bfdf999))
  :named refinement_kinding_Tm_refine_7ef62e04025bd3ed582796634bfdf999))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(68,28-73,26); use=FStar.RBMap.fst(68,28-73,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7ef62e04025bd3ed582796634bfdf999 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBMap.t @x2 @x3))
      (not (BoxBool_proj_0 (FStar.RBMap.is_empty @x2 @x3 @x1)))
      ;; def=FStar.RBMap.fst(68,28-73,26); use=FStar.RBMap.fst(68,28-73,26)
      ;; def=FStar.RBMap.fst(68,28-73,26); use=FStar.RBMap.fst(68,28-73,26)
      (or
       ;; def=FStar.RBMap.fst(69,2-73,26); use=FStar.RBMap.fst(69,2-73,26)
       (Valid
        ;; def=FStar.RBMap.fst(69,2-73,26); use=FStar.RBMap.fst(69,2-73,26)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.Class.Ord.Raw.ord U_zero @x2)
         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
         @x4
         x_d9583e64aa7f9ce262d15ee355506c4e_2))
       ;; def=FStar.RBMap.fst(68,28-73,26); use=FStar.RBMap.fst(68,28-73,26)
       (and
        ;; def=FStar.RBMap.fst(68,28-68,34); use=FStar.RBMap.fst(68,28-68,34)
        (Valid
         ;; def=FStar.RBMap.fst(68,28-68,34); use=FStar.RBMap.fst(68,28-68,34)
         (Prims.op_Equals_Equals_Equals
          U_zero
          (FStar.Class.Ord.Raw.ord U_zero @x2)
          (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
          @x4
          x_d9583e64aa7f9ce262d15ee355506c4e_2))
        ;; def=FStar.RBMap.fst(69,2-73,26); use=FStar.RBMap.fst(69,2-73,26)
        (Valid
         ;; def=FStar.RBMap.fst(69,2-73,26); use=FStar.RBMap.fst(69,2-73,26)
         (Prims.precedes
          U_zero
          U_zero
          (FStar.RBMap.t @x2 @x3)
          (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
          @x1
          x_8cee9ca3b9da49e9d562782543c5275a_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7ef62e04025bd3ed582796634bfdf999 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7ef62e04025bd3ed582796634bfdf999))
  :named refinement_interpretation_Tm_refine_7ef62e04025bd3ed582796634bfdf999))
; haseq for Tm_refine_7ef62e04025bd3ed582796634bfdf999
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(68,28-73,26); use=FStar.RBMap.fst(68,28-73,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7ef62e04025bd3ed582796634bfdf999 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.RBMap.t @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7ef62e04025bd3ed582796634bfdf999 @x0 @x1 @x2))))
    :qid haseqTm_refine_7ef62e04025bd3ed582796634bfdf999))
  :named haseqTm_refine_7ef62e04025bd3ed582796634bfdf999))
(declare-fun FStar.RBMap.extract_min (Term Term Term Term) Term)

; {| _: ord a |} -> m: (m: t a b {op_Negation (is_empty m)}){_ << _ \/ _ === _ /\ m << m}   -> t a b & (a & b)
(declare-fun Tm_arrow_2cc64a93e5e698461a10de5634d9170b () Term)
; kinding_Tm_arrow_2cc64a93e5e698461a10de5634d9170b
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_2cc64a93e5e698461a10de5634d9170b (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_2cc64a93e5e698461a10de5634d9170b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(68,28-73,26); use=FStar.RBMap.fst(68,8-73,26)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_2cc64a93e5e698461a10de5634d9170b)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_2cc64a93e5e698461a10de5634d9170b))
    :qid FStar.RBMap_pre_typing_Tm_arrow_2cc64a93e5e698461a10de5634d9170b))
  :named FStar.RBMap_pre_typing_Tm_arrow_2cc64a93e5e698461a10de5634d9170b))
; interpretation_Tm_arrow_2cc64a93e5e698461a10de5634d9170b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(68,28-73,26); use=FStar.RBMap.fst(68,8-73,26)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2cc64a93e5e698461a10de5634d9170b)
     (and
      ;; def=FStar.RBMap.fst(68,28-73,26); use=FStar.RBMap.fst(68,8-73,26)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x4 (Tm_refine_7ef62e04025bd3ed582796634bfdf999 @x1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4)
          (FStar.Pervasives.Native.tuple2
           U_zero
           U_zero
           (FStar.RBMap.t @x1 @x2)
           (FStar.Pervasives.Native.tuple2 U_zero U_zero @x1 @x2))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid FStar.RBMap_interpretation_Tm_arrow_2cc64a93e5e698461a10de5634d9170b.1))
      (IsTotFun @x0)
      ;; def=FStar.RBMap.fst(68,28-73,26); use=FStar.RBMap.fst(68,8-73,26)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBMap_interpretation_Tm_arrow_2cc64a93e5e698461a10de5634d9170b.2))
      ;; def=FStar.RBMap.fst(68,28-73,26); use=FStar.RBMap.fst(68,8-73,26)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (Tm_type U_zero)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBMap_interpretation_Tm_arrow_2cc64a93e5e698461a10de5634d9170b.3))
      ;; def=FStar.RBMap.fst(68,28-73,26); use=FStar.RBMap.fst(68,8-73,26)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (FStar.Class.Ord.Raw.ord U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBMap_interpretation_Tm_arrow_2cc64a93e5e698461a10de5634d9170b.4))))
    :pattern ((HasTypeZ @x0 Tm_arrow_2cc64a93e5e698461a10de5634d9170b))
    :qid FStar.RBMap_interpretation_Tm_arrow_2cc64a93e5e698461a10de5634d9170b))
  :named FStar.RBMap_interpretation_Tm_arrow_2cc64a93e5e698461a10de5634d9170b))
(declare-fun FStar.RBMap.extract_min@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(68,8-68,19); use=FStar.RBMap.fst(68,8-68,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.extract_min@tok @x0) @x1) @x2) @x3)
     (FStar.RBMap.extract_min @x0 @x1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.extract_min@tok @x0) @x1) @x2) @x3))
    :qid token_correspondence_FStar.RBMap.extract_min))
  :named token_correspondence_FStar.RBMap.extract_min))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(68,8-68,19); use=FStar.RBMap.fst(68,8-68,19)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBMap.extract_min@tok Tm_arrow_2cc64a93e5e698461a10de5634d9170b))
     ;; def=FStar.RBMap.fst(68,8-68,19); use=FStar.RBMap.fst(68,8-68,19)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.extract_min@tok @x1) @x2) @x3) @x4)
        (FStar.RBMap.extract_min @x1 @x2 @x3 @x4))
       :pattern ((FStar.RBMap.extract_min @x1 @x2 @x3 @x4))
       :qid function_token_typing_FStar.RBMap.extract_min.1)))
    :pattern ((ApplyTT @x0 FStar.RBMap.extract_min@tok))
    :qid function_token_typing_FStar.RBMap.extract_min))
  :named function_token_typing_FStar.RBMap.extract_min))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(68,8-68,19); use=FStar.RBMap.fst(68,8-68,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x3 (Tm_refine_7ef62e04025bd3ed582796634bfdf999 @x0 @x1 @x2)))
     (HasType
      (FStar.RBMap.extract_min @x0 @x1 @x2 @x3)
      (FStar.Pervasives.Native.tuple2
       U_zero
       U_zero
       (FStar.RBMap.t @x0 @x1)
       (FStar.Pervasives.Native.tuple2 U_zero U_zero @x0 @x1))))
    :pattern ((FStar.RBMap.extract_min @x0 @x1 @x2 @x3))
    :qid typing_FStar.RBMap.extract_min))
  :named typing_FStar.RBMap.extract_min))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.RBMap.t a b & (a & b))).
;   (forall (x: FStar.RBMap.t a b & (a & b)). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(N? m && L? m._0._2) /\ ~(N? m) ==> Prims.l_False) /\
;   (~(N? m && L? m._0._2) ==>
;     (forall (b: FStar.RBMap.color) (b: FStar.RBMap.t a b) (b: a) (b: b) (b: FStar.RBMap.t a b).
;         m == FStar.RBMap.N (b, b, b, b, b) ==>
;         Prims.op_Negation (FStar.RBMap.is_empty b) /\ (_ << _ \/ b << m)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec extract_min’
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
         U_zero
         (FStar.Pervasives.Native.tuple2
          U_zero
          U_zero
          (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
          (FStar.Pervasives.Native.tuple2
           U_zero
           U_zero
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1))))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(69,2-73,26)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(69,2-73,26)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(69,2-73,26)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(69,2-73,26)
      (and
       (implies
        ;; def=FStar.RBMap.fst(68,39-70,21); use=FStar.RBMap.fst(69,8-70,21)
        (and
         ;; def=FStar.RBMap.fst(68,39-70,21); use=FStar.RBMap.fst(69,8-70,21)
         (not
          ;; def=FStar.RBMap.fst(68,39-70,21); use=FStar.RBMap.fst(69,8-70,21)
          (and
           (BoxBool_proj_0
            (FStar.RBMap.uu___is_N
             x_f9b4393cc603a1faf096d292b75c2298_0
             x_f9b4393cc603a1faf096d292b75c2298_1
             x_8cee9ca3b9da49e9d562782543c5275a_3))
           (BoxBool_proj_0
            (FStar.RBMap.uu___is_L
             x_f9b4393cc603a1faf096d292b75c2298_0
             x_f9b4393cc603a1faf096d292b75c2298_1
             (FStar.Pervasives.Native.__proj__Mktuple5__item___2
              U_zero
              U_zero
              U_zero
              U_zero
              U_zero
              FStar.RBMap.color
              (FStar.RBMap.t
               x_f9b4393cc603a1faf096d292b75c2298_0
               x_f9b4393cc603a1faf096d292b75c2298_1)
              x_f9b4393cc603a1faf096d292b75c2298_0
              x_f9b4393cc603a1faf096d292b75c2298_1
              (FStar.RBMap.t
               x_f9b4393cc603a1faf096d292b75c2298_0
               x_f9b4393cc603a1faf096d292b75c2298_1)
              (FStar.RBMap.__proj__N__item___0
               x_f9b4393cc603a1faf096d292b75c2298_0
               x_f9b4393cc603a1faf096d292b75c2298_1
               x_8cee9ca3b9da49e9d562782543c5275a_3))))))
         ;; def=FStar.RBMap.fst(68,39-68,40); use=FStar.RBMap.fst(69,8-69,9)
         (not
          ;; def=FStar.RBMap.fst(68,39-68,40); use=FStar.RBMap.fst(69,8-69,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_8cee9ca3b9da49e9d562782543c5275a_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(69,2-73,26)
        (not
         ;; def=FStar.RBMap.fst(68,39-70,21); use=FStar.RBMap.fst(69,8-70,21)
         (and
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_8cee9ca3b9da49e9d562782543c5275a_3))
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            (FStar.Pervasives.Native.__proj__Mktuple5__item___2
             U_zero
             U_zero
             U_zero
             U_zero
             U_zero
             FStar.RBMap.color
             (FStar.RBMap.t
              x_f9b4393cc603a1faf096d292b75c2298_0
              x_f9b4393cc603a1faf096d292b75c2298_1)
             x_f9b4393cc603a1faf096d292b75c2298_0
             x_f9b4393cc603a1faf096d292b75c2298_1
             (FStar.RBMap.t
              x_f9b4393cc603a1faf096d292b75c2298_0
              x_f9b4393cc603a1faf096d292b75c2298_1)
             (FStar.RBMap.__proj__N__item___0
              x_f9b4393cc603a1faf096d292b75c2298_0
              x_f9b4393cc603a1faf096d292b75c2298_1
              x_8cee9ca3b9da49e9d562782543c5275a_3))))))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(69,2-73,26)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBMap.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(69,2-73,26)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (FStar.RBMap.t
                x_f9b4393cc603a1faf096d292b75c2298_0
                x_f9b4393cc603a1faf096d292b75c2298_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(69,2-73,26)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(69,2-73,26)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_f9b4393cc603a1faf096d292b75c2298_1)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(69,2-73,26)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (FStar.RBMap.t
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1))
                        ;; def=FStar.RBMap.fst(68,39-71,22); use=FStar.RBMap.fst(69,8-71,22)
                        (=
                         x_8cee9ca3b9da49e9d562782543c5275a_3
                         (FStar.RBMap.N
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1
                          (FStar.Pervasives.Native.Mktuple5
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBMap.color
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_f9b4393cc603a1faf096d292b75c2298_1
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x1
                           @x2
                           @x3
                           @x4
                           @x5))))
                       ;; def=FStar.RBMap.fst(68,28-73,26); use=FStar.RBMap.fst(72,30-72,31)
                       (and
                        ;; def=FStar.RBMap.fst(71,10-71,11); use=FStar.RBMap.fst(72,30-72,31)
                        (or
                         label_2
                         (not
                          (BoxBool_proj_0
                           (FStar.RBMap.is_empty
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1
                            @x2))))
                        ;; def=FStar.RBMap.fst(68,28-73,26); use=FStar.RBMap.fst(72,30-72,31)
                        (or
                         label_3
                         ;; def=FStar.RBMap.fst(69,2-73,26); use=FStar.RBMap.fst(72,30-72,31)
                         (Valid
                          ;; def=FStar.RBMap.fst(69,2-73,26); use=FStar.RBMap.fst(72,30-72,31)
                          (Prims.precedes
                           U_zero
                           U_zero
                           (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                           (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                           x_d9583e64aa7f9ce262d15ee355506c4e_2
                           x_d9583e64aa7f9ce262d15ee355506c4e_2))
                         ;; def=FStar.RBMap.fst(69,2-73,26); use=FStar.RBMap.fst(72,30-72,31)
                         (Valid
                          ;; def=FStar.RBMap.fst(69,2-73,26); use=FStar.RBMap.fst(72,30-72,31)
                          (Prims.precedes
                           U_zero
                           U_zero
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x2
                           x_8cee9ca3b9da49e9d562782543c5275a_3)))))
                      :qid @query.6)))
                   :qid @query.5)))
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

; QUERY ID: (FStar.RBMap.extract_min, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; 'a : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_0 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_0
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_0 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_0))
; 'b : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_1 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_1
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_1 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_1))
; uu___3 : FStar.Class.Ord.Raw.ord 'a (FStar.Class.Ord.Raw.ord 'a)
(declare-fun x_d9583e64aa7f9ce262d15ee355506c4e_2 () Term)
; binder_x_d9583e64aa7f9ce262d15ee355506c4e_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_d9583e64aa7f9ce262d15ee355506c4e_2
   (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_d9583e64aa7f9ce262d15ee355506c4e_2))
; x : 'a ('a)
(declare-fun x_d23e9099c156b3cbafddff381d638d4e_3 () Term)
; binder_x_d23e9099c156b3cbafddff381d638d4e_3
;;; Fact-ids: 
(assert
 (! (HasType x_d23e9099c156b3cbafddff381d638d4e_3 x_f9b4393cc603a1faf096d292b75c2298_0)
  :named binder_x_d23e9099c156b3cbafddff381d638d4e_3))
; m : FStar.RBMap.t 'a 'b (FStar.RBMap.t 'a 'b)
(declare-fun x_26466fa04a5e01098b63a25731a5a21d_4 () Term)
; binder_x_26466fa04a5e01098b63a25731a5a21d_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_26466fa04a5e01098b63a25731a5a21d_4
   (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1))
  :named binder_x_26466fa04a5e01098b63a25731a5a21d_4))
(declare-fun Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(78,17-90,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
  :named refinement_kinding_Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(78,17-90,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBMap.t @x2 @x5))
      ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(78,17-90,29)
      ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(78,17-90,29)
      (or
       ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(79,2-90,29)
       (Valid
        ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(79,2-90,29)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.Class.Ord.Raw.ord U_zero @x2)
         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
         @x3
         x_d9583e64aa7f9ce262d15ee355506c4e_2))
       ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(78,17-90,29)
       (and
        ;; def=FStar.RBMap.fst(78,17-78,24); use=FStar.RBMap.fst(78,17-78,24)
        (Valid
         ;; def=FStar.RBMap.fst(78,17-78,24); use=FStar.RBMap.fst(78,17-78,24)
         (Prims.op_Equals_Equals_Equals
          U_zero
          (FStar.Class.Ord.Raw.ord U_zero @x2)
          (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
          @x3
          x_d9583e64aa7f9ce262d15ee355506c4e_2))
        ;; def=FStar.RBMap.fst(78,29-90,29); use=FStar.RBMap.fst(78,29-90,29)
        (or
         ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(79,2-90,29)
         (Valid
          ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(79,2-90,29)
          (Prims.precedes
           U_zero
           U_zero
           @x2
           x_f9b4393cc603a1faf096d292b75c2298_0
           @x4
           x_d23e9099c156b3cbafddff381d638d4e_3))
         ;; def=FStar.RBMap.fst(78,29-90,29); use=FStar.RBMap.fst(78,29-90,29)
         (and
          ;; def=FStar.RBMap.fst(78,29-78,30); use=FStar.RBMap.fst(78,29-78,30)
          (Valid
           ;; def=FStar.RBMap.fst(78,29-78,30); use=FStar.RBMap.fst(78,29-78,30)
           (Prims.op_Equals_Equals_Equals
            U_zero
            @x2
            x_f9b4393cc603a1faf096d292b75c2298_0
            @x4
            x_d23e9099c156b3cbafddff381d638d4e_3))
          ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(79,2-90,29)
          (Valid
           ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(79,2-90,29)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.RBMap.t @x2 @x5)
            (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
            @x1
            x_26466fa04a5e01098b63a25731a5a21d_4))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
  :named refinement_interpretation_Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
; haseq for Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(78,17-90,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (FStar.RBMap.t @x0 @x3))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
  :named haseqTm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
(declare-fun FStar.RBMap.remove (Term Term Term Term Term) Term)

; {| _: ord 'a |} -> x: 'a -> m: t 'a 'b {_ << _ \/ _ === _ /\ (x << x \/ x === x /\ m << m)}   -> t 'a 'b
(declare-fun Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee () Term)
; kinding_Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(78,17-90,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee))
    :qid FStar.RBMap_pre_typing_Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee))
  :named FStar.RBMap_pre_typing_Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee))
; interpretation_Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(78,17-90,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee)
     (and
      ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(78,17-90,29)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x1 @x3 @x4 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) @x5)
          (FStar.RBMap.t @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) @x5))
        :qid FStar.RBMap_interpretation_Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee.1))
      (IsTotFun @x0)
      ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(78,17-90,29)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBMap_interpretation_Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee.2))
      ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(78,17-90,29)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (Tm_type U_zero)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBMap_interpretation_Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee.3))
      ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(78,17-90,29)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (FStar.Class.Ord.Raw.ord U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBMap_interpretation_Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee.4))
      ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(78,17-90,29)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x4 @x1))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid FStar.RBMap_interpretation_Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee.5))))
    :pattern ((HasTypeZ @x0 Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee))
    :qid FStar.RBMap_interpretation_Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee))
  :named FStar.RBMap_interpretation_Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee))
(declare-fun FStar.RBMap.remove@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(78,8-78,14); use=FStar.RBMap.fst(78,8-78,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.remove@tok @x0) @x1) @x2) @x3) @x4)
     (FStar.RBMap.remove @x0 @x1 @x2 @x3 @x4))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.remove@tok @x0) @x1) @x2) @x3) @x4))
    :qid token_correspondence_FStar.RBMap.remove))
  :named token_correspondence_FStar.RBMap.remove))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(78,8-78,14); use=FStar.RBMap.fst(78,8-78,14)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBMap.remove@tok Tm_arrow_12e080b6d72c0b7cb8b2bca3d59d37ee))
     ;; def=FStar.RBMap.fst(78,8-78,14); use=FStar.RBMap.fst(78,8-78,14)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.remove@tok @x1) @x2) @x3) @x4) @x5)
        (FStar.RBMap.remove @x1 @x2 @x3 @x4 @x5))
       :pattern ((FStar.RBMap.remove @x1 @x2 @x3 @x4 @x5))
       :qid function_token_typing_FStar.RBMap.remove.1)))
    :pattern ((ApplyTT @x0 FStar.RBMap.remove@tok))
    :qid function_token_typing_FStar.RBMap.remove))
  :named function_token_typing_FStar.RBMap.remove))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(78,8-78,14); use=FStar.RBMap.fst(78,8-78,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x3 @x0)
      (HasType @x4 (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x0 @x2 @x3 @x1)))
     (HasType (FStar.RBMap.remove @x0 @x1 @x2 @x3 @x4) (FStar.RBMap.t @x0 @x1)))
    :pattern ((FStar.RBMap.remove @x0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.RBMap.remove))
  :named typing_FStar.RBMap.remove))
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.RBMap.t 'a 'b)).
;   (forall (x: FStar.RBMap.t 'a 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(L? m) /\ ~(N? m) ==> Prims.l_False) /\
;   (~(L? m) ==>
;     (forall (b: FStar.RBMap.color)
;         (b: FStar.RBMap.t 'a 'b)
;         (b: 'a)
;         (b: 'b)
;         (b: FStar.RBMap.t 'a 'b).
;         m == FStar.RBMap.N (b, b, b, b, b) ==>
;         (forall (k: Prims.pure_post (FStar.RBMap.t 'a 'b)).
;             (forall (x: FStar.RBMap.t 'a 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;             (x <? b == true ==> _ << _ \/ (x << x \/ b << m)) /\
;             (~(x <? b = true) ==>
;               (forall (b: Prims.bool).
;                   x <? b == b ==>
;                   (forall (k: Prims.pure_post (FStar.RBMap.t 'a 'b)).
;                       (forall (x: FStar.RBMap.t 'a 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;                       (x >? b == true ==> _ << _ \/ (x << x \/ b << m)) /\
;                       (~(x >? b = true) ==>
;                         (forall (b: Prims.bool).
;                             x >? b == b ==>
;                             (forall (k: Prims.pure_post (FStar.RBMap.t 'a 'b)).
;                                 (forall (x: FStar.RBMap.t 'a 'b). {:pattern Prims.guard_free (k x)}
;                                     k x) ==>
;                                 ~(L? b = true) ==>
;                                 (forall (b: Prims.bool).
;                                     L? b == b ==> Prims.op_Negation (FStar.RBMap.is_empty b)))))))))
;     ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec remove’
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
         U_zero
         (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(79,2-90,29)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(79,2-90,29)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(79,2-90,29)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(79,2-90,29)
      (and
       (implies
        ;; def=FStar.RBMap.fst(78,38-78,39); use=FStar.RBMap.fst(79,8-79,9)
        (and
         ;; def=FStar.RBMap.fst(78,38-78,39); use=FStar.RBMap.fst(79,8-79,9)
         (not
          ;; def=FStar.RBMap.fst(78,38-78,39); use=FStar.RBMap.fst(79,8-79,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_4)))
         ;; def=FStar.RBMap.fst(78,38-78,39); use=FStar.RBMap.fst(79,8-79,9)
         (not
          ;; def=FStar.RBMap.fst(78,38-78,39); use=FStar.RBMap.fst(79,8-79,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_4))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(79,2-90,29)
        (not
         ;; def=FStar.RBMap.fst(78,38-78,39); use=FStar.RBMap.fst(79,8-79,9)
         (BoxBool_proj_0
          (FStar.RBMap.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1
           x_26466fa04a5e01098b63a25731a5a21d_4)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(79,2-90,29)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBMap.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(79,2-90,29)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (FStar.RBMap.t
                x_f9b4393cc603a1faf096d292b75c2298_0
                x_f9b4393cc603a1faf096d292b75c2298_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(79,2-90,29)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(79,2-90,29)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_f9b4393cc603a1faf096d292b75c2298_1)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(79,2-90,29)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (FStar.RBMap.t
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1))
                        ;; def=FStar.RBMap.fst(78,38-81,22); use=FStar.RBMap.fst(79,8-81,22)
                        (=
                         x_26466fa04a5e01098b63a25731a5a21d_4
                         (FStar.RBMap.N
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1
                          (FStar.Pervasives.Native.Mktuple5
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBMap.color
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_f9b4393cc603a1faf096d292b75c2298_1
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x1
                           @x2
                           @x3
                           @x4
                           @x5))))
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType
                            @x6
                            (Prims.pure_post
                             U_zero
                             (FStar.RBMap.t
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_f9b4393cc603a1faf096d292b75c2298_1)))
                           ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(79,2-90,29)
                           (forall ((@x7 Term))
                            (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(79,2-90,29)
                             (Valid
                              ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(79,2-90,29)
                              (ApplyTT @x6 @x7))
                             :pattern ((ApplyTT @x6 @x7))
                             :qid @query.8)))
                          ;; def=Prims.fst(355,2-355,39); use=FStar.RBMap.fst(79,2-90,29)
                          (and
                           (implies
                            ;; def=FStar.RBMap.fst(82,7-82,13); use=FStar.RBMap.fst(82,7-82,13)
                            (=
                             (FStar.Class.Ord.Raw.op_Less_Question
                              U_zero
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_d9583e64aa7f9ce262d15ee355506c4e_2
                              x_d23e9099c156b3cbafddff381d638d4e_3
                              @x3)
                             (BoxBool true))
                            ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(82,39-82,40)
                            (or
                             label_2
                             ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(82,39-82,40)
                             (Valid
                              ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(82,39-82,40)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                               (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                               x_d9583e64aa7f9ce262d15ee355506c4e_2
                               x_d9583e64aa7f9ce262d15ee355506c4e_2))
                             ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(82,39-82,40)
                             (Valid
                              ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(82,39-82,40)
                              (Prims.precedes
                               U_zero
                               U_zero
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d23e9099c156b3cbafddff381d638d4e_3
                               x_d23e9099c156b3cbafddff381d638d4e_3))
                             ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(82,39-82,40)
                             (Valid
                              ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(82,39-82,40)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (FStar.RBMap.t
                                x_f9b4393cc603a1faf096d292b75c2298_0
                                x_f9b4393cc603a1faf096d292b75c2298_1)
                               (FStar.RBMap.t
                                x_f9b4393cc603a1faf096d292b75c2298_0
                                x_f9b4393cc603a1faf096d292b75c2298_1)
                               @x2
                               x_26466fa04a5e01098b63a25731a5a21d_4))))
                           (implies
                            ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(79,2-90,29)
                            (not
                             ;; def=FStar.RBMap.fst(82,7-82,13); use=FStar.RBMap.fst(82,7-82,13)
                             (=
                              (FStar.Class.Ord.Raw.op_Less_Question
                               U_zero
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d9583e64aa7f9ce262d15ee355506c4e_2
                               x_d23e9099c156b3cbafddff381d638d4e_3
                               @x3)
                              (BoxBool true)))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(79,2-90,29)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.bool)
                                ;; def=FStar.RBMap.fst(82,7-90,29); use=FStar.RBMap.fst(82,7-90,29)
                                (=
                                 (FStar.Class.Ord.Raw.op_Less_Question
                                  U_zero
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_d9583e64aa7f9ce262d15ee355506c4e_2
                                  x_d23e9099c156b3cbafddff381d638d4e_3
                                  @x3)
                                 @x7))
                               (forall ((@x8 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x8
                                    (Prims.pure_post
                                     U_zero
                                     (FStar.RBMap.t
                                      x_f9b4393cc603a1faf096d292b75c2298_0
                                      x_f9b4393cc603a1faf096d292b75c2298_1)))
                                   ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(79,2-90,29)
                                   (forall ((@x9 Term))
                                    (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(79,2-90,29)
                                     (Valid
                                      ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(79,2-90,29)
                                      (ApplyTT @x8 @x9))
                                     :pattern ((ApplyTT @x8 @x9))
                                     :qid @query.11)))
                                  ;; def=Prims.fst(355,2-355,39); use=FStar.RBMap.fst(79,2-90,29)
                                  (and
                                   (implies
                                    ;; def=FStar.RBMap.fst(83,12-83,18); use=FStar.RBMap.fst(83,12-83,18)
                                    (=
                                     (FStar.Class.Ord.Raw.op_Greater_Question
                                      U_zero
                                      x_f9b4393cc603a1faf096d292b75c2298_0
                                      x_d9583e64aa7f9ce262d15ee355506c4e_2
                                      x_d23e9099c156b3cbafddff381d638d4e_3
                                      @x3)
                                     (BoxBool true))
                                    ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(83,51-83,52)
                                    (or
                                     label_3
                                     ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(83,51-83,52)
                                     (Valid
                                      ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(83,51-83,52)
                                      (Prims.precedes
                                       U_zero
                                       U_zero
                                       (FStar.Class.Ord.Raw.ord
                                        U_zero
                                        x_f9b4393cc603a1faf096d292b75c2298_0)
                                       (FStar.Class.Ord.Raw.ord
                                        U_zero
                                        x_f9b4393cc603a1faf096d292b75c2298_0)
                                       x_d9583e64aa7f9ce262d15ee355506c4e_2
                                       x_d9583e64aa7f9ce262d15ee355506c4e_2))
                                     ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(83,51-83,52)
                                     (Valid
                                      ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(83,51-83,52)
                                      (Prims.precedes
                                       U_zero
                                       U_zero
                                       x_f9b4393cc603a1faf096d292b75c2298_0
                                       x_f9b4393cc603a1faf096d292b75c2298_0
                                       x_d23e9099c156b3cbafddff381d638d4e_3
                                       x_d23e9099c156b3cbafddff381d638d4e_3))
                                     ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(83,51-83,52)
                                     (Valid
                                      ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(83,51-83,52)
                                      (Prims.precedes
                                       U_zero
                                       U_zero
                                       (FStar.RBMap.t
                                        x_f9b4393cc603a1faf096d292b75c2298_0
                                        x_f9b4393cc603a1faf096d292b75c2298_1)
                                       (FStar.RBMap.t
                                        x_f9b4393cc603a1faf096d292b75c2298_0
                                        x_f9b4393cc603a1faf096d292b75c2298_1)
                                       @x5
                                       x_26466fa04a5e01098b63a25731a5a21d_4))))
                                   (implies
                                    ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(79,2-90,29)
                                    (not
                                     ;; def=FStar.RBMap.fst(83,12-83,18); use=FStar.RBMap.fst(83,12-83,18)
                                     (=
                                      (FStar.Class.Ord.Raw.op_Greater_Question
                                       U_zero
                                       x_f9b4393cc603a1faf096d292b75c2298_0
                                       x_d9583e64aa7f9ce262d15ee355506c4e_2
                                       x_d23e9099c156b3cbafddff381d638d4e_3
                                       @x3)
                                      (BoxBool true)))
                                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(79,2-90,29)
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType @x9 Prims.bool)
                                        ;; def=FStar.RBMap.fst(83,12-90,29); use=FStar.RBMap.fst(83,12-90,29)
                                        (=
                                         (FStar.Class.Ord.Raw.op_Greater_Question
                                          U_zero
                                          x_f9b4393cc603a1faf096d292b75c2298_0
                                          x_d9583e64aa7f9ce262d15ee355506c4e_2
                                          x_d23e9099c156b3cbafddff381d638d4e_3
                                          @x3)
                                         @x9))
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x10
                                            (Prims.pure_post
                                             U_zero
                                             (FStar.RBMap.t
                                              x_f9b4393cc603a1faf096d292b75c2298_0
                                              x_f9b4393cc603a1faf096d292b75c2298_1)))
                                           ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(79,2-90,29)
                                           (forall ((@x11 Term))
                                            (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(79,2-90,29)
                                             (Valid
                                              ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(79,2-90,29)
                                              (ApplyTT @x10 @x11))
                                             :pattern ((ApplyTT @x10 @x11))
                                             :qid @query.14))
                                           ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(79,2-90,29)
                                           (not
                                            ;; def=FStar.RBMap.fst(85,9-85,13); use=FStar.RBMap.fst(85,9-85,13)
                                            (=
                                             (FStar.RBMap.uu___is_L
                                              x_f9b4393cc603a1faf096d292b75c2298_0
                                              x_f9b4393cc603a1faf096d292b75c2298_1
                                              @x5)
                                             (BoxBool true))))
                                          ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(79,2-90,29)
                                          (forall ((@x11 Term))
                                           (! (implies
                                             (and
                                              (HasType @x11 Prims.bool)
                                              ;; def=FStar.RBMap.fst(85,9-90,29); use=FStar.RBMap.fst(85,9-90,29)
                                              (=
                                               (FStar.RBMap.uu___is_L
                                                x_f9b4393cc603a1faf096d292b75c2298_0
                                                x_f9b4393cc603a1faf096d292b75c2298_1
                                                @x5)
                                               @x11))
                                             ;; def=FStar.RBMap.fst(81,20-81,21); use=FStar.RBMap.fst(89,42-89,43)
                                             (or
                                              label_4
                                              (not
                                               (BoxBool_proj_0
                                                (FStar.RBMap.is_empty
                                                 x_f9b4393cc603a1faf096d292b75c2298_0
                                                 x_f9b4393cc603a1faf096d292b75c2298_1
                                                 @x5)))))
                                            :qid @query.15)))
                                         :qid @query.13)))
                                      :qid @query.12)))))
                                 :qid @query.10)))
                              :qid @query.9)))))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5)))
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

; QUERY ID: (FStar.RBMap.remove, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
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
         U_zero
         (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(79,2-90,29)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(79,2-90,29)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(79,2-90,29)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(79,2-90,29)
      (and
       (implies
        ;; def=FStar.RBMap.fst(78,38-78,39); use=FStar.RBMap.fst(79,8-79,9)
        (and
         ;; def=FStar.RBMap.fst(78,38-78,39); use=FStar.RBMap.fst(79,8-79,9)
         (not
          ;; def=FStar.RBMap.fst(78,38-78,39); use=FStar.RBMap.fst(79,8-79,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_4)))
         ;; def=FStar.RBMap.fst(78,38-78,39); use=FStar.RBMap.fst(79,8-79,9)
         (not
          ;; def=FStar.RBMap.fst(78,38-78,39); use=FStar.RBMap.fst(79,8-79,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_4))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(79,2-90,29)
        (not
         ;; def=FStar.RBMap.fst(78,38-78,39); use=FStar.RBMap.fst(79,8-79,9)
         (BoxBool_proj_0
          (FStar.RBMap.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1
           x_26466fa04a5e01098b63a25731a5a21d_4)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(79,2-90,29)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBMap.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(79,2-90,29)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (FStar.RBMap.t
                x_f9b4393cc603a1faf096d292b75c2298_0
                x_f9b4393cc603a1faf096d292b75c2298_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(79,2-90,29)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(79,2-90,29)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_f9b4393cc603a1faf096d292b75c2298_1)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(79,2-90,29)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (FStar.RBMap.t
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1))
                        ;; def=FStar.RBMap.fst(78,38-81,22); use=FStar.RBMap.fst(79,8-81,22)
                        (=
                         x_26466fa04a5e01098b63a25731a5a21d_4
                         (FStar.RBMap.N
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1
                          (FStar.Pervasives.Native.Mktuple5
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBMap.color
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_f9b4393cc603a1faf096d292b75c2298_1
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x1
                           @x2
                           @x3
                           @x4
                           @x5))))
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType
                            @x6
                            (Prims.pure_post
                             U_zero
                             (FStar.RBMap.t
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_f9b4393cc603a1faf096d292b75c2298_1)))
                           ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(79,2-90,29)
                           (forall ((@x7 Term))
                            (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(79,2-90,29)
                             (Valid
                              ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(79,2-90,29)
                              (ApplyTT @x6 @x7))
                             :pattern ((ApplyTT @x6 @x7))
                             :qid @query.8)))
                          ;; def=Prims.fst(355,2-355,39); use=FStar.RBMap.fst(79,2-90,29)
                          (and
                           (implies
                            ;; def=FStar.RBMap.fst(82,7-82,13); use=FStar.RBMap.fst(82,7-82,13)
                            (=
                             (FStar.Class.Ord.Raw.op_Less_Question
                              U_zero
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_d9583e64aa7f9ce262d15ee355506c4e_2
                              x_d23e9099c156b3cbafddff381d638d4e_3
                              @x3)
                             (BoxBool true))
                            ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(82,39-82,40)
                            (or
                             label_2
                             ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(82,39-82,40)
                             (Valid
                              ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(82,39-82,40)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                               (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                               x_d9583e64aa7f9ce262d15ee355506c4e_2
                               x_d9583e64aa7f9ce262d15ee355506c4e_2))
                             ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(82,39-82,40)
                             (Valid
                              ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(82,39-82,40)
                              (Prims.precedes
                               U_zero
                               U_zero
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d23e9099c156b3cbafddff381d638d4e_3
                               x_d23e9099c156b3cbafddff381d638d4e_3))
                             ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(82,39-82,40)
                             (Valid
                              ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(82,39-82,40)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (FStar.RBMap.t
                                x_f9b4393cc603a1faf096d292b75c2298_0
                                x_f9b4393cc603a1faf096d292b75c2298_1)
                               (FStar.RBMap.t
                                x_f9b4393cc603a1faf096d292b75c2298_0
                                x_f9b4393cc603a1faf096d292b75c2298_1)
                               @x2
                               x_26466fa04a5e01098b63a25731a5a21d_4))))
                           (implies
                            ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(79,2-90,29)
                            (not
                             ;; def=FStar.RBMap.fst(82,7-82,13); use=FStar.RBMap.fst(82,7-82,13)
                             (=
                              (FStar.Class.Ord.Raw.op_Less_Question
                               U_zero
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d9583e64aa7f9ce262d15ee355506c4e_2
                               x_d23e9099c156b3cbafddff381d638d4e_3
                               @x3)
                              (BoxBool true)))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(79,2-90,29)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.bool)
                                ;; def=FStar.RBMap.fst(82,7-90,29); use=FStar.RBMap.fst(82,7-90,29)
                                (=
                                 (FStar.Class.Ord.Raw.op_Less_Question
                                  U_zero
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_d9583e64aa7f9ce262d15ee355506c4e_2
                                  x_d23e9099c156b3cbafddff381d638d4e_3
                                  @x3)
                                 @x7))
                               (forall ((@x8 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x8
                                    (Prims.pure_post
                                     U_zero
                                     (FStar.RBMap.t
                                      x_f9b4393cc603a1faf096d292b75c2298_0
                                      x_f9b4393cc603a1faf096d292b75c2298_1)))
                                   ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(79,2-90,29)
                                   (forall ((@x9 Term))
                                    (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(79,2-90,29)
                                     (Valid
                                      ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(79,2-90,29)
                                      (ApplyTT @x8 @x9))
                                     :pattern ((ApplyTT @x8 @x9))
                                     :qid @query.11)))
                                  ;; def=Prims.fst(355,2-355,39); use=FStar.RBMap.fst(79,2-90,29)
                                  (and
                                   (implies
                                    ;; def=FStar.RBMap.fst(83,12-83,18); use=FStar.RBMap.fst(83,12-83,18)
                                    (=
                                     (FStar.Class.Ord.Raw.op_Greater_Question
                                      U_zero
                                      x_f9b4393cc603a1faf096d292b75c2298_0
                                      x_d9583e64aa7f9ce262d15ee355506c4e_2
                                      x_d23e9099c156b3cbafddff381d638d4e_3
                                      @x3)
                                     (BoxBool true))
                                    ;; def=FStar.RBMap.fst(78,17-90,29); use=FStar.RBMap.fst(83,51-83,52)
                                    (or
                                     label_3
                                     ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(83,51-83,52)
                                     (Valid
                                      ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(83,51-83,52)
                                      (Prims.precedes
                                       U_zero
                                       U_zero
                                       (FStar.Class.Ord.Raw.ord
                                        U_zero
                                        x_f9b4393cc603a1faf096d292b75c2298_0)
                                       (FStar.Class.Ord.Raw.ord
                                        U_zero
                                        x_f9b4393cc603a1faf096d292b75c2298_0)
                                       x_d9583e64aa7f9ce262d15ee355506c4e_2
                                       x_d9583e64aa7f9ce262d15ee355506c4e_2))
                                     ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(83,51-83,52)
                                     (Valid
                                      ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(83,51-83,52)
                                      (Prims.precedes
                                       U_zero
                                       U_zero
                                       x_f9b4393cc603a1faf096d292b75c2298_0
                                       x_f9b4393cc603a1faf096d292b75c2298_0
                                       x_d23e9099c156b3cbafddff381d638d4e_3
                                       x_d23e9099c156b3cbafddff381d638d4e_3))
                                     ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(83,51-83,52)
                                     (Valid
                                      ;; def=FStar.RBMap.fst(79,2-90,29); use=FStar.RBMap.fst(83,51-83,52)
                                      (Prims.precedes
                                       U_zero
                                       U_zero
                                       (FStar.RBMap.t
                                        x_f9b4393cc603a1faf096d292b75c2298_0
                                        x_f9b4393cc603a1faf096d292b75c2298_1)
                                       (FStar.RBMap.t
                                        x_f9b4393cc603a1faf096d292b75c2298_0
                                        x_f9b4393cc603a1faf096d292b75c2298_1)
                                       @x5
                                       x_26466fa04a5e01098b63a25731a5a21d_4))))
                                   (implies
                                    ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(79,2-90,29)
                                    (not
                                     ;; def=FStar.RBMap.fst(83,12-83,18); use=FStar.RBMap.fst(83,12-83,18)
                                     (=
                                      (FStar.Class.Ord.Raw.op_Greater_Question
                                       U_zero
                                       x_f9b4393cc603a1faf096d292b75c2298_0
                                       x_d9583e64aa7f9ce262d15ee355506c4e_2
                                       x_d23e9099c156b3cbafddff381d638d4e_3
                                       @x3)
                                      (BoxBool true)))
                                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(79,2-90,29)
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType @x9 Prims.bool)
                                        ;; def=FStar.RBMap.fst(83,12-90,29); use=FStar.RBMap.fst(83,12-90,29)
                                        (=
                                         (FStar.Class.Ord.Raw.op_Greater_Question
                                          U_zero
                                          x_f9b4393cc603a1faf096d292b75c2298_0
                                          x_d9583e64aa7f9ce262d15ee355506c4e_2
                                          x_d23e9099c156b3cbafddff381d638d4e_3
                                          @x3)
                                         @x9))
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x10
                                            (Prims.pure_post
                                             U_zero
                                             (FStar.RBMap.t
                                              x_f9b4393cc603a1faf096d292b75c2298_0
                                              x_f9b4393cc603a1faf096d292b75c2298_1)))
                                           ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(79,2-90,29)
                                           (forall ((@x11 Term))
                                            (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(79,2-90,29)
                                             (Valid
                                              ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(79,2-90,29)
                                              (ApplyTT @x10 @x11))
                                             :pattern ((ApplyTT @x10 @x11))
                                             :qid @query.14))
                                           ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(79,2-90,29)
                                           (not
                                            ;; def=FStar.RBMap.fst(85,9-85,13); use=FStar.RBMap.fst(85,9-85,13)
                                            (=
                                             (FStar.RBMap.uu___is_L
                                              x_f9b4393cc603a1faf096d292b75c2298_0
                                              x_f9b4393cc603a1faf096d292b75c2298_1
                                              @x5)
                                             (BoxBool true))))
                                          ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(79,2-90,29)
                                          (forall ((@x11 Term))
                                           (! (implies
                                             (and
                                              (HasType @x11 Prims.bool)
                                              ;; def=FStar.RBMap.fst(85,9-90,29); use=FStar.RBMap.fst(85,9-90,29)
                                              (=
                                               (FStar.RBMap.uu___is_L
                                                x_f9b4393cc603a1faf096d292b75c2298_0
                                                x_f9b4393cc603a1faf096d292b75c2298_1
                                                @x5)
                                               @x11))
                                             ;; def=FStar.RBMap.fst(81,20-81,21); use=FStar.RBMap.fst(89,42-89,43)
                                             (or
                                              label_4
                                              (not
                                               (BoxBool_proj_0
                                                (FStar.RBMap.is_empty
                                                 x_f9b4393cc603a1faf096d292b75c2298_0
                                                 x_f9b4393cc603a1faf096d292b75c2298_1
                                                 @x5)))))
                                            :qid @query.15)))
                                         :qid @query.13)))
                                      :qid @query.12)))))
                                 :qid @query.10)))
                              :qid @query.9)))))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5)))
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

; QUERY ID: (FStar.RBMap.remove, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; 'a : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_0 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_0
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_0 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_0))
; 'b : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_1 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_1
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_1 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_1))
; uu___4 : FStar.Class.Ord.Raw.ord 'a (FStar.Class.Ord.Raw.ord 'a)
(declare-fun x_d9583e64aa7f9ce262d15ee355506c4e_2 () Term)
; binder_x_d9583e64aa7f9ce262d15ee355506c4e_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_d9583e64aa7f9ce262d15ee355506c4e_2
   (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_d9583e64aa7f9ce262d15ee355506c4e_2))
; x : 'a ('a)
(declare-fun x_d23e9099c156b3cbafddff381d638d4e_3 () Term)
; binder_x_d23e9099c156b3cbafddff381d638d4e_3
;;; Fact-ids: 
(assert
 (! (HasType x_d23e9099c156b3cbafddff381d638d4e_3 x_f9b4393cc603a1faf096d292b75c2298_0)
  :named binder_x_d23e9099c156b3cbafddff381d638d4e_3))
; m : FStar.RBMap.t 'a 'b (FStar.RBMap.t 'a 'b)
(declare-fun x_26466fa04a5e01098b63a25731a5a21d_4 () Term)
; binder_x_26466fa04a5e01098b63a25731a5a21d_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_26466fa04a5e01098b63a25731a5a21d_4
   (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1))
  :named binder_x_26466fa04a5e01098b63a25731a5a21d_4))
(declare-fun Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(92,14-98,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
  :named refinement_kinding_Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(92,14-98,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBMap.t @x2 @x5))
      ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(92,14-98,13)
      ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(92,14-98,13)
      (or
       ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(93,2-98,13)
       (Valid
        ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(93,2-98,13)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.Class.Ord.Raw.ord U_zero @x2)
         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
         @x3
         x_d9583e64aa7f9ce262d15ee355506c4e_2))
       ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(92,14-98,13)
       (and
        ;; def=FStar.RBMap.fst(92,14-92,21); use=FStar.RBMap.fst(92,14-92,21)
        (Valid
         ;; def=FStar.RBMap.fst(92,14-92,21); use=FStar.RBMap.fst(92,14-92,21)
         (Prims.op_Equals_Equals_Equals
          U_zero
          (FStar.Class.Ord.Raw.ord U_zero @x2)
          (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
          @x3
          x_d9583e64aa7f9ce262d15ee355506c4e_2))
        ;; def=FStar.RBMap.fst(92,26-98,13); use=FStar.RBMap.fst(92,26-98,13)
        (or
         ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(93,2-98,13)
         (Valid
          ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(93,2-98,13)
          (Prims.precedes
           U_zero
           U_zero
           @x2
           x_f9b4393cc603a1faf096d292b75c2298_0
           @x4
           x_d23e9099c156b3cbafddff381d638d4e_3))
         ;; def=FStar.RBMap.fst(92,26-98,13); use=FStar.RBMap.fst(92,26-98,13)
         (and
          ;; def=FStar.RBMap.fst(92,26-92,27); use=FStar.RBMap.fst(92,26-92,27)
          (Valid
           ;; def=FStar.RBMap.fst(92,26-92,27); use=FStar.RBMap.fst(92,26-92,27)
           (Prims.op_Equals_Equals_Equals
            U_zero
            @x2
            x_f9b4393cc603a1faf096d292b75c2298_0
            @x4
            x_d23e9099c156b3cbafddff381d638d4e_3))
          ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(93,2-98,13)
          (Valid
           ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(93,2-98,13)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.RBMap.t @x2 @x5)
            (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
            @x1
            x_26466fa04a5e01098b63a25731a5a21d_4))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
  :named refinement_interpretation_Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
; haseq for Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(92,14-98,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (FStar.RBMap.t @x0 @x3))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
  :named haseqTm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
(declare-fun FStar.RBMap.mem (Term Term Term Term Term) Term)

; {| _: ord 'a |} -> x: 'a -> m: t 'a 'b {_ << _ \/ _ === _ /\ (x << x \/ x === x /\ m << m)} -> bool
(declare-fun Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52 () Term)
; kinding_Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(92,14-98,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52))
    :qid FStar.RBMap_pre_typing_Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52))
  :named FStar.RBMap_pre_typing_Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52))
; interpretation_Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(92,14-98,13)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52)
     (and
      ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(92,14-98,13)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x1 @x3 @x4 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) @x5)
          Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) @x5))
        :qid FStar.RBMap_interpretation_Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52.1))
      (IsTotFun @x0)
      ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(92,14-98,13)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBMap_interpretation_Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52.2))
      ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(92,14-98,13)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (Tm_type U_zero)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBMap_interpretation_Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52.3))
      ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(92,14-98,13)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (FStar.Class.Ord.Raw.ord U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBMap_interpretation_Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52.4))
      ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(92,14-98,13)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x4 @x1))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid FStar.RBMap_interpretation_Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52.5))))
    :pattern ((HasTypeZ @x0 Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52))
    :qid FStar.RBMap_interpretation_Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52))
  :named FStar.RBMap_interpretation_Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52))
(declare-fun FStar.RBMap.mem@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(92,8-92,11); use=FStar.RBMap.fst(92,8-92,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.mem@tok @x0) @x1) @x2) @x3) @x4)
     (FStar.RBMap.mem @x0 @x1 @x2 @x3 @x4))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.mem@tok @x0) @x1) @x2) @x3) @x4))
    :qid token_correspondence_FStar.RBMap.mem))
  :named token_correspondence_FStar.RBMap.mem))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(92,8-92,11); use=FStar.RBMap.fst(92,8-92,11)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBMap.mem@tok Tm_arrow_fa2e89fc0719593c4ea5456fe5857d52))
     ;; def=FStar.RBMap.fst(92,8-92,11); use=FStar.RBMap.fst(92,8-92,11)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.mem@tok @x1) @x2) @x3) @x4) @x5)
        (FStar.RBMap.mem @x1 @x2 @x3 @x4 @x5))
       :pattern ((FStar.RBMap.mem @x1 @x2 @x3 @x4 @x5))
       :qid function_token_typing_FStar.RBMap.mem.1)))
    :pattern ((ApplyTT @x0 FStar.RBMap.mem@tok))
    :qid function_token_typing_FStar.RBMap.mem))
  :named function_token_typing_FStar.RBMap.mem))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(92,8-92,11); use=FStar.RBMap.fst(92,8-92,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x3 @x0)
      (HasType @x4 (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x0 @x2 @x3 @x1)))
     (HasType (FStar.RBMap.mem @x0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.RBMap.mem @x0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.RBMap.mem))
  :named typing_FStar.RBMap.mem))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(L? m) /\ ~(N? m) ==> Prims.l_False) /\
;   (~(L? m) ==>
;     (forall (b: FStar.RBMap.color)
;         (b: FStar.RBMap.t 'a 'b)
;         (b: 'a)
;         (b: 'b)
;         (b: FStar.RBMap.t 'a 'b).
;         m == FStar.RBMap.N (b, b, b, b, b) ==>
;         (forall (k: Prims.pure_post Prims.bool).
;             (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;             (x <? b == true ==> _ << _ \/ (x << x \/ b << m)) /\
;             (~(x <? b = true) ==>
;               (forall (b: Prims.bool).
;                   x <? b == b ==>
;                   (forall (k: Prims.pure_post Prims.bool).
;                       (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;                       x >? b == true ==> _ << _ \/ (x << x \/ b << m)))))))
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
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(93,2-98,13)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(93,2-98,13)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(93,2-98,13)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(93,2-98,13)
      (and
       (implies
        ;; def=FStar.RBMap.fst(92,35-92,36); use=FStar.RBMap.fst(93,8-93,9)
        (and
         ;; def=FStar.RBMap.fst(92,35-92,36); use=FStar.RBMap.fst(93,8-93,9)
         (not
          ;; def=FStar.RBMap.fst(92,35-92,36); use=FStar.RBMap.fst(93,8-93,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_4)))
         ;; def=FStar.RBMap.fst(92,35-92,36); use=FStar.RBMap.fst(93,8-93,9)
         (not
          ;; def=FStar.RBMap.fst(92,35-92,36); use=FStar.RBMap.fst(93,8-93,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_4))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(93,2-98,13)
        (not
         ;; def=FStar.RBMap.fst(92,35-92,36); use=FStar.RBMap.fst(93,8-93,9)
         (BoxBool_proj_0
          (FStar.RBMap.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1
           x_26466fa04a5e01098b63a25731a5a21d_4)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(93,2-98,13)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBMap.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(93,2-98,13)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (FStar.RBMap.t
                x_f9b4393cc603a1faf096d292b75c2298_0
                x_f9b4393cc603a1faf096d292b75c2298_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(93,2-98,13)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(93,2-98,13)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_f9b4393cc603a1faf096d292b75c2298_1)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(93,2-98,13)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (FStar.RBMap.t
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1))
                        ;; def=FStar.RBMap.fst(92,35-95,21); use=FStar.RBMap.fst(93,8-95,21)
                        (=
                         x_26466fa04a5e01098b63a25731a5a21d_4
                         (FStar.RBMap.N
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1
                          (FStar.Pervasives.Native.Mktuple5
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBMap.color
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_f9b4393cc603a1faf096d292b75c2298_1
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x1
                           @x2
                           @x3
                           @x4
                           @x5))))
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 (Prims.pure_post U_zero Prims.bool))
                           ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(93,2-98,13)
                           (forall ((@x7 Term))
                            (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(93,2-98,13)
                             (Valid
                              ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(93,2-98,13)
                              (ApplyTT @x6 @x7))
                             :pattern ((ApplyTT @x6 @x7))
                             :qid @query.8)))
                          ;; def=Prims.fst(355,2-355,39); use=FStar.RBMap.fst(93,2-98,13)
                          (and
                           (implies
                            ;; def=FStar.RBMap.fst(96,7-96,13); use=FStar.RBMap.fst(96,7-96,13)
                            (=
                             (FStar.Class.Ord.Raw.op_Less_Question
                              U_zero
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_d9583e64aa7f9ce262d15ee355506c4e_2
                              x_d23e9099c156b3cbafddff381d638d4e_3
                              @x3)
                             (BoxBool true))
                            ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(96,25-96,26)
                            (or
                             label_2
                             ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(96,25-96,26)
                             (Valid
                              ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(96,25-96,26)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                               (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                               x_d9583e64aa7f9ce262d15ee355506c4e_2
                               x_d9583e64aa7f9ce262d15ee355506c4e_2))
                             ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(96,25-96,26)
                             (Valid
                              ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(96,25-96,26)
                              (Prims.precedes
                               U_zero
                               U_zero
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d23e9099c156b3cbafddff381d638d4e_3
                               x_d23e9099c156b3cbafddff381d638d4e_3))
                             ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(96,25-96,26)
                             (Valid
                              ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(96,25-96,26)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (FStar.RBMap.t
                                x_f9b4393cc603a1faf096d292b75c2298_0
                                x_f9b4393cc603a1faf096d292b75c2298_1)
                               (FStar.RBMap.t
                                x_f9b4393cc603a1faf096d292b75c2298_0
                                x_f9b4393cc603a1faf096d292b75c2298_1)
                               @x2
                               x_26466fa04a5e01098b63a25731a5a21d_4))))
                           (implies
                            ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(93,2-98,13)
                            (not
                             ;; def=FStar.RBMap.fst(96,7-96,13); use=FStar.RBMap.fst(96,7-96,13)
                             (=
                              (FStar.Class.Ord.Raw.op_Less_Question
                               U_zero
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d9583e64aa7f9ce262d15ee355506c4e_2
                               x_d23e9099c156b3cbafddff381d638d4e_3
                               @x3)
                              (BoxBool true)))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(93,2-98,13)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.bool)
                                ;; def=FStar.RBMap.fst(96,7-98,13); use=FStar.RBMap.fst(96,7-98,13)
                                (=
                                 (FStar.Class.Ord.Raw.op_Less_Question
                                  U_zero
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_d9583e64aa7f9ce262d15ee355506c4e_2
                                  x_d23e9099c156b3cbafddff381d638d4e_3
                                  @x3)
                                 @x7))
                               (forall ((@x8 Term))
                                (! (implies
                                  (and
                                   (HasType @x8 (Prims.pure_post U_zero Prims.bool))
                                   ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(93,2-98,13)
                                   (forall ((@x9 Term))
                                    (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(93,2-98,13)
                                     (Valid
                                      ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(93,2-98,13)
                                      (ApplyTT @x8 @x9))
                                     :pattern ((ApplyTT @x8 @x9))
                                     :qid @query.11))
                                   ;; def=FStar.RBMap.fst(97,12-97,18); use=FStar.RBMap.fst(97,12-97,18)
                                   (=
                                    (FStar.Class.Ord.Raw.op_Greater_Question
                                     U_zero
                                     x_f9b4393cc603a1faf096d292b75c2298_0
                                     x_d9583e64aa7f9ce262d15ee355506c4e_2
                                     x_d23e9099c156b3cbafddff381d638d4e_3
                                     @x3)
                                    (BoxBool true)))
                                  ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(97,30-97,31)
                                  (or
                                   label_3
                                   ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(97,30-97,31)
                                   (Valid
                                    ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(97,30-97,31)
                                    (Prims.precedes
                                     U_zero
                                     U_zero
                                     (FStar.Class.Ord.Raw.ord
                                      U_zero
                                      x_f9b4393cc603a1faf096d292b75c2298_0)
                                     (FStar.Class.Ord.Raw.ord
                                      U_zero
                                      x_f9b4393cc603a1faf096d292b75c2298_0)
                                     x_d9583e64aa7f9ce262d15ee355506c4e_2
                                     x_d9583e64aa7f9ce262d15ee355506c4e_2))
                                   ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(97,30-97,31)
                                   (Valid
                                    ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(97,30-97,31)
                                    (Prims.precedes
                                     U_zero
                                     U_zero
                                     x_f9b4393cc603a1faf096d292b75c2298_0
                                     x_f9b4393cc603a1faf096d292b75c2298_0
                                     x_d23e9099c156b3cbafddff381d638d4e_3
                                     x_d23e9099c156b3cbafddff381d638d4e_3))
                                   ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(97,30-97,31)
                                   (Valid
                                    ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(97,30-97,31)
                                    (Prims.precedes
                                     U_zero
                                     U_zero
                                     (FStar.RBMap.t
                                      x_f9b4393cc603a1faf096d292b75c2298_0
                                      x_f9b4393cc603a1faf096d292b75c2298_1)
                                     (FStar.RBMap.t
                                      x_f9b4393cc603a1faf096d292b75c2298_0
                                      x_f9b4393cc603a1faf096d292b75c2298_1)
                                     @x5
                                     x_26466fa04a5e01098b63a25731a5a21d_4))))
                                 :qid @query.10)))
                              :qid @query.9)))))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5)))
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

; QUERY ID: (FStar.RBMap.mem, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.bool))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(93,2-98,13)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(93,2-98,13)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(93,2-98,13)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(93,2-98,13)
      (and
       (implies
        ;; def=FStar.RBMap.fst(92,35-92,36); use=FStar.RBMap.fst(93,8-93,9)
        (and
         ;; def=FStar.RBMap.fst(92,35-92,36); use=FStar.RBMap.fst(93,8-93,9)
         (not
          ;; def=FStar.RBMap.fst(92,35-92,36); use=FStar.RBMap.fst(93,8-93,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_4)))
         ;; def=FStar.RBMap.fst(92,35-92,36); use=FStar.RBMap.fst(93,8-93,9)
         (not
          ;; def=FStar.RBMap.fst(92,35-92,36); use=FStar.RBMap.fst(93,8-93,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_4))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(93,2-98,13)
        (not
         ;; def=FStar.RBMap.fst(92,35-92,36); use=FStar.RBMap.fst(93,8-93,9)
         (BoxBool_proj_0
          (FStar.RBMap.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1
           x_26466fa04a5e01098b63a25731a5a21d_4)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(93,2-98,13)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBMap.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(93,2-98,13)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (FStar.RBMap.t
                x_f9b4393cc603a1faf096d292b75c2298_0
                x_f9b4393cc603a1faf096d292b75c2298_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(93,2-98,13)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(93,2-98,13)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_f9b4393cc603a1faf096d292b75c2298_1)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(93,2-98,13)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (FStar.RBMap.t
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1))
                        ;; def=FStar.RBMap.fst(92,35-95,21); use=FStar.RBMap.fst(93,8-95,21)
                        (=
                         x_26466fa04a5e01098b63a25731a5a21d_4
                         (FStar.RBMap.N
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1
                          (FStar.Pervasives.Native.Mktuple5
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBMap.color
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_f9b4393cc603a1faf096d292b75c2298_1
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x1
                           @x2
                           @x3
                           @x4
                           @x5))))
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 (Prims.pure_post U_zero Prims.bool))
                           ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(93,2-98,13)
                           (forall ((@x7 Term))
                            (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(93,2-98,13)
                             (Valid
                              ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(93,2-98,13)
                              (ApplyTT @x6 @x7))
                             :pattern ((ApplyTT @x6 @x7))
                             :qid @query.8)))
                          ;; def=Prims.fst(355,2-355,39); use=FStar.RBMap.fst(93,2-98,13)
                          (and
                           (implies
                            ;; def=FStar.RBMap.fst(96,7-96,13); use=FStar.RBMap.fst(96,7-96,13)
                            (=
                             (FStar.Class.Ord.Raw.op_Less_Question
                              U_zero
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_d9583e64aa7f9ce262d15ee355506c4e_2
                              x_d23e9099c156b3cbafddff381d638d4e_3
                              @x3)
                             (BoxBool true))
                            ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(96,25-96,26)
                            (or
                             label_2
                             ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(96,25-96,26)
                             (Valid
                              ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(96,25-96,26)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                               (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                               x_d9583e64aa7f9ce262d15ee355506c4e_2
                               x_d9583e64aa7f9ce262d15ee355506c4e_2))
                             ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(96,25-96,26)
                             (Valid
                              ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(96,25-96,26)
                              (Prims.precedes
                               U_zero
                               U_zero
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d23e9099c156b3cbafddff381d638d4e_3
                               x_d23e9099c156b3cbafddff381d638d4e_3))
                             ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(96,25-96,26)
                             (Valid
                              ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(96,25-96,26)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (FStar.RBMap.t
                                x_f9b4393cc603a1faf096d292b75c2298_0
                                x_f9b4393cc603a1faf096d292b75c2298_1)
                               (FStar.RBMap.t
                                x_f9b4393cc603a1faf096d292b75c2298_0
                                x_f9b4393cc603a1faf096d292b75c2298_1)
                               @x2
                               x_26466fa04a5e01098b63a25731a5a21d_4))))
                           (implies
                            ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(93,2-98,13)
                            (not
                             ;; def=FStar.RBMap.fst(96,7-96,13); use=FStar.RBMap.fst(96,7-96,13)
                             (=
                              (FStar.Class.Ord.Raw.op_Less_Question
                               U_zero
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d9583e64aa7f9ce262d15ee355506c4e_2
                               x_d23e9099c156b3cbafddff381d638d4e_3
                               @x3)
                              (BoxBool true)))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(93,2-98,13)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.bool)
                                ;; def=FStar.RBMap.fst(96,7-98,13); use=FStar.RBMap.fst(96,7-98,13)
                                (=
                                 (FStar.Class.Ord.Raw.op_Less_Question
                                  U_zero
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_d9583e64aa7f9ce262d15ee355506c4e_2
                                  x_d23e9099c156b3cbafddff381d638d4e_3
                                  @x3)
                                 @x7))
                               (forall ((@x8 Term))
                                (! (implies
                                  (and
                                   (HasType @x8 (Prims.pure_post U_zero Prims.bool))
                                   ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(93,2-98,13)
                                   (forall ((@x9 Term))
                                    (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(93,2-98,13)
                                     (Valid
                                      ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(93,2-98,13)
                                      (ApplyTT @x8 @x9))
                                     :pattern ((ApplyTT @x8 @x9))
                                     :qid @query.11))
                                   ;; def=FStar.RBMap.fst(97,12-97,18); use=FStar.RBMap.fst(97,12-97,18)
                                   (=
                                    (FStar.Class.Ord.Raw.op_Greater_Question
                                     U_zero
                                     x_f9b4393cc603a1faf096d292b75c2298_0
                                     x_d9583e64aa7f9ce262d15ee355506c4e_2
                                     x_d23e9099c156b3cbafddff381d638d4e_3
                                     @x3)
                                    (BoxBool true)))
                                  ;; def=FStar.RBMap.fst(92,14-98,13); use=FStar.RBMap.fst(97,30-97,31)
                                  (or
                                   label_3
                                   ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(97,30-97,31)
                                   (Valid
                                    ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(97,30-97,31)
                                    (Prims.precedes
                                     U_zero
                                     U_zero
                                     (FStar.Class.Ord.Raw.ord
                                      U_zero
                                      x_f9b4393cc603a1faf096d292b75c2298_0)
                                     (FStar.Class.Ord.Raw.ord
                                      U_zero
                                      x_f9b4393cc603a1faf096d292b75c2298_0)
                                     x_d9583e64aa7f9ce262d15ee355506c4e_2
                                     x_d9583e64aa7f9ce262d15ee355506c4e_2))
                                   ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(97,30-97,31)
                                   (Valid
                                    ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(97,30-97,31)
                                    (Prims.precedes
                                     U_zero
                                     U_zero
                                     x_f9b4393cc603a1faf096d292b75c2298_0
                                     x_f9b4393cc603a1faf096d292b75c2298_0
                                     x_d23e9099c156b3cbafddff381d638d4e_3
                                     x_d23e9099c156b3cbafddff381d638d4e_3))
                                   ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(97,30-97,31)
                                   (Valid
                                    ;; def=FStar.RBMap.fst(93,2-98,13); use=FStar.RBMap.fst(97,30-97,31)
                                    (Prims.precedes
                                     U_zero
                                     U_zero
                                     (FStar.RBMap.t
                                      x_f9b4393cc603a1faf096d292b75c2298_0
                                      x_f9b4393cc603a1faf096d292b75c2298_1)
                                     (FStar.RBMap.t
                                      x_f9b4393cc603a1faf096d292b75c2298_0
                                      x_f9b4393cc603a1faf096d292b75c2298_1)
                                     @x5
                                     x_26466fa04a5e01098b63a25731a5a21d_4))))
                                 :qid @query.10)))
                              :qid @query.9)))))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5)))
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

; QUERY ID: (FStar.RBMap.mem, 1)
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
(push) ;; push{1
; 'a : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_0 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_0
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_0 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_0))
; 'b : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_1 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_1
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_1 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_1))
; uu___5 : FStar.Class.Ord.Raw.ord 'a (FStar.Class.Ord.Raw.ord 'a)
(declare-fun x_d9583e64aa7f9ce262d15ee355506c4e_2 () Term)
; binder_x_d9583e64aa7f9ce262d15ee355506c4e_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_d9583e64aa7f9ce262d15ee355506c4e_2
   (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_d9583e64aa7f9ce262d15ee355506c4e_2))
; x : 'a ('a)
(declare-fun x_d23e9099c156b3cbafddff381d638d4e_3 () Term)
; binder_x_d23e9099c156b3cbafddff381d638d4e_3
;;; Fact-ids: 
(assert
 (! (HasType x_d23e9099c156b3cbafddff381d638d4e_3 x_f9b4393cc603a1faf096d292b75c2298_0)
  :named binder_x_d23e9099c156b3cbafddff381d638d4e_3))
; m : FStar.RBMap.t 'a 'b (FStar.RBMap.t 'a 'b)
(declare-fun x_26466fa04a5e01098b63a25731a5a21d_4 () Term)
; binder_x_26466fa04a5e01098b63a25731a5a21d_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_26466fa04a5e01098b63a25731a5a21d_4
   (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1))
  :named binder_x_26466fa04a5e01098b63a25731a5a21d_4))
(declare-fun Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(100,17-106,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
  :named refinement_kinding_Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(100,17-106,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBMap.t @x2 @x5))
      ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(100,17-106,16)
      ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(100,17-106,16)
      (or
       ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(101,2-106,16)
       (Valid
        ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(101,2-106,16)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.Class.Ord.Raw.ord U_zero @x2)
         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
         @x3
         x_d9583e64aa7f9ce262d15ee355506c4e_2))
       ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(100,17-106,16)
       (and
        ;; def=FStar.RBMap.fst(100,17-100,24); use=FStar.RBMap.fst(100,17-100,24)
        (Valid
         ;; def=FStar.RBMap.fst(100,17-100,24); use=FStar.RBMap.fst(100,17-100,24)
         (Prims.op_Equals_Equals_Equals
          U_zero
          (FStar.Class.Ord.Raw.ord U_zero @x2)
          (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
          @x3
          x_d9583e64aa7f9ce262d15ee355506c4e_2))
        ;; def=FStar.RBMap.fst(100,29-106,16); use=FStar.RBMap.fst(100,29-106,16)
        (or
         ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(101,2-106,16)
         (Valid
          ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(101,2-106,16)
          (Prims.precedes
           U_zero
           U_zero
           @x2
           x_f9b4393cc603a1faf096d292b75c2298_0
           @x4
           x_d23e9099c156b3cbafddff381d638d4e_3))
         ;; def=FStar.RBMap.fst(100,29-106,16); use=FStar.RBMap.fst(100,29-106,16)
         (and
          ;; def=FStar.RBMap.fst(100,29-100,30); use=FStar.RBMap.fst(100,29-100,30)
          (Valid
           ;; def=FStar.RBMap.fst(100,29-100,30); use=FStar.RBMap.fst(100,29-100,30)
           (Prims.op_Equals_Equals_Equals
            U_zero
            @x2
            x_f9b4393cc603a1faf096d292b75c2298_0
            @x4
            x_d23e9099c156b3cbafddff381d638d4e_3))
          ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(101,2-106,16)
          (Valid
           ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(101,2-106,16)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.RBMap.t @x2 @x5)
            (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
            @x1
            x_26466fa04a5e01098b63a25731a5a21d_4))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
  :named refinement_interpretation_Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
; haseq for Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(100,17-106,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (FStar.RBMap.t @x0 @x3))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
  :named haseqTm_refine_a4f1049468d5ed4e4d9a4f714a4044be))
(declare-fun FStar.RBMap.lookup (Term Term Term Term Term) Term)

; {| _: ord 'a |} -> x: 'a -> m: t 'a 'b {_ << _ \/ _ === _ /\ (x << x \/ x === x /\ m << m)}   -> option 'b
(declare-fun Tm_arrow_1f7c31590cfc4b0ca25d62408403723a () Term)
; kinding_Tm_arrow_1f7c31590cfc4b0ca25d62408403723a
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_1f7c31590cfc4b0ca25d62408403723a (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_1f7c31590cfc4b0ca25d62408403723a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(100,17-106,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1f7c31590cfc4b0ca25d62408403723a)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1f7c31590cfc4b0ca25d62408403723a))
    :qid FStar.RBMap_pre_typing_Tm_arrow_1f7c31590cfc4b0ca25d62408403723a))
  :named FStar.RBMap_pre_typing_Tm_arrow_1f7c31590cfc4b0ca25d62408403723a))
; interpretation_Tm_arrow_1f7c31590cfc4b0ca25d62408403723a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(100,17-106,16)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1f7c31590cfc4b0ca25d62408403723a)
     (and
      ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(100,17-106,16)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x1 @x3 @x4 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) @x5)
          (FStar.Pervasives.Native.option U_zero @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) @x5))
        :qid FStar.RBMap_interpretation_Tm_arrow_1f7c31590cfc4b0ca25d62408403723a.1))
      (IsTotFun @x0)
      ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(100,17-106,16)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBMap_interpretation_Tm_arrow_1f7c31590cfc4b0ca25d62408403723a.2))
      ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(100,17-106,16)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (Tm_type U_zero)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBMap_interpretation_Tm_arrow_1f7c31590cfc4b0ca25d62408403723a.3))
      ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(100,17-106,16)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (FStar.Class.Ord.Raw.ord U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBMap_interpretation_Tm_arrow_1f7c31590cfc4b0ca25d62408403723a.4))
      ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(100,17-106,16)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x4 @x1))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid FStar.RBMap_interpretation_Tm_arrow_1f7c31590cfc4b0ca25d62408403723a.5))))
    :pattern ((HasTypeZ @x0 Tm_arrow_1f7c31590cfc4b0ca25d62408403723a))
    :qid FStar.RBMap_interpretation_Tm_arrow_1f7c31590cfc4b0ca25d62408403723a))
  :named FStar.RBMap_interpretation_Tm_arrow_1f7c31590cfc4b0ca25d62408403723a))
(declare-fun FStar.RBMap.lookup@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(100,8-100,14); use=FStar.RBMap.fst(100,8-100,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.lookup@tok @x0) @x1) @x2) @x3) @x4)
     (FStar.RBMap.lookup @x0 @x1 @x2 @x3 @x4))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.lookup@tok @x0) @x1) @x2) @x3) @x4))
    :qid token_correspondence_FStar.RBMap.lookup))
  :named token_correspondence_FStar.RBMap.lookup))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(100,8-100,14); use=FStar.RBMap.fst(100,8-100,14)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBMap.lookup@tok Tm_arrow_1f7c31590cfc4b0ca25d62408403723a))
     ;; def=FStar.RBMap.fst(100,8-100,14); use=FStar.RBMap.fst(100,8-100,14)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.lookup@tok @x1) @x2) @x3) @x4) @x5)
        (FStar.RBMap.lookup @x1 @x2 @x3 @x4 @x5))
       :pattern ((FStar.RBMap.lookup @x1 @x2 @x3 @x4 @x5))
       :qid function_token_typing_FStar.RBMap.lookup.1)))
    :pattern ((ApplyTT @x0 FStar.RBMap.lookup@tok))
    :qid function_token_typing_FStar.RBMap.lookup))
  :named function_token_typing_FStar.RBMap.lookup))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(100,8-100,14); use=FStar.RBMap.fst(100,8-100,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x3 @x0)
      (HasType @x4 (Tm_refine_a4f1049468d5ed4e4d9a4f714a4044be @x0 @x2 @x3 @x1)))
     (HasType (FStar.RBMap.lookup @x0 @x1 @x2 @x3 @x4) (FStar.Pervasives.Native.option U_zero @x1)))
    :pattern ((FStar.RBMap.lookup @x0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.RBMap.lookup))
  :named typing_FStar.RBMap.lookup))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.Pervasives.Native.option 'b)).
;   (forall (x: FStar.Pervasives.Native.option 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(L? m) /\ ~(N? m) ==> Prims.l_False) /\
;   (~(L? m) ==>
;     (forall (b: FStar.RBMap.color)
;         (b: FStar.RBMap.t 'a 'b)
;         (b: 'a)
;         (b: 'b)
;         (b: FStar.RBMap.t 'a 'b).
;         m == FStar.RBMap.N (b, b, b, b, b) ==>
;         (forall (k: Prims.pure_post (FStar.Pervasives.Native.option 'b)).
;             (forall (x: FStar.Pervasives.Native.option 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;             (x <? b == true ==> _ << _ \/ (x << x \/ b << m)) /\
;             (~(x <? b = true) ==>
;               (forall (b: Prims.bool).
;                   x <? b == b ==>
;                   (forall (k: Prims.pure_post (FStar.Pervasives.Native.option 'b)).
;                       (forall (x: FStar.Pervasives.Native.option 'b).
;                           {:pattern Prims.guard_free (k x)}
;                           k x) ==>
;                       x >? b == true ==> _ << _ \/ (x << x \/ b << m)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lookup’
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
         U_zero
         (FStar.Pervasives.Native.option U_zero x_f9b4393cc603a1faf096d292b75c2298_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(101,2-106,16)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(101,2-106,16)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(101,2-106,16)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(101,2-106,16)
      (and
       (implies
        ;; def=FStar.RBMap.fst(100,38-100,39); use=FStar.RBMap.fst(101,8-101,9)
        (and
         ;; def=FStar.RBMap.fst(100,38-100,39); use=FStar.RBMap.fst(101,8-101,9)
         (not
          ;; def=FStar.RBMap.fst(100,38-100,39); use=FStar.RBMap.fst(101,8-101,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_4)))
         ;; def=FStar.RBMap.fst(100,38-100,39); use=FStar.RBMap.fst(101,8-101,9)
         (not
          ;; def=FStar.RBMap.fst(100,38-100,39); use=FStar.RBMap.fst(101,8-101,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_4))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(101,2-106,16)
        (not
         ;; def=FStar.RBMap.fst(100,38-100,39); use=FStar.RBMap.fst(101,8-101,9)
         (BoxBool_proj_0
          (FStar.RBMap.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1
           x_26466fa04a5e01098b63a25731a5a21d_4)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(101,2-106,16)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBMap.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(101,2-106,16)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (FStar.RBMap.t
                x_f9b4393cc603a1faf096d292b75c2298_0
                x_f9b4393cc603a1faf096d292b75c2298_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(101,2-106,16)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(101,2-106,16)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_f9b4393cc603a1faf096d292b75c2298_1)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(101,2-106,16)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (FStar.RBMap.t
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1))
                        ;; def=FStar.RBMap.fst(100,38-103,22); use=FStar.RBMap.fst(101,8-103,22)
                        (=
                         x_26466fa04a5e01098b63a25731a5a21d_4
                         (FStar.RBMap.N
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1
                          (FStar.Pervasives.Native.Mktuple5
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBMap.color
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_f9b4393cc603a1faf096d292b75c2298_1
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x1
                           @x2
                           @x3
                           @x4
                           @x5))))
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType
                            @x6
                            (Prims.pure_post
                             U_zero
                             (FStar.Pervasives.Native.option
                              U_zero
                              x_f9b4393cc603a1faf096d292b75c2298_1)))
                           ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(101,2-106,16)
                           (forall ((@x7 Term))
                            (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(101,2-106,16)
                             (Valid
                              ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(101,2-106,16)
                              (ApplyTT @x6 @x7))
                             :pattern ((ApplyTT @x6 @x7))
                             :qid @query.8)))
                          ;; def=Prims.fst(355,2-355,39); use=FStar.RBMap.fst(101,2-106,16)
                          (and
                           (implies
                            ;; def=FStar.RBMap.fst(104,7-104,13); use=FStar.RBMap.fst(104,7-104,13)
                            (=
                             (FStar.Class.Ord.Raw.op_Less_Question
                              U_zero
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_d9583e64aa7f9ce262d15ee355506c4e_2
                              x_d23e9099c156b3cbafddff381d638d4e_3
                              @x3)
                             (BoxBool true))
                            ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(104,28-104,29)
                            (or
                             label_2
                             ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(104,28-104,29)
                             (Valid
                              ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(104,28-104,29)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                               (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                               x_d9583e64aa7f9ce262d15ee355506c4e_2
                               x_d9583e64aa7f9ce262d15ee355506c4e_2))
                             ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(104,28-104,29)
                             (Valid
                              ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(104,28-104,29)
                              (Prims.precedes
                               U_zero
                               U_zero
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d23e9099c156b3cbafddff381d638d4e_3
                               x_d23e9099c156b3cbafddff381d638d4e_3))
                             ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(104,28-104,29)
                             (Valid
                              ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(104,28-104,29)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (FStar.RBMap.t
                                x_f9b4393cc603a1faf096d292b75c2298_0
                                x_f9b4393cc603a1faf096d292b75c2298_1)
                               (FStar.RBMap.t
                                x_f9b4393cc603a1faf096d292b75c2298_0
                                x_f9b4393cc603a1faf096d292b75c2298_1)
                               @x2
                               x_26466fa04a5e01098b63a25731a5a21d_4))))
                           (implies
                            ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(101,2-106,16)
                            (not
                             ;; def=FStar.RBMap.fst(104,7-104,13); use=FStar.RBMap.fst(104,7-104,13)
                             (=
                              (FStar.Class.Ord.Raw.op_Less_Question
                               U_zero
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d9583e64aa7f9ce262d15ee355506c4e_2
                               x_d23e9099c156b3cbafddff381d638d4e_3
                               @x3)
                              (BoxBool true)))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(101,2-106,16)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.bool)
                                ;; def=FStar.RBMap.fst(104,7-106,16); use=FStar.RBMap.fst(104,7-106,16)
                                (=
                                 (FStar.Class.Ord.Raw.op_Less_Question
                                  U_zero
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_d9583e64aa7f9ce262d15ee355506c4e_2
                                  x_d23e9099c156b3cbafddff381d638d4e_3
                                  @x3)
                                 @x7))
                               (forall ((@x8 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x8
                                    (Prims.pure_post
                                     U_zero
                                     (FStar.Pervasives.Native.option
                                      U_zero
                                      x_f9b4393cc603a1faf096d292b75c2298_1)))
                                   ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(101,2-106,16)
                                   (forall ((@x9 Term))
                                    (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(101,2-106,16)
                                     (Valid
                                      ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(101,2-106,16)
                                      (ApplyTT @x8 @x9))
                                     :pattern ((ApplyTT @x8 @x9))
                                     :qid @query.11))
                                   ;; def=FStar.RBMap.fst(105,12-105,18); use=FStar.RBMap.fst(105,12-105,18)
                                   (=
                                    (FStar.Class.Ord.Raw.op_Greater_Question
                                     U_zero
                                     x_f9b4393cc603a1faf096d292b75c2298_0
                                     x_d9583e64aa7f9ce262d15ee355506c4e_2
                                     x_d23e9099c156b3cbafddff381d638d4e_3
                                     @x3)
                                    (BoxBool true)))
                                  ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(105,33-105,34)
                                  (or
                                   label_3
                                   ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(105,33-105,34)
                                   (Valid
                                    ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(105,33-105,34)
                                    (Prims.precedes
                                     U_zero
                                     U_zero
                                     (FStar.Class.Ord.Raw.ord
                                      U_zero
                                      x_f9b4393cc603a1faf096d292b75c2298_0)
                                     (FStar.Class.Ord.Raw.ord
                                      U_zero
                                      x_f9b4393cc603a1faf096d292b75c2298_0)
                                     x_d9583e64aa7f9ce262d15ee355506c4e_2
                                     x_d9583e64aa7f9ce262d15ee355506c4e_2))
                                   ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(105,33-105,34)
                                   (Valid
                                    ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(105,33-105,34)
                                    (Prims.precedes
                                     U_zero
                                     U_zero
                                     x_f9b4393cc603a1faf096d292b75c2298_0
                                     x_f9b4393cc603a1faf096d292b75c2298_0
                                     x_d23e9099c156b3cbafddff381d638d4e_3
                                     x_d23e9099c156b3cbafddff381d638d4e_3))
                                   ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(105,33-105,34)
                                   (Valid
                                    ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(105,33-105,34)
                                    (Prims.precedes
                                     U_zero
                                     U_zero
                                     (FStar.RBMap.t
                                      x_f9b4393cc603a1faf096d292b75c2298_0
                                      x_f9b4393cc603a1faf096d292b75c2298_1)
                                     (FStar.RBMap.t
                                      x_f9b4393cc603a1faf096d292b75c2298_0
                                      x_f9b4393cc603a1faf096d292b75c2298_1)
                                     @x5
                                     x_26466fa04a5e01098b63a25731a5a21d_4))))
                                 :qid @query.10)))
                              :qid @query.9)))))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5)))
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

; QUERY ID: (FStar.RBMap.lookup, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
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
         U_zero
         (FStar.Pervasives.Native.option U_zero x_f9b4393cc603a1faf096d292b75c2298_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(101,2-106,16)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(101,2-106,16)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(101,2-106,16)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(101,2-106,16)
      (and
       (implies
        ;; def=FStar.RBMap.fst(100,38-100,39); use=FStar.RBMap.fst(101,8-101,9)
        (and
         ;; def=FStar.RBMap.fst(100,38-100,39); use=FStar.RBMap.fst(101,8-101,9)
         (not
          ;; def=FStar.RBMap.fst(100,38-100,39); use=FStar.RBMap.fst(101,8-101,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_4)))
         ;; def=FStar.RBMap.fst(100,38-100,39); use=FStar.RBMap.fst(101,8-101,9)
         (not
          ;; def=FStar.RBMap.fst(100,38-100,39); use=FStar.RBMap.fst(101,8-101,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_4))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(101,2-106,16)
        (not
         ;; def=FStar.RBMap.fst(100,38-100,39); use=FStar.RBMap.fst(101,8-101,9)
         (BoxBool_proj_0
          (FStar.RBMap.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1
           x_26466fa04a5e01098b63a25731a5a21d_4)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(101,2-106,16)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBMap.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(101,2-106,16)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (FStar.RBMap.t
                x_f9b4393cc603a1faf096d292b75c2298_0
                x_f9b4393cc603a1faf096d292b75c2298_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(101,2-106,16)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(101,2-106,16)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_f9b4393cc603a1faf096d292b75c2298_1)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(101,2-106,16)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (FStar.RBMap.t
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1))
                        ;; def=FStar.RBMap.fst(100,38-103,22); use=FStar.RBMap.fst(101,8-103,22)
                        (=
                         x_26466fa04a5e01098b63a25731a5a21d_4
                         (FStar.RBMap.N
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1
                          (FStar.Pervasives.Native.Mktuple5
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBMap.color
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_f9b4393cc603a1faf096d292b75c2298_1
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x1
                           @x2
                           @x3
                           @x4
                           @x5))))
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType
                            @x6
                            (Prims.pure_post
                             U_zero
                             (FStar.Pervasives.Native.option
                              U_zero
                              x_f9b4393cc603a1faf096d292b75c2298_1)))
                           ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(101,2-106,16)
                           (forall ((@x7 Term))
                            (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(101,2-106,16)
                             (Valid
                              ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(101,2-106,16)
                              (ApplyTT @x6 @x7))
                             :pattern ((ApplyTT @x6 @x7))
                             :qid @query.8)))
                          ;; def=Prims.fst(355,2-355,39); use=FStar.RBMap.fst(101,2-106,16)
                          (and
                           (implies
                            ;; def=FStar.RBMap.fst(104,7-104,13); use=FStar.RBMap.fst(104,7-104,13)
                            (=
                             (FStar.Class.Ord.Raw.op_Less_Question
                              U_zero
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_d9583e64aa7f9ce262d15ee355506c4e_2
                              x_d23e9099c156b3cbafddff381d638d4e_3
                              @x3)
                             (BoxBool true))
                            ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(104,28-104,29)
                            (or
                             label_2
                             ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(104,28-104,29)
                             (Valid
                              ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(104,28-104,29)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                               (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                               x_d9583e64aa7f9ce262d15ee355506c4e_2
                               x_d9583e64aa7f9ce262d15ee355506c4e_2))
                             ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(104,28-104,29)
                             (Valid
                              ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(104,28-104,29)
                              (Prims.precedes
                               U_zero
                               U_zero
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d23e9099c156b3cbafddff381d638d4e_3
                               x_d23e9099c156b3cbafddff381d638d4e_3))
                             ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(104,28-104,29)
                             (Valid
                              ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(104,28-104,29)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (FStar.RBMap.t
                                x_f9b4393cc603a1faf096d292b75c2298_0
                                x_f9b4393cc603a1faf096d292b75c2298_1)
                               (FStar.RBMap.t
                                x_f9b4393cc603a1faf096d292b75c2298_0
                                x_f9b4393cc603a1faf096d292b75c2298_1)
                               @x2
                               x_26466fa04a5e01098b63a25731a5a21d_4))))
                           (implies
                            ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(101,2-106,16)
                            (not
                             ;; def=FStar.RBMap.fst(104,7-104,13); use=FStar.RBMap.fst(104,7-104,13)
                             (=
                              (FStar.Class.Ord.Raw.op_Less_Question
                               U_zero
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d9583e64aa7f9ce262d15ee355506c4e_2
                               x_d23e9099c156b3cbafddff381d638d4e_3
                               @x3)
                              (BoxBool true)))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(101,2-106,16)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.bool)
                                ;; def=FStar.RBMap.fst(104,7-106,16); use=FStar.RBMap.fst(104,7-106,16)
                                (=
                                 (FStar.Class.Ord.Raw.op_Less_Question
                                  U_zero
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_d9583e64aa7f9ce262d15ee355506c4e_2
                                  x_d23e9099c156b3cbafddff381d638d4e_3
                                  @x3)
                                 @x7))
                               (forall ((@x8 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x8
                                    (Prims.pure_post
                                     U_zero
                                     (FStar.Pervasives.Native.option
                                      U_zero
                                      x_f9b4393cc603a1faf096d292b75c2298_1)))
                                   ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(101,2-106,16)
                                   (forall ((@x9 Term))
                                    (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(101,2-106,16)
                                     (Valid
                                      ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(101,2-106,16)
                                      (ApplyTT @x8 @x9))
                                     :pattern ((ApplyTT @x8 @x9))
                                     :qid @query.11))
                                   ;; def=FStar.RBMap.fst(105,12-105,18); use=FStar.RBMap.fst(105,12-105,18)
                                   (=
                                    (FStar.Class.Ord.Raw.op_Greater_Question
                                     U_zero
                                     x_f9b4393cc603a1faf096d292b75c2298_0
                                     x_d9583e64aa7f9ce262d15ee355506c4e_2
                                     x_d23e9099c156b3cbafddff381d638d4e_3
                                     @x3)
                                    (BoxBool true)))
                                  ;; def=FStar.RBMap.fst(100,17-106,16); use=FStar.RBMap.fst(105,33-105,34)
                                  (or
                                   label_3
                                   ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(105,33-105,34)
                                   (Valid
                                    ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(105,33-105,34)
                                    (Prims.precedes
                                     U_zero
                                     U_zero
                                     (FStar.Class.Ord.Raw.ord
                                      U_zero
                                      x_f9b4393cc603a1faf096d292b75c2298_0)
                                     (FStar.Class.Ord.Raw.ord
                                      U_zero
                                      x_f9b4393cc603a1faf096d292b75c2298_0)
                                     x_d9583e64aa7f9ce262d15ee355506c4e_2
                                     x_d9583e64aa7f9ce262d15ee355506c4e_2))
                                   ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(105,33-105,34)
                                   (Valid
                                    ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(105,33-105,34)
                                    (Prims.precedes
                                     U_zero
                                     U_zero
                                     x_f9b4393cc603a1faf096d292b75c2298_0
                                     x_f9b4393cc603a1faf096d292b75c2298_0
                                     x_d23e9099c156b3cbafddff381d638d4e_3
                                     x_d23e9099c156b3cbafddff381d638d4e_3))
                                   ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(105,33-105,34)
                                   (Valid
                                    ;; def=FStar.RBMap.fst(101,2-106,16); use=FStar.RBMap.fst(105,33-105,34)
                                    (Prims.precedes
                                     U_zero
                                     U_zero
                                     (FStar.RBMap.t
                                      x_f9b4393cc603a1faf096d292b75c2298_0
                                      x_f9b4393cc603a1faf096d292b75c2298_1)
                                     (FStar.RBMap.t
                                      x_f9b4393cc603a1faf096d292b75c2298_0
                                      x_f9b4393cc603a1faf096d292b75c2298_1)
                                     @x5
                                     x_26466fa04a5e01098b63a25731a5a21d_4))))
                                 :qid @query.10)))
                              :qid @query.9)))))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5)))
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

; QUERY ID: (FStar.RBMap.lookup, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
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
(push) ;; push{1
; 'a : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_0 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_0
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_0 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_0))
; 'b : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_1 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_1
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_1 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_1))
; s : FStar.RBMap.t 'a 'b (FStar.RBMap.t 'a 'b)
(declare-fun x_26466fa04a5e01098b63a25731a5a21d_2 () Term)
; binder_x_26466fa04a5e01098b63a25731a5a21d_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_26466fa04a5e01098b63a25731a5a21d_2
   (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1))
  :named binder_x_26466fa04a5e01098b63a25731a5a21d_2))
(declare-fun Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(109,2-111,46)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc))
  :named refinement_kinding_Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(109,2-111,46)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBMap.t @x2 @x3))
      ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(109,2-111,46)
      ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(109,2-111,46)
      (Valid
       ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(109,2-111,46)
       (Prims.precedes
        U_zero
        U_zero
        (FStar.RBMap.t @x2 @x3)
        (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
        @x1
        x_26466fa04a5e01098b63a25731a5a21d_2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc))
  :named refinement_interpretation_Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc))
; haseq for Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(109,2-111,46)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.RBMap.t @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc @x0 @x1))))
    :qid haseqTm_refine_f7710d84783c2e4b73edc8b0f514b2fc))
  :named haseqTm_refine_f7710d84783c2e4b73edc8b0f514b2fc))
(declare-fun FStar.RBMap.keys (Term Term Term) Term)

; s: t 'a 'b {s << s} -> list 'a
(declare-fun Tm_arrow_65e2758e1e51014f11828f15cc604ad8 () Term)
; kinding_Tm_arrow_65e2758e1e51014f11828f15cc604ad8
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_65e2758e1e51014f11828f15cc604ad8 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_65e2758e1e51014f11828f15cc604ad8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(108,8-111,46)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_65e2758e1e51014f11828f15cc604ad8)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_65e2758e1e51014f11828f15cc604ad8))
    :qid FStar.RBMap_pre_typing_Tm_arrow_65e2758e1e51014f11828f15cc604ad8))
  :named FStar.RBMap_pre_typing_Tm_arrow_65e2758e1e51014f11828f15cc604ad8))
; interpretation_Tm_arrow_65e2758e1e51014f11828f15cc604ad8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(108,8-111,46)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_65e2758e1e51014f11828f15cc604ad8)
     (and
      ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(108,8-111,46)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc @x1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) (Prims.list U_zero @x1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBMap_interpretation_Tm_arrow_65e2758e1e51014f11828f15cc604ad8.1))
      (IsTotFun @x0)
      ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(108,8-111,46)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBMap_interpretation_Tm_arrow_65e2758e1e51014f11828f15cc604ad8.2))
      ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(108,8-111,46)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (Tm_type U_zero)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBMap_interpretation_Tm_arrow_65e2758e1e51014f11828f15cc604ad8.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_65e2758e1e51014f11828f15cc604ad8))
    :qid FStar.RBMap_interpretation_Tm_arrow_65e2758e1e51014f11828f15cc604ad8))
  :named FStar.RBMap_interpretation_Tm_arrow_65e2758e1e51014f11828f15cc604ad8))
(declare-fun FStar.RBMap.keys@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(108,8-108,12); use=FStar.RBMap.fst(108,8-108,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.keys@tok @x0) @x1) @x2)
     (FStar.RBMap.keys @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.RBMap.keys@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.RBMap.keys))
  :named token_correspondence_FStar.RBMap.keys))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(108,8-108,12); use=FStar.RBMap.fst(108,8-108,12)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBMap.keys@tok Tm_arrow_65e2758e1e51014f11828f15cc604ad8))
     ;; def=FStar.RBMap.fst(108,8-108,12); use=FStar.RBMap.fst(108,8-108,12)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.keys@tok @x1) @x2) @x3)
        (FStar.RBMap.keys @x1 @x2 @x3))
       :pattern ((FStar.RBMap.keys @x1 @x2 @x3))
       :qid function_token_typing_FStar.RBMap.keys.1)))
    :pattern ((ApplyTT @x0 FStar.RBMap.keys@tok))
    :qid function_token_typing_FStar.RBMap.keys))
  :named function_token_typing_FStar.RBMap.keys))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(108,8-108,12); use=FStar.RBMap.fst(108,8-108,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc @x0 @x1)))
     (HasType (FStar.RBMap.keys @x0 @x1 @x2) (Prims.list U_zero @x0)))
    :pattern ((FStar.RBMap.keys @x0 @x1 @x2))
    :qid typing_FStar.RBMap.keys))
  :named typing_FStar.RBMap.keys))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list 'a)).
;   (forall (x: Prims.list 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(L? s) /\ ~(N? s) ==> Prims.l_False) /\
;   (~(L? s) ==>
;     (forall (b: FStar.RBMap.color)
;         (b: FStar.RBMap.t 'a 'b)
;         (b: 'a)
;         (b: 'b)
;         (b: FStar.RBMap.t 'a 'b).
;         s == FStar.RBMap.N (b, b, b, b, b) ==>
;         b << s /\
;         (forall (any_result: FStar.RBMap.t 'a 'b).
;             b == any_result ==>
;             (forall (any_result: Prims.list 'a). FStar.RBMap.keys b == any_result ==> b << s))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec keys’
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
        (Prims.pure_post U_zero (Prims.list U_zero x_f9b4393cc603a1faf096d292b75c2298_0)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(109,2-111,46)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(109,2-111,46)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(109,2-111,46)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(109,2-111,46)
      (and
       (implies
        ;; def=FStar.RBMap.fst(108,14-108,15); use=FStar.RBMap.fst(109,8-109,9)
        (and
         ;; def=FStar.RBMap.fst(108,14-108,15); use=FStar.RBMap.fst(109,8-109,9)
         (not
          ;; def=FStar.RBMap.fst(108,14-108,15); use=FStar.RBMap.fst(109,8-109,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_2)))
         ;; def=FStar.RBMap.fst(108,14-108,15); use=FStar.RBMap.fst(109,8-109,9)
         (not
          ;; def=FStar.RBMap.fst(108,14-108,15); use=FStar.RBMap.fst(109,8-109,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(109,2-111,46)
        (not
         ;; def=FStar.RBMap.fst(108,14-108,15); use=FStar.RBMap.fst(109,8-109,9)
         (BoxBool_proj_0
          (FStar.RBMap.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1
           x_26466fa04a5e01098b63a25731a5a21d_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(109,2-111,46)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBMap.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(109,2-111,46)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (FStar.RBMap.t
                x_f9b4393cc603a1faf096d292b75c2298_0
                x_f9b4393cc603a1faf096d292b75c2298_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(109,2-111,46)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(109,2-111,46)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_f9b4393cc603a1faf096d292b75c2298_1)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(109,2-111,46)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (FStar.RBMap.t
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1))
                        ;; def=FStar.RBMap.fst(108,14-111,21); use=FStar.RBMap.fst(109,8-111,21)
                        (=
                         x_26466fa04a5e01098b63a25731a5a21d_2
                         (FStar.RBMap.N
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1
                          (FStar.Pervasives.Native.Mktuple5
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBMap.color
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_f9b4393cc603a1faf096d292b75c2298_1
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x1
                           @x2
                           @x3
                           @x4
                           @x5))))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(109,2-111,46)
                       (and
                        ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(111,30-111,31)
                        (or
                         label_2
                         ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(111,30-111,31)
                         (Valid
                          ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(111,30-111,31)
                          (Prims.precedes
                           U_zero
                           U_zero
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x2
                           x_26466fa04a5e01098b63a25731a5a21d_2)))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(109,2-111,46)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType
                             @x6
                             (FStar.RBMap.t
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_f9b4393cc603a1faf096d292b75c2298_1))
                            ;; def=FStar.RBMap.fsti(43,10-43,11); use=FStar.RBMap.fst(109,2-111,46)
                            (= @x2 @x6))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(109,2-111,46)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType @x7 (Prims.list U_zero x_f9b4393cc603a1faf096d292b75c2298_0))
                               ;; def=FStar.List.Tot.Base.fst(124,10-124,11); use=FStar.RBMap.fst(109,2-111,46)
                               (=
                                (FStar.RBMap.keys
                                 x_f9b4393cc603a1faf096d292b75c2298_0
                                 x_f9b4393cc603a1faf096d292b75c2298_1
                                 @x2)
                                @x7))
                              ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(111,45-111,46)
                              (or
                               label_3
                               ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(111,45-111,46)
                               (Valid
                                ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(111,45-111,46)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 (FStar.RBMap.t
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_1)
                                 (FStar.RBMap.t
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_1)
                                 @x5
                                 x_26466fa04a5e01098b63a25731a5a21d_2))))
                             :qid @query.8)))
                          :qid @query.7))))
                      :qid @query.6)))
                   :qid @query.5)))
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

; QUERY ID: (FStar.RBMap.keys, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.pure_post U_zero (Prims.list U_zero x_f9b4393cc603a1faf096d292b75c2298_0)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(109,2-111,46)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(109,2-111,46)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(109,2-111,46)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(109,2-111,46)
      (and
       (implies
        ;; def=FStar.RBMap.fst(108,14-108,15); use=FStar.RBMap.fst(109,8-109,9)
        (and
         ;; def=FStar.RBMap.fst(108,14-108,15); use=FStar.RBMap.fst(109,8-109,9)
         (not
          ;; def=FStar.RBMap.fst(108,14-108,15); use=FStar.RBMap.fst(109,8-109,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_2)))
         ;; def=FStar.RBMap.fst(108,14-108,15); use=FStar.RBMap.fst(109,8-109,9)
         (not
          ;; def=FStar.RBMap.fst(108,14-108,15); use=FStar.RBMap.fst(109,8-109,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(109,2-111,46)
        (not
         ;; def=FStar.RBMap.fst(108,14-108,15); use=FStar.RBMap.fst(109,8-109,9)
         (BoxBool_proj_0
          (FStar.RBMap.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1
           x_26466fa04a5e01098b63a25731a5a21d_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(109,2-111,46)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBMap.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(109,2-111,46)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (FStar.RBMap.t
                x_f9b4393cc603a1faf096d292b75c2298_0
                x_f9b4393cc603a1faf096d292b75c2298_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(109,2-111,46)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(109,2-111,46)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_f9b4393cc603a1faf096d292b75c2298_1)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(109,2-111,46)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (FStar.RBMap.t
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1))
                        ;; def=FStar.RBMap.fst(108,14-111,21); use=FStar.RBMap.fst(109,8-111,21)
                        (=
                         x_26466fa04a5e01098b63a25731a5a21d_2
                         (FStar.RBMap.N
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1
                          (FStar.Pervasives.Native.Mktuple5
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBMap.color
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_f9b4393cc603a1faf096d292b75c2298_1
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x1
                           @x2
                           @x3
                           @x4
                           @x5))))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(109,2-111,46)
                       (and
                        ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(111,30-111,31)
                        (or
                         label_2
                         ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(111,30-111,31)
                         (Valid
                          ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(111,30-111,31)
                          (Prims.precedes
                           U_zero
                           U_zero
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x2
                           x_26466fa04a5e01098b63a25731a5a21d_2)))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(109,2-111,46)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType
                             @x6
                             (FStar.RBMap.t
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_f9b4393cc603a1faf096d292b75c2298_1))
                            ;; def=FStar.RBMap.fsti(43,10-43,11); use=FStar.RBMap.fst(109,2-111,46)
                            (= @x2 @x6))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(109,2-111,46)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType @x7 (Prims.list U_zero x_f9b4393cc603a1faf096d292b75c2298_0))
                               ;; def=FStar.List.Tot.Base.fst(124,10-124,11); use=FStar.RBMap.fst(109,2-111,46)
                               (=
                                (FStar.RBMap.keys
                                 x_f9b4393cc603a1faf096d292b75c2298_0
                                 x_f9b4393cc603a1faf096d292b75c2298_1
                                 @x2)
                                @x7))
                              ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(111,45-111,46)
                              (or
                               label_3
                               ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(111,45-111,46)
                               (Valid
                                ;; def=FStar.RBMap.fst(109,2-111,46); use=FStar.RBMap.fst(111,45-111,46)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 (FStar.RBMap.t
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_1)
                                 (FStar.RBMap.t
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_1)
                                 @x5
                                 x_26466fa04a5e01098b63a25731a5a21d_2))))
                             :qid @query.8)))
                          :qid @query.7))))
                      :qid @query.6)))
                   :qid @query.5)))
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

; QUERY ID: (FStar.RBMap.keys, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; 'a : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_0 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_0
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_0 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_0))
; 'b : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_1 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_1
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_1 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_1))
; s : FStar.RBMap.t 'a 'b (FStar.RBMap.t 'a 'b)
(declare-fun x_26466fa04a5e01098b63a25731a5a21d_2 () Term)
; binder_x_26466fa04a5e01098b63a25731a5a21d_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_26466fa04a5e01098b63a25731a5a21d_2
   (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1))
  :named binder_x_26466fa04a5e01098b63a25731a5a21d_2))
(declare-fun Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(114,2-116,59)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc))
  :named refinement_kinding_Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(114,2-116,59)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBMap.t @x2 @x3))
      ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(114,2-116,59)
      ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(114,2-116,59)
      (Valid
       ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(114,2-116,59)
       (Prims.precedes
        U_zero
        U_zero
        (FStar.RBMap.t @x2 @x3)
        (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
        @x1
        x_26466fa04a5e01098b63a25731a5a21d_2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc))
  :named refinement_interpretation_Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc))
; haseq for Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(114,2-116,59)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.RBMap.t @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc @x0 @x1))))
    :qid haseqTm_refine_f7710d84783c2e4b73edc8b0f514b2fc))
  :named haseqTm_refine_f7710d84783c2e4b73edc8b0f514b2fc))
(declare-fun FStar.RBMap.to_list (Term Term Term) Term)

; s: t 'a 'b {s << s} -> list ('a & 'b)
(declare-fun Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74 () Term)
; kinding_Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(113,8-116,59)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74))
    :qid FStar.RBMap_pre_typing_Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74))
  :named FStar.RBMap_pre_typing_Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74))
; interpretation_Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(113,8-116,59)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74)
     (and
      ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(113,8-116,59)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Prims.list U_zero (FStar.Pervasives.Native.tuple2 U_zero U_zero @x1 @x2))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBMap_interpretation_Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74.1))
      (IsTotFun @x0)
      ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(113,8-116,59)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBMap_interpretation_Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74.2))
      ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(113,8-116,59)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (Tm_type U_zero)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBMap_interpretation_Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74))
    :qid FStar.RBMap_interpretation_Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74))
  :named FStar.RBMap_interpretation_Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74))
(declare-fun FStar.RBMap.to_list@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(113,8-113,15); use=FStar.RBMap.fst(113,8-113,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.to_list@tok @x0) @x1) @x2)
     (FStar.RBMap.to_list @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.RBMap.to_list@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.RBMap.to_list))
  :named token_correspondence_FStar.RBMap.to_list))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(113,8-113,15); use=FStar.RBMap.fst(113,8-113,15)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBMap.to_list@tok Tm_arrow_c0c6890137d7c9e65b366879a6a1fa74))
     ;; def=FStar.RBMap.fst(113,8-113,15); use=FStar.RBMap.fst(113,8-113,15)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.to_list@tok @x1) @x2) @x3)
        (FStar.RBMap.to_list @x1 @x2 @x3))
       :pattern ((FStar.RBMap.to_list @x1 @x2 @x3))
       :qid function_token_typing_FStar.RBMap.to_list.1)))
    :pattern ((ApplyTT @x0 FStar.RBMap.to_list@tok))
    :qid function_token_typing_FStar.RBMap.to_list))
  :named function_token_typing_FStar.RBMap.to_list))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(113,8-113,15); use=FStar.RBMap.fst(113,8-113,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (Tm_refine_f7710d84783c2e4b73edc8b0f514b2fc @x0 @x1)))
     (HasType
      (FStar.RBMap.to_list @x0 @x1 @x2)
      (Prims.list U_zero (FStar.Pervasives.Native.tuple2 U_zero U_zero @x0 @x1))))
    :pattern ((FStar.RBMap.to_list @x0 @x1 @x2))
    :qid typing_FStar.RBMap.to_list))
  :named typing_FStar.RBMap.to_list))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list ('a & 'b))).
;   (forall (x: Prims.list ('a & 'b)). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(L? s) /\ ~(N? s) ==> Prims.l_False) /\
;   (~(L? s) ==>
;     (forall (b: FStar.RBMap.color)
;         (b: FStar.RBMap.t 'a 'b)
;         (b: 'a)
;         (b: 'b)
;         (b: FStar.RBMap.t 'a 'b).
;         s == FStar.RBMap.N (b, b, b, b, b) ==>
;         b << s /\
;         (forall (any_result: FStar.RBMap.t 'a 'b).
;             b == any_result ==>
;             (forall (any_result: Prims.list ('a & 'b)).
;                 FStar.RBMap.to_list b == any_result ==> b << s))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec to_list’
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
         U_zero
         (Prims.list
          U_zero
          (FStar.Pervasives.Native.tuple2
           U_zero
           U_zero
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1))))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(114,2-116,59)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(114,2-116,59)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(114,2-116,59)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(114,2-116,59)
      (and
       (implies
        ;; def=FStar.RBMap.fst(113,17-113,18); use=FStar.RBMap.fst(114,8-114,9)
        (and
         ;; def=FStar.RBMap.fst(113,17-113,18); use=FStar.RBMap.fst(114,8-114,9)
         (not
          ;; def=FStar.RBMap.fst(113,17-113,18); use=FStar.RBMap.fst(114,8-114,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_2)))
         ;; def=FStar.RBMap.fst(113,17-113,18); use=FStar.RBMap.fst(114,8-114,9)
         (not
          ;; def=FStar.RBMap.fst(113,17-113,18); use=FStar.RBMap.fst(114,8-114,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(114,2-116,59)
        (not
         ;; def=FStar.RBMap.fst(113,17-113,18); use=FStar.RBMap.fst(114,8-114,9)
         (BoxBool_proj_0
          (FStar.RBMap.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1
           x_26466fa04a5e01098b63a25731a5a21d_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(114,2-116,59)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBMap.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(114,2-116,59)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (FStar.RBMap.t
                x_f9b4393cc603a1faf096d292b75c2298_0
                x_f9b4393cc603a1faf096d292b75c2298_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(114,2-116,59)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(114,2-116,59)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_f9b4393cc603a1faf096d292b75c2298_1)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(114,2-116,59)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (FStar.RBMap.t
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1))
                        ;; def=FStar.RBMap.fst(113,17-116,22); use=FStar.RBMap.fst(114,8-116,22)
                        (=
                         x_26466fa04a5e01098b63a25731a5a21d_2
                         (FStar.RBMap.N
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1
                          (FStar.Pervasives.Native.Mktuple5
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBMap.color
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_f9b4393cc603a1faf096d292b75c2298_1
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x1
                           @x2
                           @x3
                           @x4
                           @x5))))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(114,2-116,59)
                       (and
                        ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(116,34-116,35)
                        (or
                         label_2
                         ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(116,34-116,35)
                         (Valid
                          ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(116,34-116,35)
                          (Prims.precedes
                           U_zero
                           U_zero
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x2
                           x_26466fa04a5e01098b63a25731a5a21d_2)))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(114,2-116,59)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType
                             @x6
                             (FStar.RBMap.t
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_f9b4393cc603a1faf096d292b75c2298_1))
                            ;; def=FStar.RBMap.fsti(45,13-45,14); use=FStar.RBMap.fst(114,2-116,59)
                            (= @x2 @x6))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(114,2-116,59)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType
                                @x7
                                (Prims.list
                                 U_zero
                                 (FStar.Pervasives.Native.tuple2
                                  U_zero
                                  U_zero
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_1)))
                               ;; def=FStar.List.Tot.Base.fst(124,10-124,11); use=FStar.RBMap.fst(114,2-116,59)
                               (=
                                (FStar.RBMap.to_list
                                 x_f9b4393cc603a1faf096d292b75c2298_0
                                 x_f9b4393cc603a1faf096d292b75c2298_1
                                 @x2)
                                @x7))
                              ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(116,58-116,59)
                              (or
                               label_3
                               ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(116,58-116,59)
                               (Valid
                                ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(116,58-116,59)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 (FStar.RBMap.t
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_1)
                                 (FStar.RBMap.t
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_1)
                                 @x5
                                 x_26466fa04a5e01098b63a25731a5a21d_2))))
                             :qid @query.8)))
                          :qid @query.7))))
                      :qid @query.6)))
                   :qid @query.5)))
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

; QUERY ID: (FStar.RBMap.to_list, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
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
         U_zero
         (Prims.list
          U_zero
          (FStar.Pervasives.Native.tuple2
           U_zero
           U_zero
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1))))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(114,2-116,59)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(114,2-116,59)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(114,2-116,59)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(114,2-116,59)
      (and
       (implies
        ;; def=FStar.RBMap.fst(113,17-113,18); use=FStar.RBMap.fst(114,8-114,9)
        (and
         ;; def=FStar.RBMap.fst(113,17-113,18); use=FStar.RBMap.fst(114,8-114,9)
         (not
          ;; def=FStar.RBMap.fst(113,17-113,18); use=FStar.RBMap.fst(114,8-114,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_2)))
         ;; def=FStar.RBMap.fst(113,17-113,18); use=FStar.RBMap.fst(114,8-114,9)
         (not
          ;; def=FStar.RBMap.fst(113,17-113,18); use=FStar.RBMap.fst(114,8-114,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(114,2-116,59)
        (not
         ;; def=FStar.RBMap.fst(113,17-113,18); use=FStar.RBMap.fst(114,8-114,9)
         (BoxBool_proj_0
          (FStar.RBMap.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1
           x_26466fa04a5e01098b63a25731a5a21d_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(114,2-116,59)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBMap.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(114,2-116,59)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (FStar.RBMap.t
                x_f9b4393cc603a1faf096d292b75c2298_0
                x_f9b4393cc603a1faf096d292b75c2298_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(114,2-116,59)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(114,2-116,59)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_f9b4393cc603a1faf096d292b75c2298_1)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(114,2-116,59)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (FStar.RBMap.t
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1))
                        ;; def=FStar.RBMap.fst(113,17-116,22); use=FStar.RBMap.fst(114,8-116,22)
                        (=
                         x_26466fa04a5e01098b63a25731a5a21d_2
                         (FStar.RBMap.N
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1
                          (FStar.Pervasives.Native.Mktuple5
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBMap.color
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_f9b4393cc603a1faf096d292b75c2298_1
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x1
                           @x2
                           @x3
                           @x4
                           @x5))))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(114,2-116,59)
                       (and
                        ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(116,34-116,35)
                        (or
                         label_2
                         ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(116,34-116,35)
                         (Valid
                          ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(116,34-116,35)
                          (Prims.precedes
                           U_zero
                           U_zero
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x2
                           x_26466fa04a5e01098b63a25731a5a21d_2)))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(114,2-116,59)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType
                             @x6
                             (FStar.RBMap.t
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_f9b4393cc603a1faf096d292b75c2298_1))
                            ;; def=FStar.RBMap.fsti(45,13-45,14); use=FStar.RBMap.fst(114,2-116,59)
                            (= @x2 @x6))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(114,2-116,59)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType
                                @x7
                                (Prims.list
                                 U_zero
                                 (FStar.Pervasives.Native.tuple2
                                  U_zero
                                  U_zero
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_1)))
                               ;; def=FStar.List.Tot.Base.fst(124,10-124,11); use=FStar.RBMap.fst(114,2-116,59)
                               (=
                                (FStar.RBMap.to_list
                                 x_f9b4393cc603a1faf096d292b75c2298_0
                                 x_f9b4393cc603a1faf096d292b75c2298_1
                                 @x2)
                                @x7))
                              ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(116,58-116,59)
                              (or
                               label_3
                               ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(116,58-116,59)
                               (Valid
                                ;; def=FStar.RBMap.fst(114,2-116,59); use=FStar.RBMap.fst(116,58-116,59)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 (FStar.RBMap.t
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_1)
                                 (FStar.RBMap.t
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_1)
                                 @x5
                                 x_26466fa04a5e01098b63a25731a5a21d_2))))
                             :qid @query.8)))
                          :qid @query.7))))
                      :qid @query.6)))
                   :qid @query.5)))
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

; QUERY ID: (FStar.RBMap.to_list, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; 'a : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_0 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_0
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_0 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_0))
; 'b : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_1 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_1
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_1 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_1))
; uu___8 : FStar.Class.Ord.Raw.ord 'a (FStar.Class.Ord.Raw.ord 'a)
(declare-fun x_d9583e64aa7f9ce262d15ee355506c4e_2 () Term)
; binder_x_d9583e64aa7f9ce262d15ee355506c4e_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_d9583e64aa7f9ce262d15ee355506c4e_2
   (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_d9583e64aa7f9ce262d15ee355506c4e_2))
; s1 : FStar.RBMap.t 'a 'b (FStar.RBMap.t 'a 'b)
(declare-fun x_26466fa04a5e01098b63a25731a5a21d_3 () Term)
; binder_x_26466fa04a5e01098b63a25731a5a21d_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_26466fa04a5e01098b63a25731a5a21d_3
   (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1))
  :named binder_x_26466fa04a5e01098b63a25731a5a21d_3))
; s2 : FStar.RBMap.t 'a 'b (FStar.RBMap.t 'a 'b)
(declare-fun x_26466fa04a5e01098b63a25731a5a21d_4 () Term)
; binder_x_26466fa04a5e01098b63a25731a5a21d_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_26466fa04a5e01098b63a25731a5a21d_4
   (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1))
  :named binder_x_26466fa04a5e01098b63a25731a5a21d_4))
(declare-fun Tm_refine_c06b1b4922d3b80c1a493690c5e3b053 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(122,16-125,57)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_c06b1b4922d3b80c1a493690c5e3b053 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c06b1b4922d3b80c1a493690c5e3b053 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c06b1b4922d3b80c1a493690c5e3b053))
  :named refinement_kinding_Tm_refine_c06b1b4922d3b80c1a493690c5e3b053))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(122,16-125,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c06b1b4922d3b80c1a493690c5e3b053 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBMap.t @x2 @x4))
      ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(122,16-125,57)
      ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(122,16-125,57)
      (or
       ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(123,2-125,57)
       (Valid
        ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(123,2-125,57)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.Class.Ord.Raw.ord U_zero @x2)
         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
         @x3
         x_d9583e64aa7f9ce262d15ee355506c4e_2))
       ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(122,16-125,57)
       (and
        ;; def=FStar.RBMap.fst(122,16-122,23); use=FStar.RBMap.fst(122,16-122,23)
        (Valid
         ;; def=FStar.RBMap.fst(122,16-122,23); use=FStar.RBMap.fst(122,16-122,23)
         (Prims.op_Equals_Equals_Equals
          U_zero
          (FStar.Class.Ord.Raw.ord U_zero @x2)
          (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
          @x3
          x_d9583e64aa7f9ce262d15ee355506c4e_2))
        ;; def=FStar.RBMap.fst(122,28-125,57); use=FStar.RBMap.fst(122,28-125,57)
        (or
         ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(123,2-125,57)
         (Valid
          ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(123,2-125,57)
          (Prims.precedes
           U_zero
           U_zero
           (FStar.RBMap.t @x2 @x4)
           (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
           @x5
           x_26466fa04a5e01098b63a25731a5a21d_3))
         ;; def=FStar.RBMap.fst(122,28-125,57); use=FStar.RBMap.fst(122,28-125,57)
         (and
          ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(122,28-122,30)
          (Valid
           ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(122,28-122,30)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (FStar.RBMap.t @x2 @x4)
            (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
            @x5
            x_26466fa04a5e01098b63a25731a5a21d_3))
          ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(123,2-125,57)
          (Valid
           ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(123,2-125,57)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.RBMap.t @x2 @x4)
            (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
            @x1
            x_26466fa04a5e01098b63a25731a5a21d_4))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c06b1b4922d3b80c1a493690c5e3b053 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_c06b1b4922d3b80c1a493690c5e3b053))
  :named refinement_interpretation_Tm_refine_c06b1b4922d3b80c1a493690c5e3b053))
; haseq for Tm_refine_c06b1b4922d3b80c1a493690c5e3b053
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(122,16-125,57)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c06b1b4922d3b80c1a493690c5e3b053 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (FStar.RBMap.t @x0 @x2))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c06b1b4922d3b80c1a493690c5e3b053 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_c06b1b4922d3b80c1a493690c5e3b053))
  :named haseqTm_refine_c06b1b4922d3b80c1a493690c5e3b053))
(declare-fun FStar.RBMap.union (Term Term Term Term Term) Term)

; {| _: ord 'a |} ->     s1: t 'a 'b ->     s2: t 'a 'b {_ << _ \/ _ === _ /\ (s1 << s1 \/ s1 === s1 /\ s2 << s2)}   -> t 'a 'b
(declare-fun Tm_arrow_33d1ba187070efc734bb6d221f833647 () Term)
; kinding_Tm_arrow_33d1ba187070efc734bb6d221f833647
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_33d1ba187070efc734bb6d221f833647 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_33d1ba187070efc734bb6d221f833647))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(122,8-125,57)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_33d1ba187070efc734bb6d221f833647)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_33d1ba187070efc734bb6d221f833647))
    :qid FStar.RBMap_pre_typing_Tm_arrow_33d1ba187070efc734bb6d221f833647))
  :named FStar.RBMap_pre_typing_Tm_arrow_33d1ba187070efc734bb6d221f833647))
; interpretation_Tm_arrow_33d1ba187070efc734bb6d221f833647
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(122,8-125,57)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_33d1ba187070efc734bb6d221f833647)
     (and
      ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(122,8-125,57)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x4 (FStar.RBMap.t @x1 @x2))
          (HasType @x5 (Tm_refine_c06b1b4922d3b80c1a493690c5e3b053 @x1 @x3 @x2 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) @x5)
          (FStar.RBMap.t @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) @x5))
        :qid FStar.RBMap_interpretation_Tm_arrow_33d1ba187070efc734bb6d221f833647.1))
      (IsTotFun @x0)
      ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(122,8-125,57)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBMap_interpretation_Tm_arrow_33d1ba187070efc734bb6d221f833647.2))
      ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(122,8-125,57)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (Tm_type U_zero)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBMap_interpretation_Tm_arrow_33d1ba187070efc734bb6d221f833647.3))
      ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(122,8-125,57)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (FStar.Class.Ord.Raw.ord U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBMap_interpretation_Tm_arrow_33d1ba187070efc734bb6d221f833647.4))
      ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(122,8-125,57)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x4 (FStar.RBMap.t @x1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid FStar.RBMap_interpretation_Tm_arrow_33d1ba187070efc734bb6d221f833647.5))))
    :pattern ((HasTypeZ @x0 Tm_arrow_33d1ba187070efc734bb6d221f833647))
    :qid FStar.RBMap_interpretation_Tm_arrow_33d1ba187070efc734bb6d221f833647))
  :named FStar.RBMap_interpretation_Tm_arrow_33d1ba187070efc734bb6d221f833647))
(declare-fun FStar.RBMap.union@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(122,8-122,13); use=FStar.RBMap.fst(122,8-122,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.union@tok @x0) @x1) @x2) @x3) @x4)
     (FStar.RBMap.union @x0 @x1 @x2 @x3 @x4))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.union@tok @x0) @x1) @x2) @x3) @x4))
    :qid token_correspondence_FStar.RBMap.union))
  :named token_correspondence_FStar.RBMap.union))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(122,8-122,13); use=FStar.RBMap.fst(122,8-122,13)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBMap.union@tok Tm_arrow_33d1ba187070efc734bb6d221f833647))
     ;; def=FStar.RBMap.fst(122,8-122,13); use=FStar.RBMap.fst(122,8-122,13)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.union@tok @x1) @x2) @x3) @x4) @x5)
        (FStar.RBMap.union @x1 @x2 @x3 @x4 @x5))
       :pattern ((FStar.RBMap.union @x1 @x2 @x3 @x4 @x5))
       :qid function_token_typing_FStar.RBMap.union.1)))
    :pattern ((ApplyTT @x0 FStar.RBMap.union@tok))
    :qid function_token_typing_FStar.RBMap.union))
  :named function_token_typing_FStar.RBMap.union))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(122,8-122,13); use=FStar.RBMap.fst(122,8-122,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x3 (FStar.RBMap.t @x0 @x1))
      (HasType @x4 (Tm_refine_c06b1b4922d3b80c1a493690c5e3b053 @x0 @x2 @x1 @x3)))
     (HasType (FStar.RBMap.union @x0 @x1 @x2 @x3 @x4) (FStar.RBMap.t @x0 @x1)))
    :pattern ((FStar.RBMap.union @x0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.RBMap.union))
  :named typing_FStar.RBMap.union))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_52b131bdb057f52b2ba9d24229b04f62 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(125,35-125,40)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_52b131bdb057f52b2ba9d24229b04f62 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_52b131bdb057f52b2ba9d24229b04f62 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_52b131bdb057f52b2ba9d24229b04f62))
  :named refinement_kinding_Tm_refine_52b131bdb057f52b2ba9d24229b04f62))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(125,35-125,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_52b131bdb057f52b2ba9d24229b04f62 @x2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1))
      ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(125,35-125,40)
      ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(125,35-125,40)
      (or
       ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,35-125,40)
       (Valid
        ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,35-125,40)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
         x_d9583e64aa7f9ce262d15ee355506c4e_2
         x_d9583e64aa7f9ce262d15ee355506c4e_2))
       ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,35-125,40)
       (Valid
        ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,35-125,40)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
         (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
         @x2
         x_26466fa04a5e01098b63a25731a5a21d_3))
       ;; def=FStar.RBMap.fst(122,28-125,57); use=FStar.RBMap.fst(125,35-125,40)
       (and
        ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(125,35-125,40)
        (Valid
         ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(125,35-125,40)
         (Prims.op_Equals_Equals_Equals
          U_zero
          (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
          (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
          @x2
          x_26466fa04a5e01098b63a25731a5a21d_3))
        ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,35-125,40)
        (Valid
         ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,35-125,40)
         (Prims.precedes
          U_zero
          U_zero
          (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
          (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
          @x1
          x_26466fa04a5e01098b63a25731a5a21d_4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_52b131bdb057f52b2ba9d24229b04f62 @x2)))
    :qid refinement_interpretation_Tm_refine_52b131bdb057f52b2ba9d24229b04f62))
  :named refinement_interpretation_Tm_refine_52b131bdb057f52b2ba9d24229b04f62))
; haseq for Tm_refine_52b131bdb057f52b2ba9d24229b04f62
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(125,35-125,40)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_52b131bdb057f52b2ba9d24229b04f62 @x0)))
     (Valid
      (Prims.hasEq
       U_zero
       (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_52b131bdb057f52b2ba9d24229b04f62 @x0))))
    :qid haseqTm_refine_52b131bdb057f52b2ba9d24229b04f62))
  :named haseqTm_refine_52b131bdb057f52b2ba9d24229b04f62))
; Encoding query formula : forall (k: Prims.pure_post (FStar.RBMap.t 'a 'b)).
;   (forall (x: FStar.RBMap.t 'a 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(L? s1) /\ ~(N? s1) ==> Prims.l_False) /\
;   (~(L? s1) ==>
;     (forall (b: FStar.RBMap.color)
;         (b: FStar.RBMap.t 'a 'b)
;         (b: 'a)
;         (b: 'b)
;         (b: FStar.RBMap.t 'a 'b).
;         s1 == FStar.RBMap.N (b, b, b, b, b) ==>
;         (_ << _ \/ (b << s1 \/ b === s1 /\ FStar.RBMap.add b b s2 << s2)) /\
;         (forall (return_val: s2: FStar.RBMap.t 'a 'b {_ << _ \/ (b << s1 \/ b === s1 /\ s2 << s2)}).
;             return_val == FStar.RBMap.add b b s2 ==>
;             (forall (any_result: FStar.RBMap.t 'a 'b).
;                 FStar.RBMap.union b (FStar.RBMap.add b b s2) == any_result ==>
;                 _ << _ \/
;                 (b << s1 \/ b === s1 /\ FStar.RBMap.union b (FStar.RBMap.add b b s2) << s2)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec union’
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
         U_zero
         (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(123,2-125,57)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(123,2-125,57)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(123,2-125,57)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(123,2-125,57)
      (and
       (implies
        ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(123,8-123,10)
        (and
         ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(123,8-123,10)
         (not
          ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(123,8-123,10)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_3)))
         ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(123,8-123,10)
         (not
          ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(123,8-123,10)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(123,2-125,57)
        (not
         ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(123,8-123,10)
         (BoxBool_proj_0
          (FStar.RBMap.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1
           x_26466fa04a5e01098b63a25731a5a21d_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(123,2-125,57)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBMap.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(123,2-125,57)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (FStar.RBMap.t
                x_f9b4393cc603a1faf096d292b75c2298_0
                x_f9b4393cc603a1faf096d292b75c2298_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(123,2-125,57)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(123,2-125,57)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_f9b4393cc603a1faf096d292b75c2298_1)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(123,2-125,57)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (FStar.RBMap.t
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1))
                        ;; def=FStar.RBMap.fst(122,28-125,22); use=FStar.RBMap.fst(123,8-125,22)
                        (=
                         x_26466fa04a5e01098b63a25731a5a21d_3
                         (FStar.RBMap.N
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1
                          (FStar.Pervasives.Native.Mktuple5
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBMap.color
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_f9b4393cc603a1faf096d292b75c2298_1
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x1
                           @x2
                           @x3
                           @x4
                           @x5))))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(123,2-125,57)
                       (and
                        ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(125,43-125,56)
                        (or
                         label_2
                         ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,43-125,56)
                         (Valid
                          ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,43-125,56)
                          (Prims.precedes
                           U_zero
                           U_zero
                           (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                           (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                           x_d9583e64aa7f9ce262d15ee355506c4e_2
                           x_d9583e64aa7f9ce262d15ee355506c4e_2))
                         ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,43-125,56)
                         (Valid
                          ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,43-125,56)
                          (Prims.precedes
                           U_zero
                           U_zero
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x5
                           x_26466fa04a5e01098b63a25731a5a21d_3))
                         ;; def=FStar.RBMap.fst(122,28-125,57); use=FStar.RBMap.fst(125,43-125,56)
                         (and
                          ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(125,43-125,56)
                          (Valid
                           ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(125,43-125,56)
                           (Prims.op_Equals_Equals_Equals
                            U_zero
                            (FStar.RBMap.t
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1)
                            (FStar.RBMap.t
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1)
                            @x5
                            x_26466fa04a5e01098b63a25731a5a21d_3))
                          ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,43-125,56)
                          (Valid
                           ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,43-125,56)
                           (Prims.precedes
                            U_zero
                            U_zero
                            (FStar.RBMap.t
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1)
                            (FStar.RBMap.t
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1)
                            (FStar.RBMap.add
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1
                             x_d9583e64aa7f9ce262d15ee355506c4e_2
                             @x3
                             @x4
                             x_26466fa04a5e01098b63a25731a5a21d_4)
                            x_26466fa04a5e01098b63a25731a5a21d_4))))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.RBMap.fst(123,2-125,57)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (Tm_refine_52b131bdb057f52b2ba9d24229b04f62 @x5))
                            ;; def=Prims.fst(322,26-322,41); use=FStar.RBMap.fst(123,2-125,57)
                            (=
                             @x6
                             (FStar.RBMap.add
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_f9b4393cc603a1faf096d292b75c2298_1
                              x_d9583e64aa7f9ce262d15ee355506c4e_2
                              @x3
                              @x4
                              x_26466fa04a5e01098b63a25731a5a21d_4)))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(123,2-125,57)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType
                                @x7
                                (FStar.RBMap.t
                                 x_f9b4393cc603a1faf096d292b75c2298_0
                                 x_f9b4393cc603a1faf096d292b75c2298_1))
                               ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(123,2-125,57)
                               (=
                                (FStar.RBMap.union
                                 x_f9b4393cc603a1faf096d292b75c2298_0
                                 x_f9b4393cc603a1faf096d292b75c2298_1
                                 x_d9583e64aa7f9ce262d15ee355506c4e_2
                                 @x5
                                 (FStar.RBMap.add
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_1
                                  x_d9583e64aa7f9ce262d15ee355506c4e_2
                                  @x3
                                  @x4
                                  x_26466fa04a5e01098b63a25731a5a21d_4))
                                @x7))
                              ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(125,34-125,57)
                              (or
                               label_3
                               ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,34-125,57)
                               (Valid
                                ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,34-125,57)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 (FStar.Class.Ord.Raw.ord
                                  U_zero
                                  x_f9b4393cc603a1faf096d292b75c2298_0)
                                 (FStar.Class.Ord.Raw.ord
                                  U_zero
                                  x_f9b4393cc603a1faf096d292b75c2298_0)
                                 x_d9583e64aa7f9ce262d15ee355506c4e_2
                                 x_d9583e64aa7f9ce262d15ee355506c4e_2))
                               ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,34-125,57)
                               (Valid
                                ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,34-125,57)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 (FStar.RBMap.t
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_1)
                                 (FStar.RBMap.t
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_1)
                                 @x2
                                 x_26466fa04a5e01098b63a25731a5a21d_3))
                               ;; def=FStar.RBMap.fst(122,28-125,57); use=FStar.RBMap.fst(125,34-125,57)
                               (and
                                ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(125,34-125,57)
                                (Valid
                                 ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(125,34-125,57)
                                 (Prims.op_Equals_Equals_Equals
                                  U_zero
                                  (FStar.RBMap.t
                                   x_f9b4393cc603a1faf096d292b75c2298_0
                                   x_f9b4393cc603a1faf096d292b75c2298_1)
                                  (FStar.RBMap.t
                                   x_f9b4393cc603a1faf096d292b75c2298_0
                                   x_f9b4393cc603a1faf096d292b75c2298_1)
                                  @x2
                                  x_26466fa04a5e01098b63a25731a5a21d_3))
                                ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,34-125,57)
                                (Valid
                                 ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,34-125,57)
                                 (Prims.precedes
                                  U_zero
                                  U_zero
                                  (FStar.RBMap.t
                                   x_f9b4393cc603a1faf096d292b75c2298_0
                                   x_f9b4393cc603a1faf096d292b75c2298_1)
                                  (FStar.RBMap.t
                                   x_f9b4393cc603a1faf096d292b75c2298_0
                                   x_f9b4393cc603a1faf096d292b75c2298_1)
                                  (FStar.RBMap.union
                                   x_f9b4393cc603a1faf096d292b75c2298_0
                                   x_f9b4393cc603a1faf096d292b75c2298_1
                                   x_d9583e64aa7f9ce262d15ee355506c4e_2
                                   @x5
                                   (FStar.RBMap.add
                                    x_f9b4393cc603a1faf096d292b75c2298_0
                                    x_f9b4393cc603a1faf096d292b75c2298_1
                                    x_d9583e64aa7f9ce262d15ee355506c4e_2
                                    @x3
                                    @x4
                                    x_26466fa04a5e01098b63a25731a5a21d_4))
                                  x_26466fa04a5e01098b63a25731a5a21d_4)))))
                             :qid @query.8)))
                          :qid @query.7))))
                      :qid @query.6)))
                   :qid @query.5)))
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

; QUERY ID: (FStar.RBMap.union, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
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
         U_zero
         (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(123,2-125,57)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(123,2-125,57)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(123,2-125,57)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(123,2-125,57)
      (and
       (implies
        ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(123,8-123,10)
        (and
         ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(123,8-123,10)
         (not
          ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(123,8-123,10)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_3)))
         ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(123,8-123,10)
         (not
          ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(123,8-123,10)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(123,2-125,57)
        (not
         ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(123,8-123,10)
         (BoxBool_proj_0
          (FStar.RBMap.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1
           x_26466fa04a5e01098b63a25731a5a21d_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(123,2-125,57)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBMap.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(123,2-125,57)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (FStar.RBMap.t
                x_f9b4393cc603a1faf096d292b75c2298_0
                x_f9b4393cc603a1faf096d292b75c2298_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(123,2-125,57)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(123,2-125,57)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_f9b4393cc603a1faf096d292b75c2298_1)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(123,2-125,57)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (FStar.RBMap.t
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1))
                        ;; def=FStar.RBMap.fst(122,28-125,22); use=FStar.RBMap.fst(123,8-125,22)
                        (=
                         x_26466fa04a5e01098b63a25731a5a21d_3
                         (FStar.RBMap.N
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1
                          (FStar.Pervasives.Native.Mktuple5
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBMap.color
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_f9b4393cc603a1faf096d292b75c2298_1
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x1
                           @x2
                           @x3
                           @x4
                           @x5))))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(123,2-125,57)
                       (and
                        ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(125,43-125,56)
                        (or
                         label_2
                         ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,43-125,56)
                         (Valid
                          ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,43-125,56)
                          (Prims.precedes
                           U_zero
                           U_zero
                           (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                           (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                           x_d9583e64aa7f9ce262d15ee355506c4e_2
                           x_d9583e64aa7f9ce262d15ee355506c4e_2))
                         ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,43-125,56)
                         (Valid
                          ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,43-125,56)
                          (Prims.precedes
                           U_zero
                           U_zero
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x5
                           x_26466fa04a5e01098b63a25731a5a21d_3))
                         ;; def=FStar.RBMap.fst(122,28-125,57); use=FStar.RBMap.fst(125,43-125,56)
                         (and
                          ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(125,43-125,56)
                          (Valid
                           ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(125,43-125,56)
                           (Prims.op_Equals_Equals_Equals
                            U_zero
                            (FStar.RBMap.t
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1)
                            (FStar.RBMap.t
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1)
                            @x5
                            x_26466fa04a5e01098b63a25731a5a21d_3))
                          ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,43-125,56)
                          (Valid
                           ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,43-125,56)
                           (Prims.precedes
                            U_zero
                            U_zero
                            (FStar.RBMap.t
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1)
                            (FStar.RBMap.t
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1)
                            (FStar.RBMap.add
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1
                             x_d9583e64aa7f9ce262d15ee355506c4e_2
                             @x3
                             @x4
                             x_26466fa04a5e01098b63a25731a5a21d_4)
                            x_26466fa04a5e01098b63a25731a5a21d_4))))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.RBMap.fst(123,2-125,57)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (Tm_refine_52b131bdb057f52b2ba9d24229b04f62 @x5))
                            ;; def=Prims.fst(322,26-322,41); use=FStar.RBMap.fst(123,2-125,57)
                            (=
                             @x6
                             (FStar.RBMap.add
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_f9b4393cc603a1faf096d292b75c2298_1
                              x_d9583e64aa7f9ce262d15ee355506c4e_2
                              @x3
                              @x4
                              x_26466fa04a5e01098b63a25731a5a21d_4)))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(123,2-125,57)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType
                                @x7
                                (FStar.RBMap.t
                                 x_f9b4393cc603a1faf096d292b75c2298_0
                                 x_f9b4393cc603a1faf096d292b75c2298_1))
                               ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(123,2-125,57)
                               (=
                                (FStar.RBMap.union
                                 x_f9b4393cc603a1faf096d292b75c2298_0
                                 x_f9b4393cc603a1faf096d292b75c2298_1
                                 x_d9583e64aa7f9ce262d15ee355506c4e_2
                                 @x5
                                 (FStar.RBMap.add
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_1
                                  x_d9583e64aa7f9ce262d15ee355506c4e_2
                                  @x3
                                  @x4
                                  x_26466fa04a5e01098b63a25731a5a21d_4))
                                @x7))
                              ;; def=FStar.RBMap.fst(122,16-125,57); use=FStar.RBMap.fst(125,34-125,57)
                              (or
                               label_3
                               ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,34-125,57)
                               (Valid
                                ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,34-125,57)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 (FStar.Class.Ord.Raw.ord
                                  U_zero
                                  x_f9b4393cc603a1faf096d292b75c2298_0)
                                 (FStar.Class.Ord.Raw.ord
                                  U_zero
                                  x_f9b4393cc603a1faf096d292b75c2298_0)
                                 x_d9583e64aa7f9ce262d15ee355506c4e_2
                                 x_d9583e64aa7f9ce262d15ee355506c4e_2))
                               ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,34-125,57)
                               (Valid
                                ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,34-125,57)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 (FStar.RBMap.t
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_1)
                                 (FStar.RBMap.t
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_1)
                                 @x2
                                 x_26466fa04a5e01098b63a25731a5a21d_3))
                               ;; def=FStar.RBMap.fst(122,28-125,57); use=FStar.RBMap.fst(125,34-125,57)
                               (and
                                ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(125,34-125,57)
                                (Valid
                                 ;; def=FStar.RBMap.fst(122,28-122,30); use=FStar.RBMap.fst(125,34-125,57)
                                 (Prims.op_Equals_Equals_Equals
                                  U_zero
                                  (FStar.RBMap.t
                                   x_f9b4393cc603a1faf096d292b75c2298_0
                                   x_f9b4393cc603a1faf096d292b75c2298_1)
                                  (FStar.RBMap.t
                                   x_f9b4393cc603a1faf096d292b75c2298_0
                                   x_f9b4393cc603a1faf096d292b75c2298_1)
                                  @x2
                                  x_26466fa04a5e01098b63a25731a5a21d_3))
                                ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,34-125,57)
                                (Valid
                                 ;; def=FStar.RBMap.fst(123,2-125,57); use=FStar.RBMap.fst(125,34-125,57)
                                 (Prims.precedes
                                  U_zero
                                  U_zero
                                  (FStar.RBMap.t
                                   x_f9b4393cc603a1faf096d292b75c2298_0
                                   x_f9b4393cc603a1faf096d292b75c2298_1)
                                  (FStar.RBMap.t
                                   x_f9b4393cc603a1faf096d292b75c2298_0
                                   x_f9b4393cc603a1faf096d292b75c2298_1)
                                  (FStar.RBMap.union
                                   x_f9b4393cc603a1faf096d292b75c2298_0
                                   x_f9b4393cc603a1faf096d292b75c2298_1
                                   x_d9583e64aa7f9ce262d15ee355506c4e_2
                                   @x5
                                   (FStar.RBMap.add
                                    x_f9b4393cc603a1faf096d292b75c2298_0
                                    x_f9b4393cc603a1faf096d292b75c2298_1
                                    x_d9583e64aa7f9ce262d15ee355506c4e_2
                                    @x3
                                    @x4
                                    x_26466fa04a5e01098b63a25731a5a21d_4))
                                  x_26466fa04a5e01098b63a25731a5a21d_4)))))
                             :qid @query.8)))
                          :qid @query.7))))
                      :qid @query.6)))
                   :qid @query.5)))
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

; QUERY ID: (FStar.RBMap.union, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.RBMap.mem (Term Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.RBMap.mem.fuel_instrumented (Fuel Term Term Term Term Term) Term)
(declare-fun Prims.unit () Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.RBMap.mem; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(92,8-92,11); use=FStar.RBMap.fst(92,8-92,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.RBMap.mem @x0 @x1 @x2 @x3 @x4)
     (FStar.RBMap.mem.fuel_instrumented MaxFuel @x0 @x1 @x2 @x3 @x4))
    :pattern ((FStar.RBMap.mem @x0 @x1 @x2 @x3 @x4))
    :qid @fuel_correspondence_FStar.RBMap.mem.fuel_instrumented))
  :named @fuel_correspondence_FStar.RBMap.mem.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.RBMap.mem; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(92,8-92,11); use=FStar.RBMap.fst(92,8-92,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.RBMap.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4 @x5)
     (FStar.RBMap.mem.fuel_instrumented ZFuel @x1 @x2 @x3 @x4 @x5))
    :pattern ((FStar.RBMap.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4 @x5))
    :qid @fuel_irrelevance_FStar.RBMap.mem.fuel_instrumented))
  :named @fuel_irrelevance_FStar.RBMap.mem.fuel_instrumented))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for fuel-instrumented recursive function: FStar.RBMap.mem
;;; Fact-ids: Name FStar.RBMap.mem; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(92,8-92,11); use=FStar.RBMap.fst(92,8-92,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (Tm_type U_zero))
      (HasType @x3 (FStar.Class.Ord.Raw.ord U_zero @x1))
      (HasType @x4 @x1)
      (HasType @x5 (FStar.RBMap.t @x1 @x2)))
     (=
      (FStar.RBMap.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4 @x5)
      (let ((@lb6 @x5))
       (ite
        (is-FStar.RBMap.L @lb6)
        (BoxBool false)
        (ite
         (is-FStar.RBMap.N @lb6)
         (let
           ((@lb7
             (FStar.Class.Ord.Raw.op_Less_Question
              U_zero
              @x1
              @x3
              @x4
              (FStar.Pervasives.Native.Mktuple5_@_3 (FStar.RBMap.N_@_0 @lb6)))))
          (ite
           (= @lb7 (BoxBool true))
           (FStar.RBMap.mem.fuel_instrumented
            @u0
            @x1
            @x2
            @x3
            @x4
            (FStar.Pervasives.Native.Mktuple5_@_2 (FStar.RBMap.N_@_0 @lb6)))
           (let
             ((@lb8
               (FStar.Class.Ord.Raw.op_Greater_Question
                U_zero
                @x1
                @x3
                @x4
                (FStar.Pervasives.Native.Mktuple5_@_3 (FStar.RBMap.N_@_0 @lb6)))))
            (ite
             (= @lb8 (BoxBool true))
             (FStar.RBMap.mem.fuel_instrumented
              @u0
              @x1
              @x2
              @x3
              @x4
              (FStar.Pervasives.Native.Mktuple5_@_5 (FStar.RBMap.N_@_0 @lb6)))
             (BoxBool true)))))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.RBMap.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4 @x5))
    :qid equation_with_fuel_FStar.RBMap.mem.fuel_instrumented))
  :named equation_with_fuel_FStar.RBMap.mem.fuel_instrumented))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.RBMap.mem; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(92,8-92,11); use=FStar.RBMap.fst(92,8-92,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (Tm_type U_zero))
      (HasType @x3 (FStar.Class.Ord.Raw.ord U_zero @x1))
      (HasType @x4 @x1)
      (HasType @x5 (FStar.RBMap.t @x1 @x2)))
     (HasType (FStar.RBMap.mem.fuel_instrumented @u0 @x1 @x2 @x3 @x4 @x5) Prims.bool))
    :pattern ((FStar.RBMap.mem.fuel_instrumented @u0 @x1 @x2 @x3 @x4 @x5))
    :qid token_correspondence_FStar.RBMap.mem.fuel_instrumented))
  :named token_correspondence_FStar.RBMap.mem.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.RBMap.mem; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fst(92,8-92,11); use=FStar.RBMap.fst(92,8-92,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x3 @x0)
      (HasType @x4 (FStar.RBMap.t @x0 @x1)))
     (HasType (FStar.RBMap.mem @x0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.RBMap.mem @x0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.RBMap.mem))
  :named typing_FStar.RBMap.mem))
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
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_9c1d22564ec62f1c004fdf26f1eac68d (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(129,15-135,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_9c1d22564ec62f1c004fdf26f1eac68d @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9c1d22564ec62f1c004fdf26f1eac68d @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9c1d22564ec62f1c004fdf26f1eac68d))
  :named refinement_kinding_Tm_refine_9c1d22564ec62f1c004fdf26f1eac68d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(129,15-135,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9c1d22564ec62f1c004fdf26f1eac68d @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBMap.t @x2 @x3))
      ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(129,15-135,28)
      ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(129,15-135,28)
      (or
       ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(130,4-135,28)
       (Valid
        ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(130,4-135,28)
        (Prims.precedes U_zero U_zero (FStar.RBMap.t @x2 @x3) (FStar.RBMap.t @x2 @x3) @x4 @x5))
       ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(129,15-135,28)
       (and
        ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(129,15-129,17)
        (Valid
         ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(129,15-129,17)
         (Prims.op_Equals_Equals_Equals
          U_zero
          (FStar.RBMap.t @x2 @x3)
          (FStar.RBMap.t @x2 @x3)
          @x4
          @x5))
        ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(130,4-135,28)
        (Valid
         ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(130,4-135,28)
         (Prims.precedes U_zero U_zero (FStar.RBMap.t @x2 @x3) (FStar.RBMap.t @x2 @x3) @x1 @x6))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_9c1d22564ec62f1c004fdf26f1eac68d @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_9c1d22564ec62f1c004fdf26f1eac68d))
  :named refinement_interpretation_Tm_refine_9c1d22564ec62f1c004fdf26f1eac68d))
; haseq for Tm_refine_9c1d22564ec62f1c004fdf26f1eac68d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(129,15-135,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9c1d22564ec62f1c004fdf26f1eac68d @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero (FStar.RBMap.t @x0 @x1))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9c1d22564ec62f1c004fdf26f1eac68d @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_9c1d22564ec62f1c004fdf26f1eac68d))
  :named haseqTm_refine_9c1d22564ec62f1c004fdf26f1eac68d))
; s1: t 'a 'b -> acc: t 'a 'b {s1 << s1 \/ s1 === s1 /\ acc << acc} -> t 'a 'b
(declare-fun Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7 (Term Term Term Term) Term)
; kinding_Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(129,15-135,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7))
  :named kinding_Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(129,15-135,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7 @x2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7 @x2 @x3 @x4 @x5)))
    :qid FStar.RBMap_pre_typing_Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7))
  :named FStar.RBMap_pre_typing_Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7))
; interpretation_Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(129,15-135,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7 @x1 @x2 @x3 @x4))
     (and
      ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(129,15-135,28)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.RBMap.t @x1 @x2))
          (HasType @x6 (Tm_refine_9c1d22564ec62f1c004fdf26f1eac68d @x1 @x2 @x5 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) (FStar.RBMap.t @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.RBMap_interpretation_Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7.1))
      (IsTotFun @x0)
      ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(129,15-135,28)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 (FStar.RBMap.t @x1 @x2)) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.RBMap_interpretation_Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7 @x1 @x2 @x3 @x4)))
    :qid FStar.RBMap_interpretation_Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7))
  :named FStar.RBMap_interpretation_Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7))
; Encoding query formula : forall ('a: Type0)
;   ('b: Type0)
;   (_: FStar.Class.Ord.Raw.ord 'a)
;   (s1: FStar.RBMap.t 'a 'b)
;   (s2: FStar.RBMap.t 'a 'b)
;   (s1: FStar.RBMap.t 'a 'b)
;   (acc: FStar.RBMap.t 'a 'b)
;   (aux:
;   (s1: FStar.RBMap.t 'a 'b -> acc: FStar.RBMap.t 'a 'b {s1 << s1 \/ s1 === s1 /\ acc << acc}
;       -> FStar.RBMap.t 'a 'b)).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (FStar.RBMap.t 'a 'b)).
;     (forall (x: FStar.RBMap.t 'a 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;     (~(L? s1) /\ ~(N? s1) ==> Prims.l_False) /\
;     (~(L? s1) ==>
;       (forall (b: FStar.RBMap.color)
;           (b: FStar.RBMap.t 'a 'b)
;           (b: 'a)
;           (b: 'b)
;           (b: FStar.RBMap.t 'a 'b).
;           s1 == FStar.RBMap.N (b, b, b, b, b) ==>
;           (forall (k: Prims.pure_post (FStar.RBMap.t 'a 'b)).
;               (forall (x: FStar.RBMap.t 'a 'b). {:pattern Prims.guard_free (k x)} k x) ==>
;               (FStar.RBMap.mem b s2 == true ==>
;                 (b << s1 \/ b === s1 /\ acc << acc) /\
;                 (forall (any_result: FStar.RBMap.t 'a 'b).
;                     acc == any_result ==>
;                     (forall (any_result: FStar.RBMap.t 'a 'b).
;                         aux b acc == any_result ==> b << s1 \/ b === s1 /\ aux b acc << acc))) /\
;               (~(FStar.RBMap.mem b s2 = true) ==>
;                 (forall (b: Prims.bool).
;                     FStar.RBMap.mem b s2 == b ==>
;                     (b << s1 \/ b === s1 /\ acc << acc) /\
;                     (forall (any_result: FStar.RBMap.t 'a 'b).
;                         acc == any_result ==>
;                         (forall (any_result: FStar.RBMap.t 'a 'b).
;                             aux b acc == any_result ==> b << s1 \/ b === s1 /\ aux b acc << acc)))))
;       ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inter’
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
       (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x0))
       (HasType @x3 (FStar.RBMap.t @x0 @x1))
       (HasType @x4 (FStar.RBMap.t @x0 @x1))
       (HasType @x5 (FStar.RBMap.t @x0 @x1))
       (HasType @x6 (FStar.RBMap.t @x0 @x1))
       (HasType @x7 (Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7 @x0 @x1 @x5 @x6)))
      ;; def=FStar.RBMap.fst(128,52-137,10); use=FStar.RBMap.fst(128,52-137,10)
      (forall ((@x8 Term))
       (! (implies
         (and
          (HasType @x8 (Prims.pure_post U_zero (FStar.RBMap.t @x0 @x1)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(130,4-135,28)
          (forall ((@x9 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(130,4-135,28)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(130,4-135,28)
             (ApplyTT @x8 @x9))
            :pattern ((ApplyTT @x8 @x9))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(130,4-135,28)
         (and
          (implies
           ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(130,10-130,12)
           (and
            ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(130,10-130,12)
            (not
             ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(130,10-130,12)
             (BoxBool_proj_0 (FStar.RBMap.uu___is_L @x0 @x1 @x5)))
            ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(130,10-130,12)
            (not
             ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(130,10-130,12)
             (BoxBool_proj_0 (FStar.RBMap.uu___is_N @x0 @x1 @x5))))
           label_1)
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(130,4-135,28)
           (not
            ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(130,10-130,12)
            (BoxBool_proj_0 (FStar.RBMap.uu___is_L @x0 @x1 @x5)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(130,4-135,28)
           (forall ((@x9 Term))
            (! (implies
              (HasType @x9 FStar.RBMap.color)
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(130,4-135,28)
              (forall ((@x10 Term))
               (! (implies
                 (HasType @x10 (FStar.RBMap.t @x0 @x1))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(130,4-135,28)
                 (forall ((@x11 Term))
                  (! (implies
                    (HasType @x11 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(130,4-135,28)
                    (forall ((@x12 Term))
                     (! (implies
                       (HasType @x12 @x1)
                       ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(130,4-135,28)
                       (forall ((@x13 Term))
                        (! (implies
                          (and
                           (HasType @x13 (FStar.RBMap.t @x0 @x1))
                           ;; def=FStar.RBMap.fst(129,15-132,24); use=FStar.RBMap.fst(130,10-132,24)
                           (=
                            @x5
                            (FStar.RBMap.N
                             @x0
                             @x1
                             (FStar.Pervasives.Native.Mktuple5
                              U_zero
                              U_zero
                              U_zero
                              U_zero
                              U_zero
                              FStar.RBMap.color
                              (FStar.RBMap.t @x0 @x1)
                              @x0
                              @x1
                              (FStar.RBMap.t @x0 @x1)
                              @x9
                              @x10
                              @x11
                              @x12
                              @x13))))
                          ;; def=FStar.RBMap.fst(128,52-137,10); use=FStar.RBMap.fst(128,52-137,10)
                          (forall ((@x14 Term))
                           (! (implies
                             (and
                              (HasType @x14 (Prims.pure_post U_zero (FStar.RBMap.t @x0 @x1)))
                              ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(130,4-135,28)
                              (forall ((@x15 Term))
                               (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(130,4-135,28)
                                (Valid
                                 ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(130,4-135,28)
                                 (ApplyTT @x14 @x15))
                                :pattern ((ApplyTT @x14 @x15))
                                :qid @query.9)))
                             ;; def=Prims.fst(355,2-355,39); use=FStar.RBMap.fst(130,4-135,28)
                             (and
                              (implies
                               ;; def=FStar.RBMap.fst(133,9-133,17); use=FStar.RBMap.fst(133,9-133,17)
                               (= (FStar.RBMap.mem @x0 @x1 @x2 @x11 @x4) (BoxBool true))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(130,4-135,28)
                               (and
                                ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(134,34-134,37)
                                (or
                                 label_2
                                 ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(134,34-134,37)
                                 (Valid
                                  ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(134,34-134,37)
                                  (Prims.precedes
                                   U_zero
                                   U_zero
                                   (FStar.RBMap.t @x0 @x1)
                                   (FStar.RBMap.t @x0 @x1)
                                   @x13
                                   @x5))
                                 ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(134,34-134,37)
                                 (and
                                  ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(134,34-134,37)
                                  (Valid
                                   ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(134,34-134,37)
                                   (Prims.op_Equals_Equals_Equals
                                    U_zero
                                    (FStar.RBMap.t @x0 @x1)
                                    (FStar.RBMap.t @x0 @x1)
                                    @x13
                                    @x5))
                                  ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(134,34-134,37)
                                  (Valid
                                   ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(134,34-134,37)
                                   (Prims.precedes
                                    U_zero
                                    U_zero
                                    (FStar.RBMap.t @x0 @x1)
                                    (FStar.RBMap.t @x0 @x1)
                                    @x6
                                    @x6))))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(130,4-135,28)
                                (forall ((@x15 Term))
                                 (! (implies
                                   (and
                                    (HasType @x15 (FStar.RBMap.t @x0 @x1))
                                    ;; def=FStar.RBMap.fst(129,18-129,21); use=FStar.RBMap.fst(130,4-135,28)
                                    (= @x6 @x15))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(130,4-135,28)
                                   (forall ((@x16 Term))
                                    (! (implies
                                      (and
                                       (HasType @x16 (FStar.RBMap.t @x0 @x1))
                                       ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(130,4-135,28)
                                       (= (ApplyTT (ApplyTT @x7 @x13) @x6) @x16))
                                      ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(134,27-134,38)
                                      (or
                                       label_3
                                       ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(134,27-134,38)
                                       (Valid
                                        ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(134,27-134,38)
                                        (Prims.precedes
                                         U_zero
                                         U_zero
                                         (FStar.RBMap.t @x0 @x1)
                                         (FStar.RBMap.t @x0 @x1)
                                         @x10
                                         @x5))
                                       ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(134,27-134,38)
                                       (and
                                        ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(134,27-134,38)
                                        (Valid
                                         ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(134,27-134,38)
                                         (Prims.op_Equals_Equals_Equals
                                          U_zero
                                          (FStar.RBMap.t @x0 @x1)
                                          (FStar.RBMap.t @x0 @x1)
                                          @x10
                                          @x5))
                                        ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(134,27-134,38)
                                        (Valid
                                         ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(134,27-134,38)
                                         (Prims.precedes
                                          U_zero
                                          U_zero
                                          (FStar.RBMap.t @x0 @x1)
                                          (FStar.RBMap.t @x0 @x1)
                                          (ApplyTT (ApplyTT @x7 @x13) @x6)
                                          @x6)))))
                                     :qid @query.11)))
                                  :qid @query.10))))
                              (implies
                               ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(130,4-135,28)
                               (not
                                ;; def=FStar.RBMap.fst(133,9-133,17); use=FStar.RBMap.fst(133,9-133,17)
                                (= (FStar.RBMap.mem @x0 @x1 @x2 @x11 @x4) (BoxBool true)))
                               ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(130,4-135,28)
                               (forall ((@x15 Term))
                                (! (implies
                                  (and
                                   (HasType @x15 Prims.bool)
                                   ;; def=FStar.RBMap.fst(133,9-135,28); use=FStar.RBMap.fst(133,9-135,28)
                                   (= (FStar.RBMap.mem @x0 @x1 @x2 @x11 @x4) @x15))
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(130,4-135,28)
                                  (and
                                   ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(135,24-135,27)
                                   (or
                                    label_4
                                    ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(135,24-135,27)
                                    (Valid
                                     ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(135,24-135,27)
                                     (Prims.precedes
                                      U_zero
                                      U_zero
                                      (FStar.RBMap.t @x0 @x1)
                                      (FStar.RBMap.t @x0 @x1)
                                      @x13
                                      @x5))
                                    ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(135,24-135,27)
                                    (and
                                     ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(135,24-135,27)
                                     (Valid
                                      ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(135,24-135,27)
                                      (Prims.op_Equals_Equals_Equals
                                       U_zero
                                       (FStar.RBMap.t @x0 @x1)
                                       (FStar.RBMap.t @x0 @x1)
                                       @x13
                                       @x5))
                                     ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(135,24-135,27)
                                     (Valid
                                      ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(135,24-135,27)
                                      (Prims.precedes
                                       U_zero
                                       U_zero
                                       (FStar.RBMap.t @x0 @x1)
                                       (FStar.RBMap.t @x0 @x1)
                                       @x6
                                       @x6))))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(130,4-135,28)
                                   (forall ((@x16 Term))
                                    (! (implies
                                      (and
                                       (HasType @x16 (FStar.RBMap.t @x0 @x1))
                                       ;; def=FStar.RBMap.fst(129,18-129,21); use=FStar.RBMap.fst(130,4-135,28)
                                       (= @x6 @x16))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(130,4-135,28)
                                      (forall ((@x17 Term))
                                       (! (implies
                                         (and
                                          (HasType @x17 (FStar.RBMap.t @x0 @x1))
                                          ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(130,4-135,28)
                                          (= (ApplyTT (ApplyTT @x7 @x13) @x6) @x17))
                                         ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(135,17-135,28)
                                         (or
                                          label_5
                                          ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(135,17-135,28)
                                          (Valid
                                           ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(135,17-135,28)
                                           (Prims.precedes
                                            U_zero
                                            U_zero
                                            (FStar.RBMap.t @x0 @x1)
                                            (FStar.RBMap.t @x0 @x1)
                                            @x10
                                            @x5))
                                          ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(135,17-135,28)
                                          (and
                                           ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(135,17-135,28)
                                           (Valid
                                            ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(135,17-135,28)
                                            (Prims.op_Equals_Equals_Equals
                                             U_zero
                                             (FStar.RBMap.t @x0 @x1)
                                             (FStar.RBMap.t @x0 @x1)
                                             @x10
                                             @x5))
                                           ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(135,17-135,28)
                                           (Valid
                                            ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(135,17-135,28)
                                            (Prims.precedes
                                             U_zero
                                             U_zero
                                             (FStar.RBMap.t @x0 @x1)
                                             (FStar.RBMap.t @x0 @x1)
                                             (ApplyTT (ApplyTT @x7 @x13) @x6)
                                             @x6)))))
                                        :qid @query.14)))
                                     :qid @query.13))))
                                 :qid @query.12)))))
                            :qid @query.8)))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4)))
             :qid @query.3)))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.RBMap.inter, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x0))
       (HasType @x3 (FStar.RBMap.t @x0 @x1))
       (HasType @x4 (FStar.RBMap.t @x0 @x1))
       (HasType @x5 (FStar.RBMap.t @x0 @x1))
       (HasType @x6 (FStar.RBMap.t @x0 @x1))
       (HasType @x7 (Tm_arrow_ad449cb36cf59e7a6ea4f02d7698e6b7 @x0 @x1 @x5 @x6)))
      ;; def=FStar.RBMap.fst(128,52-137,10); use=FStar.RBMap.fst(128,52-137,10)
      (forall ((@x8 Term))
       (! (implies
         (and
          (HasType @x8 (Prims.pure_post U_zero (FStar.RBMap.t @x0 @x1)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(130,4-135,28)
          (forall ((@x9 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(130,4-135,28)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(130,4-135,28)
             (ApplyTT @x8 @x9))
            :pattern ((ApplyTT @x8 @x9))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(130,4-135,28)
         (and
          (implies
           ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(130,10-130,12)
           (and
            ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(130,10-130,12)
            (not
             ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(130,10-130,12)
             (BoxBool_proj_0 (FStar.RBMap.uu___is_L @x0 @x1 @x5)))
            ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(130,10-130,12)
            (not
             ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(130,10-130,12)
             (BoxBool_proj_0 (FStar.RBMap.uu___is_N @x0 @x1 @x5))))
           label_1)
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(130,4-135,28)
           (not
            ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(130,10-130,12)
            (BoxBool_proj_0 (FStar.RBMap.uu___is_L @x0 @x1 @x5)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(130,4-135,28)
           (forall ((@x9 Term))
            (! (implies
              (HasType @x9 FStar.RBMap.color)
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(130,4-135,28)
              (forall ((@x10 Term))
               (! (implies
                 (HasType @x10 (FStar.RBMap.t @x0 @x1))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(130,4-135,28)
                 (forall ((@x11 Term))
                  (! (implies
                    (HasType @x11 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(130,4-135,28)
                    (forall ((@x12 Term))
                     (! (implies
                       (HasType @x12 @x1)
                       ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(130,4-135,28)
                       (forall ((@x13 Term))
                        (! (implies
                          (and
                           (HasType @x13 (FStar.RBMap.t @x0 @x1))
                           ;; def=FStar.RBMap.fst(129,15-132,24); use=FStar.RBMap.fst(130,10-132,24)
                           (=
                            @x5
                            (FStar.RBMap.N
                             @x0
                             @x1
                             (FStar.Pervasives.Native.Mktuple5
                              U_zero
                              U_zero
                              U_zero
                              U_zero
                              U_zero
                              FStar.RBMap.color
                              (FStar.RBMap.t @x0 @x1)
                              @x0
                              @x1
                              (FStar.RBMap.t @x0 @x1)
                              @x9
                              @x10
                              @x11
                              @x12
                              @x13))))
                          ;; def=FStar.RBMap.fst(128,52-137,10); use=FStar.RBMap.fst(128,52-137,10)
                          (forall ((@x14 Term))
                           (! (implies
                             (and
                              (HasType @x14 (Prims.pure_post U_zero (FStar.RBMap.t @x0 @x1)))
                              ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(130,4-135,28)
                              (forall ((@x15 Term))
                               (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(130,4-135,28)
                                (Valid
                                 ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(130,4-135,28)
                                 (ApplyTT @x14 @x15))
                                :pattern ((ApplyTT @x14 @x15))
                                :qid @query.9)))
                             ;; def=Prims.fst(355,2-355,39); use=FStar.RBMap.fst(130,4-135,28)
                             (and
                              (implies
                               ;; def=FStar.RBMap.fst(133,9-133,17); use=FStar.RBMap.fst(133,9-133,17)
                               (= (FStar.RBMap.mem @x0 @x1 @x2 @x11 @x4) (BoxBool true))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(130,4-135,28)
                               (and
                                ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(134,34-134,37)
                                (or
                                 label_2
                                 ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(134,34-134,37)
                                 (Valid
                                  ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(134,34-134,37)
                                  (Prims.precedes
                                   U_zero
                                   U_zero
                                   (FStar.RBMap.t @x0 @x1)
                                   (FStar.RBMap.t @x0 @x1)
                                   @x13
                                   @x5))
                                 ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(134,34-134,37)
                                 (and
                                  ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(134,34-134,37)
                                  (Valid
                                   ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(134,34-134,37)
                                   (Prims.op_Equals_Equals_Equals
                                    U_zero
                                    (FStar.RBMap.t @x0 @x1)
                                    (FStar.RBMap.t @x0 @x1)
                                    @x13
                                    @x5))
                                  ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(134,34-134,37)
                                  (Valid
                                   ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(134,34-134,37)
                                   (Prims.precedes
                                    U_zero
                                    U_zero
                                    (FStar.RBMap.t @x0 @x1)
                                    (FStar.RBMap.t @x0 @x1)
                                    @x6
                                    @x6))))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(130,4-135,28)
                                (forall ((@x15 Term))
                                 (! (implies
                                   (and
                                    (HasType @x15 (FStar.RBMap.t @x0 @x1))
                                    ;; def=FStar.RBMap.fst(129,18-129,21); use=FStar.RBMap.fst(130,4-135,28)
                                    (= @x6 @x15))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(130,4-135,28)
                                   (forall ((@x16 Term))
                                    (! (implies
                                      (and
                                       (HasType @x16 (FStar.RBMap.t @x0 @x1))
                                       ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(130,4-135,28)
                                       (= (ApplyTT (ApplyTT @x7 @x13) @x6) @x16))
                                      ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(134,27-134,38)
                                      (or
                                       label_3
                                       ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(134,27-134,38)
                                       (Valid
                                        ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(134,27-134,38)
                                        (Prims.precedes
                                         U_zero
                                         U_zero
                                         (FStar.RBMap.t @x0 @x1)
                                         (FStar.RBMap.t @x0 @x1)
                                         @x10
                                         @x5))
                                       ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(134,27-134,38)
                                       (and
                                        ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(134,27-134,38)
                                        (Valid
                                         ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(134,27-134,38)
                                         (Prims.op_Equals_Equals_Equals
                                          U_zero
                                          (FStar.RBMap.t @x0 @x1)
                                          (FStar.RBMap.t @x0 @x1)
                                          @x10
                                          @x5))
                                        ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(134,27-134,38)
                                        (Valid
                                         ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(134,27-134,38)
                                         (Prims.precedes
                                          U_zero
                                          U_zero
                                          (FStar.RBMap.t @x0 @x1)
                                          (FStar.RBMap.t @x0 @x1)
                                          (ApplyTT (ApplyTT @x7 @x13) @x6)
                                          @x6)))))
                                     :qid @query.11)))
                                  :qid @query.10))))
                              (implies
                               ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(130,4-135,28)
                               (not
                                ;; def=FStar.RBMap.fst(133,9-133,17); use=FStar.RBMap.fst(133,9-133,17)
                                (= (FStar.RBMap.mem @x0 @x1 @x2 @x11 @x4) (BoxBool true)))
                               ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(130,4-135,28)
                               (forall ((@x15 Term))
                                (! (implies
                                  (and
                                   (HasType @x15 Prims.bool)
                                   ;; def=FStar.RBMap.fst(133,9-135,28); use=FStar.RBMap.fst(133,9-135,28)
                                   (= (FStar.RBMap.mem @x0 @x1 @x2 @x11 @x4) @x15))
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(130,4-135,28)
                                  (and
                                   ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(135,24-135,27)
                                   (or
                                    label_4
                                    ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(135,24-135,27)
                                    (Valid
                                     ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(135,24-135,27)
                                     (Prims.precedes
                                      U_zero
                                      U_zero
                                      (FStar.RBMap.t @x0 @x1)
                                      (FStar.RBMap.t @x0 @x1)
                                      @x13
                                      @x5))
                                    ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(135,24-135,27)
                                    (and
                                     ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(135,24-135,27)
                                     (Valid
                                      ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(135,24-135,27)
                                      (Prims.op_Equals_Equals_Equals
                                       U_zero
                                       (FStar.RBMap.t @x0 @x1)
                                       (FStar.RBMap.t @x0 @x1)
                                       @x13
                                       @x5))
                                     ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(135,24-135,27)
                                     (Valid
                                      ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(135,24-135,27)
                                      (Prims.precedes
                                       U_zero
                                       U_zero
                                       (FStar.RBMap.t @x0 @x1)
                                       (FStar.RBMap.t @x0 @x1)
                                       @x6
                                       @x6))))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(130,4-135,28)
                                   (forall ((@x16 Term))
                                    (! (implies
                                      (and
                                       (HasType @x16 (FStar.RBMap.t @x0 @x1))
                                       ;; def=FStar.RBMap.fst(129,18-129,21); use=FStar.RBMap.fst(130,4-135,28)
                                       (= @x6 @x16))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.RBMap.fst(130,4-135,28)
                                      (forall ((@x17 Term))
                                       (! (implies
                                         (and
                                          (HasType @x17 (FStar.RBMap.t @x0 @x1))
                                          ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(130,4-135,28)
                                          (= (ApplyTT (ApplyTT @x7 @x13) @x6) @x17))
                                         ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(135,17-135,28)
                                         (or
                                          label_5
                                          ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(135,17-135,28)
                                          (Valid
                                           ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(135,17-135,28)
                                           (Prims.precedes
                                            U_zero
                                            U_zero
                                            (FStar.RBMap.t @x0 @x1)
                                            (FStar.RBMap.t @x0 @x1)
                                            @x10
                                            @x5))
                                          ;; def=FStar.RBMap.fst(129,15-135,28); use=FStar.RBMap.fst(135,17-135,28)
                                          (and
                                           ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(135,17-135,28)
                                           (Valid
                                            ;; def=FStar.RBMap.fst(129,15-129,17); use=FStar.RBMap.fst(135,17-135,28)
                                            (Prims.op_Equals_Equals_Equals
                                             U_zero
                                             (FStar.RBMap.t @x0 @x1)
                                             (FStar.RBMap.t @x0 @x1)
                                             @x10
                                             @x5))
                                           ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(135,17-135,28)
                                           (Valid
                                            ;; def=FStar.RBMap.fst(130,4-135,28); use=FStar.RBMap.fst(135,17-135,28)
                                            (Prims.precedes
                                             U_zero
                                             U_zero
                                             (FStar.RBMap.t @x0 @x1)
                                             (FStar.RBMap.t @x0 @x1)
                                             (ApplyTT (ApplyTT @x7 @x13) @x6)
                                             @x6)))))
                                        :qid @query.14)))
                                     :qid @query.13))))
                                 :qid @query.12)))))
                            :qid @query.8)))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4)))
             :qid @query.3)))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.RBMap.inter, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; _: 'a -> _: 'b -> bool
(declare-fun Tm_arrow_5794a2862ffe4390814de299ea1f1d61 (Term Term) Term)
; interpretation_Tm_arrow_5794a2862ffe4390814de299ea1f1d61
;;; Fact-ids: Name FStar.RBMap.filter; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fsti(33,48-33,78); use=FStar.RBMap.fsti(33,36-33,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x1 @x2))
     (and
      ;; def=FStar.RBMap.fsti(33,48-33,78); use=FStar.RBMap.fsti(33,36-33,44)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.RBMap_interpretation_Tm_arrow_5794a2862ffe4390814de299ea1f1d61.1))
      (IsTotFun @x0)
      ;; def=FStar.RBMap.fsti(33,48-33,78); use=FStar.RBMap.fsti(33,36-33,44)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.RBMap_interpretation_Tm_arrow_5794a2862ffe4390814de299ea1f1d61.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x1 @x2)))
    :qid FStar.RBMap_interpretation_Tm_arrow_5794a2862ffe4390814de299ea1f1d61))
  :named FStar.RBMap_interpretation_Tm_arrow_5794a2862ffe4390814de299ea1f1d61))
; kinding_Tm_arrow_5794a2862ffe4390814de299ea1f1d61
;;; Fact-ids: Name FStar.RBMap.filter; Namespace FStar.RBMap
(assert
 (! ;; def=FStar.RBMap.fsti(33,48-33,78); use=FStar.RBMap.fsti(33,36-33,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_5794a2862ffe4390814de299ea1f1d61))
  :named kinding_Tm_arrow_5794a2862ffe4390814de299ea1f1d61))
(push) ;; push{1
; 'a : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_0 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_0
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_0 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_0))
; 'b : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_1 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_1
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_1 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_1))
; p : _: 'a -> _: 'b -> Prims.bool (_: 'a -> _: 'b -> Prims.bool)
(declare-fun x_aec75a88912f76cdbddc39d43bec543e_2 () Term)
; _: 'a -> _: 'b -> bool
(declare-fun Tm_arrow_e739850f071214437f503635829c3f31 () Term)
; kinding_Tm_arrow_e739850f071214437f503635829c3f31
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_e739850f071214437f503635829c3f31 (Tm_type U_zero))
  :named kinding_Tm_arrow_e739850f071214437f503635829c3f31))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(139,21-139,37); use=FStar.RBMap.fst(139,21-139,37)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_e739850f071214437f503635829c3f31)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_e739850f071214437f503635829c3f31))
    :qid FStar.RBMap_pre_typing_Tm_arrow_e739850f071214437f503635829c3f31))
  :named FStar.RBMap_pre_typing_Tm_arrow_e739850f071214437f503635829c3f31))
; interpretation_Tm_arrow_e739850f071214437f503635829c3f31
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(139,21-139,37); use=FStar.RBMap.fst(139,21-139,37)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_e739850f071214437f503635829c3f31)
     (and
      ;; def=FStar.RBMap.fst(139,21-139,37); use=FStar.RBMap.fst(139,21-139,37)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 x_f9b4393cc603a1faf096d292b75c2298_0)
          (HasType @x2 x_f9b4393cc603a1faf096d292b75c2298_1))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBMap_interpretation_Tm_arrow_e739850f071214437f503635829c3f31.1))
      (IsTotFun @x0)
      ;; def=FStar.RBMap.fst(139,21-139,37); use=FStar.RBMap.fst(139,21-139,37)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 x_f9b4393cc603a1faf096d292b75c2298_0) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBMap_interpretation_Tm_arrow_e739850f071214437f503635829c3f31.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_e739850f071214437f503635829c3f31))
    :qid FStar.RBMap_interpretation_Tm_arrow_e739850f071214437f503635829c3f31))
  :named FStar.RBMap_interpretation_Tm_arrow_e739850f071214437f503635829c3f31))
; binder_x_aec75a88912f76cdbddc39d43bec543e_2
;;; Fact-ids: 
(assert
 (! (HasType x_aec75a88912f76cdbddc39d43bec543e_2 Tm_arrow_e739850f071214437f503635829c3f31)
  :named binder_x_aec75a88912f76cdbddc39d43bec543e_2))
; s : FStar.RBMap.t 'a 'b (FStar.RBMap.t 'a 'b)
(declare-fun x_26466fa04a5e01098b63a25731a5a21d_3 () Term)
; binder_x_26466fa04a5e01098b63a25731a5a21d_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_26466fa04a5e01098b63a25731a5a21d_3
   (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1))
  :named binder_x_26466fa04a5e01098b63a25731a5a21d_3))

(declare-fun Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(140,2-142,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c))
  :named refinement_kinding_Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(140,2-142,62)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBMap.t @x2 @x3))
      ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(140,2-142,62)
      ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(140,2-142,62)
      (Valid
       ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(140,2-142,62)
       (Prims.precedes
        U_zero
        U_zero
        (FStar.RBMap.t @x2 @x3)
        (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
        @x1
        x_26466fa04a5e01098b63a25731a5a21d_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c))
  :named refinement_interpretation_Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c))
; haseq for Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(140,2-142,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.RBMap.t @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c @x0 @x1))))
    :qid haseqTm_refine_98f3ec4abcab1d762a7a9435b298eb0c))
  :named haseqTm_refine_98f3ec4abcab1d762a7a9435b298eb0c))
(declare-fun FStar.RBMap.for_all (Term Term Term Term) Term)


; p: (_: 'a -> _: 'b -> bool) -> s: t 'a 'b {s << s} -> bool
(declare-fun Tm_arrow_b947a89f0cecca633b77d3d6fe58e421 () Term)
; kinding_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_b947a89f0cecca633b77d3d6fe58e421 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(140,2-142,62)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_b947a89f0cecca633b77d3d6fe58e421)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_b947a89f0cecca633b77d3d6fe58e421))
    :qid FStar.RBMap_pre_typing_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421))
  :named FStar.RBMap_pre_typing_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421))
; interpretation_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(140,2-142,62)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_b947a89f0cecca633b77d3d6fe58e421)
     (and
      ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(140,2-142,62)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x1 @x2))
          (HasType @x4 (Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c @x1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid FStar.RBMap_interpretation_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421.1))
      (IsTotFun @x0)
      ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(140,2-142,62)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBMap_interpretation_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421.2))
      ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(140,2-142,62)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (Tm_type U_zero)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBMap_interpretation_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421.3))
      ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(140,2-142,62)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBMap_interpretation_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421.4))))
    :pattern ((HasTypeZ @x0 Tm_arrow_b947a89f0cecca633b77d3d6fe58e421))
    :qid FStar.RBMap_interpretation_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421))
  :named FStar.RBMap_interpretation_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421))
(declare-fun FStar.RBMap.for_all@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(139,8-139,15); use=FStar.RBMap.fst(139,8-139,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.for_all@tok @x0) @x1) @x2) @x3)
     (FStar.RBMap.for_all @x0 @x1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.for_all@tok @x0) @x1) @x2) @x3))
    :qid token_correspondence_FStar.RBMap.for_all))
  :named token_correspondence_FStar.RBMap.for_all))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(139,8-139,15); use=FStar.RBMap.fst(139,8-139,15)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBMap.for_all@tok Tm_arrow_b947a89f0cecca633b77d3d6fe58e421))
     ;; def=FStar.RBMap.fst(139,8-139,15); use=FStar.RBMap.fst(139,8-139,15)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.for_all@tok @x1) @x2) @x3) @x4)
        (FStar.RBMap.for_all @x1 @x2 @x3 @x4))
       :pattern ((FStar.RBMap.for_all @x1 @x2 @x3 @x4))
       :qid function_token_typing_FStar.RBMap.for_all.1)))
    :pattern ((ApplyTT @x0 FStar.RBMap.for_all@tok))
    :qid function_token_typing_FStar.RBMap.for_all))
  :named function_token_typing_FStar.RBMap.for_all))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(139,8-139,15); use=FStar.RBMap.fst(139,8-139,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x0 @x1))
      (HasType @x3 (Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c @x0 @x1)))
     (HasType (FStar.RBMap.for_all @x0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.RBMap.for_all @x0 @x1 @x2 @x3))
    :qid typing_FStar.RBMap.for_all))
  :named typing_FStar.RBMap.for_all))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(L? s) /\ ~(N? s) ==> Prims.l_False) /\
;   (~(L? s) ==>
;     (forall (b: FStar.RBMap.color)
;         (b: FStar.RBMap.t 'a 'b)
;         (b: 'a)
;         (b: 'b)
;         (b: FStar.RBMap.t 'a 'b).
;         s == FStar.RBMap.N (b, b, b, b, b) ==>
;         (p b b ==> b << s) /\ (p b b && FStar.RBMap.for_all p b ==> b << s)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec for_all’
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
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(140,2-142,62)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(140,2-142,62)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(140,2-142,62)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(140,2-142,62)
      (and
       (implies
        ;; def=FStar.RBMap.fst(139,40-139,41); use=FStar.RBMap.fst(140,8-140,9)
        (and
         ;; def=FStar.RBMap.fst(139,40-139,41); use=FStar.RBMap.fst(140,8-140,9)
         (not
          ;; def=FStar.RBMap.fst(139,40-139,41); use=FStar.RBMap.fst(140,8-140,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_3)))
         ;; def=FStar.RBMap.fst(139,40-139,41); use=FStar.RBMap.fst(140,8-140,9)
         (not
          ;; def=FStar.RBMap.fst(139,40-139,41); use=FStar.RBMap.fst(140,8-140,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(140,2-142,62)
        (not
         ;; def=FStar.RBMap.fst(139,40-139,41); use=FStar.RBMap.fst(140,8-140,9)
         (BoxBool_proj_0
          (FStar.RBMap.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1
           x_26466fa04a5e01098b63a25731a5a21d_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(140,2-142,62)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBMap.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(140,2-142,62)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (FStar.RBMap.t
                x_f9b4393cc603a1faf096d292b75c2298_0
                x_f9b4393cc603a1faf096d292b75c2298_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(140,2-142,62)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(140,2-142,62)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_f9b4393cc603a1faf096d292b75c2298_1)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(140,2-142,62)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (FStar.RBMap.t
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1))
                        ;; def=FStar.RBMap.fst(139,40-142,22); use=FStar.RBMap.fst(140,8-142,22)
                        (=
                         x_26466fa04a5e01098b63a25731a5a21d_3
                         (FStar.RBMap.N
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1
                          (FStar.Pervasives.Native.Mktuple5
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBMap.color
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_f9b4393cc603a1faf096d292b75c2298_1
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x1
                           @x2
                           @x3
                           @x4
                           @x5))))
                       ;; def=FStar.RBMap.fst(142,10-142,47); use=FStar.RBMap.fst(142,26-142,62)
                       (and
                        (implies
                         ;; def=FStar.RBMap.fst(142,26-142,32); use=FStar.RBMap.fst(142,26-142,32)
                         (BoxBool_proj_0
                          (ApplyTT (ApplyTT x_aec75a88912f76cdbddc39d43bec543e_2 @x3) @x4))
                         ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(142,46-142,47)
                         (or
                          label_2
                          ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(142,46-142,47)
                          (Valid
                           ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(142,46-142,47)
                           (Prims.precedes
                            U_zero
                            U_zero
                            (FStar.RBMap.t
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1)
                            (FStar.RBMap.t
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1)
                            @x2
                            x_26466fa04a5e01098b63a25731a5a21d_3))))
                        (implies
                         ;; def=FStar.RBMap.fst(142,26-142,47); use=FStar.RBMap.fst(142,26-142,47)
                         (and
                          (BoxBool_proj_0
                           (ApplyTT (ApplyTT x_aec75a88912f76cdbddc39d43bec543e_2 @x3) @x4))
                          (BoxBool_proj_0
                           (FStar.RBMap.for_all
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1
                            x_aec75a88912f76cdbddc39d43bec543e_2
                            @x2)))
                         ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(142,61-142,62)
                         (or
                          label_3
                          ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(142,61-142,62)
                          (Valid
                           ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(142,61-142,62)
                           (Prims.precedes
                            U_zero
                            U_zero
                            (FStar.RBMap.t
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1)
                            (FStar.RBMap.t
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1)
                            @x5
                            x_26466fa04a5e01098b63a25731a5a21d_3))))))
                      :qid @query.6)))
                   :qid @query.5)))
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

; QUERY ID: (FStar.RBMap.for_all, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.bool))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(140,2-142,62)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(140,2-142,62)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(140,2-142,62)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBMap.fst(140,2-142,62)
      (and
       (implies
        ;; def=FStar.RBMap.fst(139,40-139,41); use=FStar.RBMap.fst(140,8-140,9)
        (and
         ;; def=FStar.RBMap.fst(139,40-139,41); use=FStar.RBMap.fst(140,8-140,9)
         (not
          ;; def=FStar.RBMap.fst(139,40-139,41); use=FStar.RBMap.fst(140,8-140,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_3)))
         ;; def=FStar.RBMap.fst(139,40-139,41); use=FStar.RBMap.fst(140,8-140,9)
         (not
          ;; def=FStar.RBMap.fst(139,40-139,41); use=FStar.RBMap.fst(140,8-140,9)
          (BoxBool_proj_0
           (FStar.RBMap.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_f9b4393cc603a1faf096d292b75c2298_1
            x_26466fa04a5e01098b63a25731a5a21d_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBMap.fst(140,2-142,62)
        (not
         ;; def=FStar.RBMap.fst(139,40-139,41); use=FStar.RBMap.fst(140,8-140,9)
         (BoxBool_proj_0
          (FStar.RBMap.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_f9b4393cc603a1faf096d292b75c2298_1
           x_26466fa04a5e01098b63a25731a5a21d_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(140,2-142,62)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBMap.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(140,2-142,62)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (FStar.RBMap.t
                x_f9b4393cc603a1faf096d292b75c2298_0
                x_f9b4393cc603a1faf096d292b75c2298_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(140,2-142,62)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(140,2-142,62)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_f9b4393cc603a1faf096d292b75c2298_1)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBMap.fst(140,2-142,62)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (FStar.RBMap.t
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1))
                        ;; def=FStar.RBMap.fst(139,40-142,22); use=FStar.RBMap.fst(140,8-142,22)
                        (=
                         x_26466fa04a5e01098b63a25731a5a21d_3
                         (FStar.RBMap.N
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f9b4393cc603a1faf096d292b75c2298_1
                          (FStar.Pervasives.Native.Mktuple5
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBMap.color
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_f9b4393cc603a1faf096d292b75c2298_1
                           (FStar.RBMap.t
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1)
                           @x1
                           @x2
                           @x3
                           @x4
                           @x5))))
                       ;; def=FStar.RBMap.fst(142,10-142,47); use=FStar.RBMap.fst(142,26-142,62)
                       (and
                        (implies
                         ;; def=FStar.RBMap.fst(142,26-142,32); use=FStar.RBMap.fst(142,26-142,32)
                         (BoxBool_proj_0
                          (ApplyTT (ApplyTT x_aec75a88912f76cdbddc39d43bec543e_2 @x3) @x4))
                         ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(142,46-142,47)
                         (or
                          label_2
                          ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(142,46-142,47)
                          (Valid
                           ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(142,46-142,47)
                           (Prims.precedes
                            U_zero
                            U_zero
                            (FStar.RBMap.t
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1)
                            (FStar.RBMap.t
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1)
                            @x2
                            x_26466fa04a5e01098b63a25731a5a21d_3))))
                        (implies
                         ;; def=FStar.RBMap.fst(142,26-142,47); use=FStar.RBMap.fst(142,26-142,47)
                         (and
                          (BoxBool_proj_0
                           (ApplyTT (ApplyTT x_aec75a88912f76cdbddc39d43bec543e_2 @x3) @x4))
                          (BoxBool_proj_0
                           (FStar.RBMap.for_all
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_1
                            x_aec75a88912f76cdbddc39d43bec543e_2
                            @x2)))
                         ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(142,61-142,62)
                         (or
                          label_3
                          ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(142,61-142,62)
                          (Valid
                           ;; def=FStar.RBMap.fst(140,2-142,62); use=FStar.RBMap.fst(142,61-142,62)
                           (Prims.precedes
                            U_zero
                            U_zero
                            (FStar.RBMap.t
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1)
                            (FStar.RBMap.t
                             x_f9b4393cc603a1faf096d292b75c2298_0
                             x_f9b4393cc603a1faf096d292b75c2298_1)
                            @x5
                            x_26466fa04a5e01098b63a25731a5a21d_3))))))
                      :qid @query.6)))
                   :qid @query.5)))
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

; QUERY ID: (FStar.RBMap.for_all, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; 'a : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_0 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_0
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_0 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_0))
; 'b : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_1 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_1
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_1 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_1))
; p : _: 'a -> _: 'b -> Prims.bool (_: 'a -> _: 'b -> Prims.bool)
(declare-fun x_aec75a88912f76cdbddc39d43bec543e_2 () Term)
; _: 'a -> _: 'b -> bool
(declare-fun Tm_arrow_e739850f071214437f503635829c3f31 () Term)
; kinding_Tm_arrow_e739850f071214437f503635829c3f31
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_e739850f071214437f503635829c3f31 (Tm_type U_zero))
  :named kinding_Tm_arrow_e739850f071214437f503635829c3f31))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(144,21-144,37); use=FStar.RBMap.fst(144,21-144,37)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_e739850f071214437f503635829c3f31)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_e739850f071214437f503635829c3f31))
    :qid FStar.RBMap_pre_typing_Tm_arrow_e739850f071214437f503635829c3f31))
  :named FStar.RBMap_pre_typing_Tm_arrow_e739850f071214437f503635829c3f31))
; interpretation_Tm_arrow_e739850f071214437f503635829c3f31
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(144,21-144,37); use=FStar.RBMap.fst(144,21-144,37)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_e739850f071214437f503635829c3f31)
     (and
      ;; def=FStar.RBMap.fst(144,21-144,37); use=FStar.RBMap.fst(144,21-144,37)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 x_f9b4393cc603a1faf096d292b75c2298_0)
          (HasType @x2 x_f9b4393cc603a1faf096d292b75c2298_1))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBMap_interpretation_Tm_arrow_e739850f071214437f503635829c3f31.1))
      (IsTotFun @x0)
      ;; def=FStar.RBMap.fst(144,21-144,37); use=FStar.RBMap.fst(144,21-144,37)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 x_f9b4393cc603a1faf096d292b75c2298_0) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBMap_interpretation_Tm_arrow_e739850f071214437f503635829c3f31.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_e739850f071214437f503635829c3f31))
    :qid FStar.RBMap_interpretation_Tm_arrow_e739850f071214437f503635829c3f31))
  :named FStar.RBMap_interpretation_Tm_arrow_e739850f071214437f503635829c3f31))
; binder_x_aec75a88912f76cdbddc39d43bec543e_2
;;; Fact-ids: 
(assert
 (! (HasType x_aec75a88912f76cdbddc39d43bec543e_2 Tm_arrow_e739850f071214437f503635829c3f31)
  :named binder_x_aec75a88912f76cdbddc39d43bec543e_2))
; s : FStar.RBMap.t 'a 'b (FStar.RBMap.t 'a 'b)
(declare-fun x_26466fa04a5e01098b63a25731a5a21d_3 () Term)
; binder_x_26466fa04a5e01098b63a25731a5a21d_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_26466fa04a5e01098b63a25731a5a21d_3
   (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1))
  :named binder_x_26466fa04a5e01098b63a25731a5a21d_3))

(declare-fun Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(145,2-147,62); use=FStar.RBMap.fst(145,2-147,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c))
  :named refinement_kinding_Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(145,2-147,62); use=FStar.RBMap.fst(145,2-147,62)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBMap.t @x2 @x3))
      ;; def=FStar.RBMap.fst(145,2-147,62); use=FStar.RBMap.fst(145,2-147,62)
      ;; def=FStar.RBMap.fst(145,2-147,62); use=FStar.RBMap.fst(145,2-147,62)
      (Valid
       ;; def=FStar.RBMap.fst(145,2-147,62); use=FStar.RBMap.fst(145,2-147,62)
       (Prims.precedes
        U_zero
        U_zero
        (FStar.RBMap.t @x2 @x3)
        (FStar.RBMap.t x_f9b4393cc603a1faf096d292b75c2298_0 x_f9b4393cc603a1faf096d292b75c2298_1)
        @x1
        x_26466fa04a5e01098b63a25731a5a21d_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c))
  :named refinement_interpretation_Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c))
; haseq for Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(145,2-147,62); use=FStar.RBMap.fst(145,2-147,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.RBMap.t @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c @x0 @x1))))
    :qid haseqTm_refine_98f3ec4abcab1d762a7a9435b298eb0c))
  :named haseqTm_refine_98f3ec4abcab1d762a7a9435b298eb0c))
(declare-fun FStar.RBMap.for_any (Term Term Term Term) Term)


; p: (_: 'a -> _: 'b -> bool) -> s: t 'a 'b {s << s} -> bool
(declare-fun Tm_arrow_b947a89f0cecca633b77d3d6fe58e421 () Term)
; kinding_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_b947a89f0cecca633b77d3d6fe58e421 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(145,2-147,62); use=FStar.RBMap.fst(145,2-147,62)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_b947a89f0cecca633b77d3d6fe58e421)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_b947a89f0cecca633b77d3d6fe58e421))
    :qid FStar.RBMap_pre_typing_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421))
  :named FStar.RBMap_pre_typing_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421))
; interpretation_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(145,2-147,62); use=FStar.RBMap.fst(145,2-147,62)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_b947a89f0cecca633b77d3d6fe58e421)
     (and
      ;; def=FStar.RBMap.fst(145,2-147,62); use=FStar.RBMap.fst(145,2-147,62)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x1 @x2))
          (HasType @x4 (Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c @x1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid FStar.RBMap_interpretation_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421.1))
      (IsTotFun @x0)
      ;; def=FStar.RBMap.fst(145,2-147,62); use=FStar.RBMap.fst(145,2-147,62)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBMap_interpretation_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421.2))
      ;; def=FStar.RBMap.fst(145,2-147,62); use=FStar.RBMap.fst(145,2-147,62)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (Tm_type U_zero)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBMap_interpretation_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421.3))
      ;; def=FStar.RBMap.fst(145,2-147,62); use=FStar.RBMap.fst(145,2-147,62)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_type U_zero))
          (HasType @x3 (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBMap_interpretation_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421.4))))
    :pattern ((HasTypeZ @x0 Tm_arrow_b947a89f0cecca633b77d3d6fe58e421))
    :qid FStar.RBMap_interpretation_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421))
  :named FStar.RBMap_interpretation_Tm_arrow_b947a89f0cecca633b77d3d6fe58e421))
(declare-fun FStar.RBMap.for_any@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(144,8-144,15); use=FStar.RBMap.fst(144,8-144,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.for_any@tok @x0) @x1) @x2) @x3)
     (FStar.RBMap.for_any @x0 @x1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.for_any@tok @x0) @x1) @x2) @x3))
    :qid token_correspondence_FStar.RBMap.for_any))
  :named token_correspondence_FStar.RBMap.for_any))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(144,8-144,15); use=FStar.RBMap.fst(144,8-144,15)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBMap.for_any@tok Tm_arrow_b947a89f0cecca633b77d3d6fe58e421))
     ;; def=FStar.RBMap.fst(144,8-144,15); use=FStar.RBMap.fst(144,8-144,15)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBMap.for_any@tok @x1) @x2) @x3) @x4)
        (FStar.RBMap.for_any @x1 @x2 @x3 @x4))
       :pattern ((FStar.RBMap.for_any @x1 @x2 @x3 @x4))
       :qid function_token_typing_FStar.RBMap.for_any.1)))
    :pattern ((ApplyTT @x0 FStar.RBMap.for_any@tok))
    :qid function_token_typing_FStar.RBMap.for_any))
  :named function_token_typing_FStar.RBMap.for_any))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBMap.fst(144,8-144,15); use=FStar.RBMap.fst(144,8-144,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (Tm_arrow_5794a2862ffe4390814de299ea1f1d61 @x0 @x1))
      (HasType @x3 (Tm_refine_98f3ec4abcab1d762a7a9435b298eb0c @x0 @x1)))
     (HasType (FStar.RBMap.for_any @x0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.RBMap.for_any @x0 @x1 @x2 @x3))
    :qid typing_FStar.RBMap.for_any))
  :named typing_FStar.RBMap.for_any))
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   ~(L? s) /\ ~(N? s) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec for_any’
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
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBMap.fst(145,2-147,62)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(145,2-147,62)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBMap.fst(145,2-147,62)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1))
       ;; def=FStar.RBMap.fst(144,40-144,41); use=FStar.RBMap.fst(145,8-145,9)
       (not
        ;; def=FStar.RBMap.fst(144,40-144,41); use=FStar.RBMap.fst(145,8-145,9)
        (BoxBool_proj_0
         (FStar.RBMap.uu___is_L
          x_f9b4393cc603a1faf096d292b75c2298_0
          x_f9b4393cc603a1faf096d292b75c2298_1
          x_26466fa04a5e01098b63a25731a5a21d_3)))
       ;; def=FStar.RBMap.fst(144,40-144,41); use=FStar.RBMap.fst(145,8-145,9)
       (not
        ;; def=FStar.RBMap.fst(144,40-144,41); use=FStar.RBMap.fst(145,8-145,9)
        (BoxBool_proj_0
         (FStar.RBMap.uu___is_N
          x_f9b4393cc603a1faf096d292b75c2298_0
          x_f9b4393cc603a1faf096d292b75c2298_1
          x_26466fa04a5e01098b63a25731a5a21d_3))))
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

; QUERY ID: (FStar.RBMap.for_any, 1)
; STATUS: unsat
