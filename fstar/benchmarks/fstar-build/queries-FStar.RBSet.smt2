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
 FStar.Pervasives.Native.Mktuple4
 (Universe Universe Universe Universe Term Term Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@3 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_4 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_c (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_d (Term) Term)
; Constructor
(declare-fun
 FStar.Pervasives.Native.tuple4
 (Universe Universe Universe Universe Term Term Term Term)
 Term)
; token
(declare-fun FStar.Pervasives.Native.tuple4@tok (Universe Universe Universe Universe) Term)
; Constructor
(declare-fun FStar.RBSet.B () Term)
; data constructor proxy: FStar.RBSet.B
(declare-fun FStar.RBSet.B@tok () Term)
; Constructor
(declare-fun FStar.RBSet.L (Term) Term)
; Projector
(declare-fun FStar.RBSet.L_@a (Term) Term)
; Constructor
(declare-fun FStar.RBSet.N (Term Term) Term)
; Projector
(declare-fun FStar.RBSet.N_@_0 (Term) Term)
; Projector
(declare-fun FStar.RBSet.N_@a (Term) Term)
; Constructor
(declare-fun FStar.RBSet.R () Term)
; data constructor proxy: FStar.RBSet.R
(declare-fun FStar.RBSet.R@tok () Term)
; Constructor
(declare-fun FStar.RBSet.color () Term)
; Constructor
(declare-fun FStar.RBSet.t (Term) Term)
; token
(declare-fun FStar.RBSet.t@tok () Term)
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
(define-fun is-FStar.Pervasives.Native.Mktuple4 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 172)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple4
    (FStar.Pervasives.Native.Mktuple4_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@2 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@3 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_c __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_d __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_2 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_3 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_4 __@x0)))))
; Discriminator definition
(define-fun is-FStar.RBSet.B ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 130) (= __@x0 FStar.RBSet.B)))
; Discriminator definition
(define-fun is-FStar.RBSet.L ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 158) (= __@x0 (FStar.RBSet.L (FStar.RBSet.L_@a __@x0)))))
; Discriminator definition
(define-fun is-FStar.RBSet.N ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 163)
  (= __@x0 (FStar.RBSet.N (FStar.RBSet.N_@a __@x0) (FStar.RBSet.N_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.RBSet.R ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 128) (= __@x0 FStar.RBSet.R)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
; Assumption: FStar.Pervasives.Native.tuple4__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x4 (Tm_type @u0))
        (HasType @x5 (Tm_type @u1))
        (HasType @x6 (Tm_type @u2))
        (HasType @x7 (Tm_type @u3))
        (Valid (Prims.hasEq @u0 @x4))
        (Valid (Prims.hasEq @u1 @x5))
        (Valid (Prims.hasEq @u2 @x6))
        (Valid (Prims.hasEq @u3 @x7)))
       (Valid
        (Prims.hasEq
         (U_max (U_max (U_max @u0 @u3) @u2) @u1)
         (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))))
      :pattern
       ((Prims.hasEq
         (U_max (U_max (U_max @u0 @u3) @u2) @u1)
         (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)))
      :qid assumption_FStar.Pervasives.Native.tuple4__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.tuple4__uu___haseq))
  :named assumption_FStar.Pervasives.Native.tuple4__uu___haseq))
; Assumption: FStar.RBSet.color__uu___haseq
;;; Fact-ids: Name FStar.RBSet.color__uu___haseq; Namespace FStar.RBSet
(assert
 (! (Valid (Prims.hasEq U_zero FStar.RBSet.color)) :named assumption_FStar.RBSet.color__uu___haseq))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     172
     (Term_constr_id
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple4))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple4))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (= 165 (Term_constr_id (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)))
    :pattern ((FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple4))
  :named constructor_distinct_FStar.Pervasives.Native.tuple4))
; Constructor distinct
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! (= 130 (Term_constr_id FStar.RBSet.B)) :named constructor_distinct_FStar.RBSet.B))
; Constructor distinct
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(27,4-27,5); use=FStar.RBSet.fst(27,4-27,5)
  (forall ((@x0 Term))
   (! (= 158 (Term_constr_id (FStar.RBSet.L @x0)))
    :pattern ((FStar.RBSet.L @x0))
    :qid constructor_distinct_FStar.RBSet.L))
  :named constructor_distinct_FStar.RBSet.L))
; Constructor distinct
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 163 (Term_constr_id (FStar.RBSet.N @x0 @x1)))
    :pattern ((FStar.RBSet.N @x0 @x1))
    :qid constructor_distinct_FStar.RBSet.N))
  :named constructor_distinct_FStar.RBSet.N))
; Constructor distinct
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! (= 128 (Term_constr_id FStar.RBSet.R)) :named constructor_distinct_FStar.RBSet.R))
; Constructor distinct
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! (= 122 (Term_constr_id FStar.RBSet.color)) :named constructor_distinct_FStar.RBSet.color))
; Constructor distinct
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(26,5-26,6); use=FStar.RBSet.fst(26,5-26,6)
  (forall ((@x0 Term))
   (! (= 151 (Term_constr_id (FStar.RBSet.t @x0)))
    :pattern ((FStar.RBSet.t @x0))
    :qid constructor_distinct_FStar.RBSet.t))
  :named constructor_distinct_FStar.RBSet.t))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Fuel)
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
     (@x14 Term)
     (@x15 Term)
     (@x16 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
      (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x13 @x14 @x15 @x16))
     (and
      (HasTypeFuel @u0 @x13 (Tm_type @u1))
      (HasTypeFuel @u0 @x14 (Tm_type @u2))
      (HasTypeFuel @u0 @x15 (Tm_type @u3))
      (HasTypeFuel @u0 @x16 (Tm_type @u4))
      (HasTypeFuel @u0 @x9 @x13)
      (HasTypeFuel @u0 @x10 @x14)
      (HasTypeFuel @u0 @x11 @x15)
      (HasTypeFuel @u0 @x12 @x16)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
       (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x13 @x14 @x15 @x16)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple4))
  :named data_elim_FStar.Pervasives.Native.Mktuple4))
; data constructor typing elim
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(27,4-27,5); use=FStar.RBSet.fst(27,4-27,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.RBSet.L @x1) (FStar.RBSet.t @x2))
     (HasTypeFuel @u0 @x2 (Tm_type U_zero)))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.RBSet.L @x1) (FStar.RBSet.t @x2)))
    :qid data_elim_FStar.RBSet.L))
  :named data_elim_FStar.RBSet.L))
; data constructor typing elim
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.RBSet.N @x1 @x2) (FStar.RBSet.t @x3))
     (and
      (HasTypeFuel @u0 @x3 (Tm_type U_zero))
      (HasTypeFuel
       @u0
       @x2
       (FStar.Pervasives.Native.tuple4
        U_zero
        U_zero
        U_zero
        U_zero
        FStar.RBSet.color
        (FStar.RBSet.t @x3)
        @x3
        (FStar.RBSet.t @x3)))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.RBSet.N @x1 @x2) (FStar.RBSet.t @x3)))
    :qid data_elim_FStar.RBSet.N))
  :named data_elim_FStar.RBSet.N))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Fuel)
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
     (@x12 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x6 (Tm_type @u2))
      (HasTypeFuel @u0 @x7 (Tm_type @u3))
      (HasTypeFuel @u0 @x8 (Tm_type @u4))
      (HasTypeFuel @u0 @x9 @x5)
      (HasTypeFuel @u0 @x10 @x6)
      (HasTypeFuel @u0 @x11 @x7)
      (HasTypeFuel @u0 @x12 @x8))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
      (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
       (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple4@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple4@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(24,19-24,20); use=FStar.RBSet.fst(24,19-24,20)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.RBSet.B FStar.RBSet.color)
    :pattern ((HasTypeFuel @u0 FStar.RBSet.B FStar.RBSet.color))
    :qid data_typing_intro_FStar.RBSet.B@tok))
  :named data_typing_intro_FStar.RBSet.B@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(27,4-27,5); use=FStar.RBSet.fst(27,4-27,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_type U_zero))
     (HasTypeFuel @u0 (FStar.RBSet.L @x1) (FStar.RBSet.t @x1)))
    :pattern ((HasTypeFuel @u0 (FStar.RBSet.L @x1) (FStar.RBSet.t @x1)))
    :qid data_typing_intro_FStar.RBSet.L@tok))
  :named data_typing_intro_FStar.RBSet.L@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      (HasTypeFuel
       @u0
       @x2
       (FStar.Pervasives.Native.tuple4
        U_zero
        U_zero
        U_zero
        U_zero
        FStar.RBSet.color
        (FStar.RBSet.t @x1)
        @x1
        (FStar.RBSet.t @x1))))
     (HasTypeFuel @u0 (FStar.RBSet.N @x1 @x2) (FStar.RBSet.t @x1)))
    :pattern ((HasTypeFuel @u0 (FStar.RBSet.N @x1 @x2) (FStar.RBSet.t @x1)))
    :qid data_typing_intro_FStar.RBSet.N@tok))
  :named data_typing_intro_FStar.RBSet.N@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(24,15-24,16); use=FStar.RBSet.fst(24,15-24,16)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.RBSet.R FStar.RBSet.color)
    :pattern ((HasTypeFuel @u0 FStar.RBSet.R FStar.RBSet.color))
    :qid data_typing_intro_FStar.RBSet.R@tok))
  :named data_typing_intro_FStar.RBSet.R@tok))
; equality for proxy
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! (= FStar.RBSet.B@tok FStar.RBSet.B) :named equality_tok_FStar.RBSet.B@tok))
; equality for proxy
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! (= FStar.RBSet.R@tok FStar.RBSet.R) :named equality_tok_FStar.RBSet.R@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (= 166 (Term_constr_id (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3)))
    :pattern ((FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3))
    :qid fresh_token_FStar.Pervasives.Native.tuple4@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple4@tok))
; fresh token
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! (= 152 (Term_constr_id FStar.RBSet.t@tok)) :named fresh_token_FStar.RBSet.t@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple4 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9))
     (and
      (is-FStar.Pervasives.Native.Mktuple4 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple4_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple4_@1 @x1))
      (= @u4 (FStar.Pervasives.Native.Mktuple4_@2 @x1))
      (= @u5 (FStar.Pervasives.Native.Mktuple4_@3 @x1))
      (= @x6 (FStar.Pervasives.Native.Mktuple4_@_a @x1))
      (= @x7 (FStar.Pervasives.Native.Mktuple4_@_b @x1))
      (= @x8 (FStar.Pervasives.Native.Mktuple4_@_c @x1))
      (= @x9 (FStar.Pervasives.Native.Mktuple4_@_d @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple4 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple4))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple4))
; inversion axiom
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(24,5-24,10); use=FStar.RBSet.fst(24,5-24,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.RBSet.color)
     (or (is-FStar.RBSet.R @x1) (is-FStar.RBSet.B @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.RBSet.color))
    :qid fuel_guarded_inversion_FStar.RBSet.color))
  :named fuel_guarded_inversion_FStar.RBSet.color))
; inversion axiom
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(26,5-26,6); use=FStar.RBSet.fst(26,5-26,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.RBSet.t @x2))
     (or
      (and (is-FStar.RBSet.L @x1) (= @x2 (FStar.RBSet.L_@a @x1)))
      (and (is-FStar.RBSet.N @x1) (= @x2 (FStar.RBSet.N_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.RBSet.t @x2)))
    :qid fuel_guarded_inversion_FStar.RBSet.t))
  :named fuel_guarded_inversion_FStar.RBSet.t))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3))
     :pattern ((FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok))
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@x4 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok.1))
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5))
     :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok.2))
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall
     ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (IsTotFun
      (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6))
     :pattern
      ((ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok.3))
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term))
    (! (implies
      (and
       (HasType @x4 (Tm_type @u0))
       (HasType @x5 (Tm_type @u1))
       (HasType @x6 (Tm_type @u2))
       (HasType @x7 (Tm_type @u3)))
      (HasType
       (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
       (Tm_type (U_max (U_max (U_max @u0 @u3) @u2) @u1))))
     :pattern ((FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok.4)))
  :named kinding_FStar.Pervasives.Native.tuple4@tok))
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! (HasType FStar.RBSet.color (Tm_type U_zero)) :named kinding_FStar.RBSet.color@tok))
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! (and
   (IsTotFun FStar.RBSet.t@tok)
   ;; def=FStar.RBSet.fst(26,5-26,6); use=FStar.RBSet.fst(26,5-26,6)
   (forall ((@x0 Term))
    (! (implies (HasType @x0 (Tm_type U_zero)) (HasType (FStar.RBSet.t @x0) (Tm_type U_zero)))
     :pattern ((FStar.RBSet.t @x0))
     :qid kinding_FStar.RBSet.t@tok)))
  :named kinding_FStar.RBSet.t@tok))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@0
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @u0)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@1
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @u1)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@2
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @u2)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@3
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @u3)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_1
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x8)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_2
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x9)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_3
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x10)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_4
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x11)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_4))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_4))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_a
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x4)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_b
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x5)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_c
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x6)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_c))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_c))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_d
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x7)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_d))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_d))
; Projection inverse
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(27,4-27,5); use=FStar.RBSet.fst(27,4-27,5)
  (forall ((@x0 Term))
   (! (= (FStar.RBSet.L_@a (FStar.RBSet.L @x0)) @x0)
    :pattern ((FStar.RBSet.L @x0))
    :qid projection_inverse_FStar.RBSet.L_@a))
  :named projection_inverse_FStar.RBSet.L_@a))
; Projection inverse
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.RBSet.N_@_0 (FStar.RBSet.N @x0 @x1)) @x1)
    :pattern ((FStar.RBSet.N @x0 @x1))
    :qid projection_inverse_FStar.RBSet.N_@_0))
  :named projection_inverse_FStar.RBSet.N_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.RBSet.N_@a (FStar.RBSet.N @x0 @x1)) @x0)
    :pattern ((FStar.RBSet.N @x0 @x1))
    :qid projection_inverse_FStar.RBSet.N_@a))
  :named projection_inverse_FStar.RBSet.N_@a))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Fuel)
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
     (@x14 Term)
     (@x15 Term)
     (@x16 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
      (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x13 @x14 @x15 @x16))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x10
        (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x11
        (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x12
        (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
       (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x13 @x14 @x15 @x16)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple4))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple4))
; subterm ordering
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.RBSet.N @x1 @x2) (FStar.RBSet.t @x3))
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 (FStar.RBSet.N @x1 @x2))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.RBSet.N @x1 @x2) (FStar.RBSet.t @x3)))
    :qid subterm_ordering_FStar.RBSet.N))
  :named subterm_ordering_FStar.RBSet.N))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6)
      @x7)
     (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6)
       @x7))
    :pattern ((FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :qid token_correspondence_FStar.Pervasives.Native.tuple4@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple4@tok))
; name-token correspondence
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(26,5-26,6); use=FStar.RBSet.fst(26,5-26,6)
  (forall ((@x0 Term))
   (! (= (ApplyTT FStar.RBSet.t@tok @x0) (FStar.RBSet.t @x0))
    :pattern ((ApplyTT FStar.RBSet.t@tok @x0))
    :pattern ((FStar.RBSet.t @x0))
    :qid token_correspondence_FStar.RBSet.t@tok))
  :named token_correspondence_FStar.RBSet.t@tok))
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
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! (HasType FStar.RBSet.B@tok FStar.RBSet.color) :named typing_tok_FStar.RBSet.B@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! (HasType FStar.RBSet.R@tok FStar.RBSet.color) :named typing_tok_FStar.RBSet.R@tok))
(push) ;; push{3
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0).
;   Prims.hasEq a /\
;   (forall (a: Type0). {:pattern Prims.hasEq (FStar.RBSet.t a)}
;       Prims.hasEq a ==> Prims.hasEq (FStar.RBSet.t a)) ==>
;   (forall (_0: FStar.RBSet.color & FStar.RBSet.t a & a & FStar.RBSet.t a).
;       (* - Failed to prove that the type\n    ‘FStar.RBSet.t’\n    supports decidable equality because of this argument.\n  - Add either the ‘noeq’ or ‘unopteq’ qualifier *)
;       Prims.hasEq (FStar.RBSet.color & FStar.RBSet.t a & a & FStar.RBSet.t a))
; Context: While encoding a query
; While typechecking the top-level declaration ‘type FStar.RBSet.t’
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
       (HasType @x0 (Tm_type U_zero))
       ;; def=FStar.RBSet.fst(26,0-28,30); use=FStar.RBSet.fst(26,0-28,30)
       (Valid
        ;; def=FStar.RBSet.fst(26,0-28,30); use=FStar.RBSet.fst(26,0-28,30)
        (Prims.hasEq U_zero @x0))
       ;; def=FStar.RBSet.fst(26,0-28,30); use=FStar.RBSet.fst(26,0-28,30)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Tm_type U_zero))
           ;; def=FStar.RBSet.fst(26,0-28,30); use=FStar.RBSet.fst(26,0-28,30)
           (Valid
            ;; def=FStar.RBSet.fst(26,0-28,30); use=FStar.RBSet.fst(26,0-28,30)
            (Prims.hasEq U_zero @x1)))
          ;; def=FStar.RBSet.fst(26,0-28,30); use=FStar.RBSet.fst(26,0-28,30)
          (Valid
           ;; def=FStar.RBSet.fst(26,0-28,30); use=FStar.RBSet.fst(26,0-28,30)
           (Prims.hasEq U_zero (FStar.RBSet.t @x1))))
         :pattern ((Prims.hasEq U_zero (FStar.RBSet.t @x1)))
         :qid @query.1)))
      ;; def=FStar.RBSet.fst(26,0-28,30); use=FStar.RBSet.fst(26,0-28,30)
      (forall ((@x1 Term))
       (! (implies
         (HasType
          @x1
          (FStar.Pervasives.Native.tuple4
           U_zero
           U_zero
           U_zero
           U_zero
           FStar.RBSet.color
           (FStar.RBSet.t @x0)
           @x0
           (FStar.RBSet.t @x0)))
         ;; def=FStar.RBSet.fst(26,0-28,30); use=FStar.RBSet.fst(28,9-28,30)
         (or
          label_1
          ;; def=FStar.RBSet.fst(26,0-28,30); use=FStar.RBSet.fst(26,0-28,30)
          (Valid
           ;; def=FStar.RBSet.fst(26,0-28,30); use=FStar.RBSet.fst(26,0-28,30)
           (Prims.hasEq
            U_zero
            (FStar.Pervasives.Native.tuple4
             U_zero
             U_zero
             U_zero
             U_zero
             FStar.RBSet.color
             (FStar.RBSet.t @x0)
             @x0
             (FStar.RBSet.t @x0))))))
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

; QUERY ID: (FStar.RBSet.t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 3}pop
(pop) ;; 2}pop
(pop) ;; 1}pop
; Constructor
(declare-fun
 FStar.Pervasives.Native.Mktuple4
 (Universe Universe Universe Universe Term Term Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@3 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_4 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_c (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_d (Term) Term)
; Constructor
(declare-fun
 FStar.Pervasives.Native.tuple4
 (Universe Universe Universe Universe Term Term Term Term)
 Term)
; token
(declare-fun FStar.Pervasives.Native.tuple4@tok (Universe Universe Universe Universe) Term)
; Constructor
(declare-fun FStar.RBSet.B () Term)
; data constructor proxy: FStar.RBSet.B
(declare-fun FStar.RBSet.B@tok () Term)
; Constructor
(declare-fun FStar.RBSet.L (Term) Term)
; Projector
(declare-fun FStar.RBSet.L_@a (Term) Term)
; Constructor
(declare-fun FStar.RBSet.N (Term Term) Term)
; Projector
(declare-fun FStar.RBSet.N_@_0 (Term) Term)
; Projector
(declare-fun FStar.RBSet.N_@a (Term) Term)
; Constructor
(declare-fun FStar.RBSet.R () Term)
; data constructor proxy: FStar.RBSet.R
(declare-fun FStar.RBSet.R@tok () Term)
; Constructor
(declare-fun FStar.RBSet.color () Term)
; Constructor
(declare-fun FStar.RBSet.t (Term) Term)
; token
(declare-fun FStar.RBSet.t@tok () Term)
(declare-fun FStar.RBSet.uu___is_N (Term Term) Term)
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
(declare-fun Tm_refine_238f7f43a537472ff9d619c4f3953b78 (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple4 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 172)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple4
    (FStar.Pervasives.Native.Mktuple4_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@2 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@3 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_c __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_d __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_2 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_3 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_4 __@x0)))))
; Discriminator definition
(define-fun is-FStar.RBSet.B ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 130) (= __@x0 FStar.RBSet.B)))
; Discriminator definition
(define-fun is-FStar.RBSet.L ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 174) (= __@x0 (FStar.RBSet.L (FStar.RBSet.L_@a __@x0)))))
; Discriminator definition
(define-fun is-FStar.RBSet.N ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 179)
  (= __@x0 (FStar.RBSet.N (FStar.RBSet.N_@a __@x0) (FStar.RBSet.N_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.RBSet.R ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 128) (= __@x0 FStar.RBSet.R)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
; Assumption: FStar.Pervasives.Native.tuple4__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x4 (Tm_type @u0))
        (HasType @x5 (Tm_type @u1))
        (HasType @x6 (Tm_type @u2))
        (HasType @x7 (Tm_type @u3))
        (Valid (Prims.hasEq @u0 @x4))
        (Valid (Prims.hasEq @u1 @x5))
        (Valid (Prims.hasEq @u2 @x6))
        (Valid (Prims.hasEq @u3 @x7)))
       (Valid
        (Prims.hasEq
         (U_max (U_max (U_max @u0 @u3) @u2) @u1)
         (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))))
      :pattern
       ((Prims.hasEq
         (U_max (U_max (U_max @u0 @u3) @u2) @u1)
         (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)))
      :qid assumption_FStar.Pervasives.Native.tuple4__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.tuple4__uu___haseq))
  :named assumption_FStar.Pervasives.Native.tuple4__uu___haseq))
; Assumption: FStar.RBSet.color__uu___haseq
;;; Fact-ids: Name FStar.RBSet.color__uu___haseq; Namespace FStar.RBSet
(assert
 (! (Valid (Prims.hasEq U_zero FStar.RBSet.color)) :named assumption_FStar.RBSet.color__uu___haseq))
; Assumption: FStar.RBSet.t__uu___haseq
;;; Fact-ids: Name FStar.RBSet.t__uu___haseq; Namespace FStar.RBSet
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (Valid (Prims.hasEq U_zero @x0)))
     (Valid (Prims.hasEq U_zero (FStar.RBSet.t @x0))))
    :pattern ((Prims.hasEq U_zero (FStar.RBSet.t @x0)))
    :qid assumption_FStar.RBSet.t__uu___haseq))
  :named assumption_FStar.RBSet.t__uu___haseq))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     172
     (Term_constr_id
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple4))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple4))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (= 165 (Term_constr_id (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)))
    :pattern ((FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple4))
  :named constructor_distinct_FStar.Pervasives.Native.tuple4))
; Constructor distinct
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! (= 130 (Term_constr_id FStar.RBSet.B)) :named constructor_distinct_FStar.RBSet.B))
; Constructor distinct
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(27,4-27,5); use=FStar.RBSet.fst(27,4-27,5)
  (forall ((@x0 Term))
   (! (= 174 (Term_constr_id (FStar.RBSet.L @x0)))
    :pattern ((FStar.RBSet.L @x0))
    :qid constructor_distinct_FStar.RBSet.L))
  :named constructor_distinct_FStar.RBSet.L))
; Constructor distinct
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 179 (Term_constr_id (FStar.RBSet.N @x0 @x1)))
    :pattern ((FStar.RBSet.N @x0 @x1))
    :qid constructor_distinct_FStar.RBSet.N))
  :named constructor_distinct_FStar.RBSet.N))
; Constructor distinct
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! (= 128 (Term_constr_id FStar.RBSet.R)) :named constructor_distinct_FStar.RBSet.R))
; Constructor distinct
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! (= 122 (Term_constr_id FStar.RBSet.color)) :named constructor_distinct_FStar.RBSet.color))
; Constructor distinct
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(26,5-26,6); use=FStar.RBSet.fst(26,5-26,6)
  (forall ((@x0 Term))
   (! (= 167 (Term_constr_id (FStar.RBSet.t @x0)))
    :pattern ((FStar.RBSet.t @x0))
    :qid constructor_distinct_FStar.RBSet.t))
  :named constructor_distinct_FStar.RBSet.t))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Fuel)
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
     (@x14 Term)
     (@x15 Term)
     (@x16 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
      (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x13 @x14 @x15 @x16))
     (and
      (HasTypeFuel @u0 @x13 (Tm_type @u1))
      (HasTypeFuel @u0 @x14 (Tm_type @u2))
      (HasTypeFuel @u0 @x15 (Tm_type @u3))
      (HasTypeFuel @u0 @x16 (Tm_type @u4))
      (HasTypeFuel @u0 @x9 @x13)
      (HasTypeFuel @u0 @x10 @x14)
      (HasTypeFuel @u0 @x11 @x15)
      (HasTypeFuel @u0 @x12 @x16)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
       (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x13 @x14 @x15 @x16)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple4))
  :named data_elim_FStar.Pervasives.Native.Mktuple4))
; data constructor typing elim
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(27,4-27,5); use=FStar.RBSet.fst(27,4-27,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.RBSet.L @x1) (FStar.RBSet.t @x2))
     (HasTypeFuel @u0 @x2 (Tm_type U_zero)))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.RBSet.L @x1) (FStar.RBSet.t @x2)))
    :qid data_elim_FStar.RBSet.L))
  :named data_elim_FStar.RBSet.L))
; data constructor typing elim
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.RBSet.N @x1 @x2) (FStar.RBSet.t @x3))
     (and
      (HasTypeFuel @u0 @x3 (Tm_type U_zero))
      (HasTypeFuel
       @u0
       @x2
       (FStar.Pervasives.Native.tuple4
        U_zero
        U_zero
        U_zero
        U_zero
        FStar.RBSet.color
        (FStar.RBSet.t @x3)
        @x3
        (FStar.RBSet.t @x3)))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.RBSet.N @x1 @x2) (FStar.RBSet.t @x3)))
    :qid data_elim_FStar.RBSet.N))
  :named data_elim_FStar.RBSet.N))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Fuel)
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
     (@x12 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x6 (Tm_type @u2))
      (HasTypeFuel @u0 @x7 (Tm_type @u3))
      (HasTypeFuel @u0 @x8 (Tm_type @u4))
      (HasTypeFuel @u0 @x9 @x5)
      (HasTypeFuel @u0 @x10 @x6)
      (HasTypeFuel @u0 @x11 @x7)
      (HasTypeFuel @u0 @x12 @x8))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
      (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
       (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple4@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple4@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(24,19-24,20); use=FStar.RBSet.fst(24,19-24,20)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.RBSet.B FStar.RBSet.color)
    :pattern ((HasTypeFuel @u0 FStar.RBSet.B FStar.RBSet.color))
    :qid data_typing_intro_FStar.RBSet.B@tok))
  :named data_typing_intro_FStar.RBSet.B@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(27,4-27,5); use=FStar.RBSet.fst(27,4-27,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_type U_zero))
     (HasTypeFuel @u0 (FStar.RBSet.L @x1) (FStar.RBSet.t @x1)))
    :pattern ((HasTypeFuel @u0 (FStar.RBSet.L @x1) (FStar.RBSet.t @x1)))
    :qid data_typing_intro_FStar.RBSet.L@tok))
  :named data_typing_intro_FStar.RBSet.L@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      (HasTypeFuel
       @u0
       @x2
       (FStar.Pervasives.Native.tuple4
        U_zero
        U_zero
        U_zero
        U_zero
        FStar.RBSet.color
        (FStar.RBSet.t @x1)
        @x1
        (FStar.RBSet.t @x1))))
     (HasTypeFuel @u0 (FStar.RBSet.N @x1 @x2) (FStar.RBSet.t @x1)))
    :pattern ((HasTypeFuel @u0 (FStar.RBSet.N @x1 @x2) (FStar.RBSet.t @x1)))
    :qid data_typing_intro_FStar.RBSet.N@tok))
  :named data_typing_intro_FStar.RBSet.N@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(24,15-24,16); use=FStar.RBSet.fst(24,15-24,16)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.RBSet.R FStar.RBSet.color)
    :pattern ((HasTypeFuel @u0 FStar.RBSet.R FStar.RBSet.color))
    :qid data_typing_intro_FStar.RBSet.R@tok))
  :named data_typing_intro_FStar.RBSet.R@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.RBSet.uu___is_N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.RBSet.uu___is_N @x0 @x1) (BoxBool (is-FStar.RBSet.N @x1)))
    :pattern ((FStar.RBSet.uu___is_N @x0 @x1))
    :qid disc_equation_FStar.RBSet.N))
  :named disc_equation_FStar.RBSet.N))
; equality for proxy
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! (= FStar.RBSet.B@tok FStar.RBSet.B) :named equality_tok_FStar.RBSet.B@tok))
; equality for proxy
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! (= FStar.RBSet.R@tok FStar.RBSet.R) :named equality_tok_FStar.RBSet.R@tok))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (= 166 (Term_constr_id (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3)))
    :pattern ((FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3))
    :qid fresh_token_FStar.Pervasives.Native.tuple4@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple4@tok))
; fresh token
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! (= 168 (Term_constr_id FStar.RBSet.t@tok)) :named fresh_token_FStar.RBSet.t@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple4 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9))
     (and
      (is-FStar.Pervasives.Native.Mktuple4 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple4_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple4_@1 @x1))
      (= @u4 (FStar.Pervasives.Native.Mktuple4_@2 @x1))
      (= @u5 (FStar.Pervasives.Native.Mktuple4_@3 @x1))
      (= @x6 (FStar.Pervasives.Native.Mktuple4_@_a @x1))
      (= @x7 (FStar.Pervasives.Native.Mktuple4_@_b @x1))
      (= @x8 (FStar.Pervasives.Native.Mktuple4_@_c @x1))
      (= @x9 (FStar.Pervasives.Native.Mktuple4_@_d @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple4 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple4))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple4))
; inversion axiom
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(24,5-24,10); use=FStar.RBSet.fst(24,5-24,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.RBSet.color)
     (or (is-FStar.RBSet.R @x1) (is-FStar.RBSet.B @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.RBSet.color))
    :qid fuel_guarded_inversion_FStar.RBSet.color))
  :named fuel_guarded_inversion_FStar.RBSet.color))
; inversion axiom
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(26,5-26,6); use=FStar.RBSet.fst(26,5-26,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.RBSet.t @x2))
     (or
      (and (is-FStar.RBSet.L @x1) (= @x2 (FStar.RBSet.L_@a @x1)))
      (and (is-FStar.RBSet.N @x1) (= @x2 (FStar.RBSet.N_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.RBSet.t @x2)))
    :qid fuel_guarded_inversion_FStar.RBSet.t))
  :named fuel_guarded_inversion_FStar.RBSet.t))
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
; haseq for Tm_refine_238f7f43a537472ff9d619c4f3953b78
;;; Fact-ids: Name FStar.RBSet.__proj__N__item___0; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.RBSet.t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0))))
    :qid haseqTm_refine_238f7f43a537472ff9d619c4f3953b78))
  :named haseqTm_refine_238f7f43a537472ff9d619c4f3953b78))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3))
     :pattern ((FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok))
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@x4 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok.1))
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5))
     :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok.2))
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall
     ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (IsTotFun
      (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6))
     :pattern
      ((ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok.3))
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term))
    (! (implies
      (and
       (HasType @x4 (Tm_type @u0))
       (HasType @x5 (Tm_type @u1))
       (HasType @x6 (Tm_type @u2))
       (HasType @x7 (Tm_type @u3)))
      (HasType
       (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
       (Tm_type (U_max (U_max (U_max @u0 @u3) @u2) @u1))))
     :pattern ((FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok.4)))
  :named kinding_FStar.Pervasives.Native.tuple4@tok))
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! (HasType FStar.RBSet.color (Tm_type U_zero)) :named kinding_FStar.RBSet.color@tok))
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! (and
   (IsTotFun FStar.RBSet.t@tok)
   ;; def=FStar.RBSet.fst(26,5-26,6); use=FStar.RBSet.fst(26,5-26,6)
   (forall ((@x0 Term))
    (! (implies (HasType @x0 (Tm_type U_zero)) (HasType (FStar.RBSet.t @x0) (Tm_type U_zero)))
     :pattern ((FStar.RBSet.t @x0))
     :qid kinding_FStar.RBSet.t@tok)))
  :named kinding_FStar.RBSet.t@tok))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@0
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @u0)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@1
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @u1)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@2
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @u2)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@3
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @u3)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_1
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x8)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_2
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x9)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_3
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x10)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_4
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x11)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_4))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_4))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_a
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x4)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_b
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x5)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_c
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x6)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_c))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_c))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_d
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x7)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_d))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_d))
; Projection inverse
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(27,4-27,5); use=FStar.RBSet.fst(27,4-27,5)
  (forall ((@x0 Term))
   (! (= (FStar.RBSet.L_@a (FStar.RBSet.L @x0)) @x0)
    :pattern ((FStar.RBSet.L @x0))
    :qid projection_inverse_FStar.RBSet.L_@a))
  :named projection_inverse_FStar.RBSet.L_@a))
; Projection inverse
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.RBSet.N_@_0 (FStar.RBSet.N @x0 @x1)) @x1)
    :pattern ((FStar.RBSet.N @x0 @x1))
    :qid projection_inverse_FStar.RBSet.N_@_0))
  :named projection_inverse_FStar.RBSet.N_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.RBSet.N_@a (FStar.RBSet.N @x0 @x1)) @x0)
    :pattern ((FStar.RBSet.N @x0 @x1))
    :qid projection_inverse_FStar.RBSet.N_@a))
  :named projection_inverse_FStar.RBSet.N_@a))
; refinement_interpretation
;;; Fact-ids: Name FStar.RBSet.__proj__N__item___0; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBSet.t @x2))
      ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
      (BoxBool_proj_0 (FStar.RBSet.uu___is_N @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x2)))
    :qid refinement_interpretation_Tm_refine_238f7f43a537472ff9d619c4f3953b78))
  :named refinement_interpretation_Tm_refine_238f7f43a537472ff9d619c4f3953b78))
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
;;; Fact-ids: Name FStar.RBSet.__proj__N__item___0; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_238f7f43a537472ff9d619c4f3953b78))
  :named refinement_kinding_Tm_refine_238f7f43a537472ff9d619c4f3953b78))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Fuel)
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
     (@x14 Term)
     (@x15 Term)
     (@x16 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
      (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x13 @x14 @x15 @x16))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x10
        (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x11
        (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x12
        (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
       (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x13 @x14 @x15 @x16)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple4))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple4))
; subterm ordering
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.RBSet.N @x1 @x2) (FStar.RBSet.t @x3))
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 (FStar.RBSet.N @x1 @x2))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.RBSet.N @x1 @x2) (FStar.RBSet.t @x3)))
    :qid subterm_ordering_FStar.RBSet.N))
  :named subterm_ordering_FStar.RBSet.N))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6)
      @x7)
     (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6)
       @x7))
    :pattern ((FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :qid token_correspondence_FStar.Pervasives.Native.tuple4@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple4@tok))
; name-token correspondence
;;; Fact-ids: Name FStar.RBSet.t; Namespace FStar.RBSet; Name FStar.RBSet.L; Namespace FStar.RBSet; Name FStar.RBSet.N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(26,5-26,6); use=FStar.RBSet.fst(26,5-26,6)
  (forall ((@x0 Term))
   (! (= (ApplyTT FStar.RBSet.t@tok @x0) (FStar.RBSet.t @x0))
    :pattern ((ApplyTT FStar.RBSet.t@tok @x0))
    :pattern ((FStar.RBSet.t @x0))
    :qid token_correspondence_FStar.RBSet.t@tok))
  :named token_correspondence_FStar.RBSet.t@tok))
; free var typing
;;; Fact-ids: Name FStar.RBSet.uu___is_N; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (FStar.RBSet.t @x0)))
     (HasType (FStar.RBSet.uu___is_N @x0 @x1) Prims.bool))
    :pattern ((FStar.RBSet.uu___is_N @x0 @x1))
    :qid typing_FStar.RBSet.uu___is_N))
  :named typing_FStar.RBSet.uu___is_N))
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
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! (HasType FStar.RBSet.B@tok FStar.RBSet.color) :named typing_tok_FStar.RBSet.B@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.RBSet.color; Namespace FStar.RBSet; Name FStar.RBSet.R; Namespace FStar.RBSet; Name FStar.RBSet.B; Namespace FStar.RBSet
(assert
 (! (HasType FStar.RBSet.R@tok FStar.RBSet.color) :named typing_tok_FStar.RBSet.R@tok))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0) (projectee: _: FStar.RBSet.t a {N? _}).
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
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0))
       ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
       (not
        ;; def=FStar.RBSet.fst(28,4-28,5); use=FStar.RBSet.fst(28,4-28,5)
        (BoxBool_proj_0 (FStar.RBSet.uu___is_N @x0 @x1))))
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

; QUERY ID: (FStar.RBSet.__proj__N__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall ('a: Type0) (s: FStar.RBSet.t 'a {N? s}).
;   (* - Could not prove post-condition *) ~(N? s) ==> Prims.l_False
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
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0))
       ;; def=FStar.RBSet.fst(45,15-45,16); use=FStar.RBSet.fst(46,8-46,9)
       (not
        ;; def=FStar.RBSet.fst(45,15-45,16); use=FStar.RBSet.fst(46,8-46,9)
        (BoxBool_proj_0 (FStar.RBSet.uu___is_N @x0 @x1))))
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

; QUERY ID: (FStar.RBSet.blackroot, 1)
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
(declare-fun FStar.RBSet.balance (Term Term Term Term Term) Term)
(declare-fun FStar.RBSet.uu___is_L (Term Term) Term)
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
;;; Fact-ids: Name FStar.RBSet.uu___is_L; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(27,4-27,5); use=FStar.RBSet.fst(27,4-27,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.RBSet.uu___is_L @x0 @x1) (BoxBool (is-FStar.RBSet.L @x1)))
    :pattern ((FStar.RBSet.uu___is_L @x0 @x1))
    :qid disc_equation_FStar.RBSet.L))
  :named disc_equation_FStar.RBSet.L))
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
; Equation for FStar.RBSet.balance
;;; Fact-ids: Name FStar.RBSet.balance; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(36,4-36,11); use=FStar.RBSet.fst(36,4-36,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.RBSet.balance @x0 @x1 @x2 @x3 @x4)
     (let
       ((@lb5
         (FStar.Pervasives.Native.Mktuple4
          U_zero
          U_zero
          U_zero
          U_zero
          FStar.RBSet.color
          (FStar.RBSet.t @x0)
          @x0
          (FStar.RBSet.t @x0)
          @x1
          @x2
          @x3
          @x4)))
      (ite
       (and
        (is-FStar.RBSet.B (FStar.Pervasives.Native.Mktuple4_@_1 @lb5))
        (is-FStar.RBSet.N (FStar.Pervasives.Native.Mktuple4_@_2 @lb5))
        (is-FStar.RBSet.R
         (FStar.Pervasives.Native.Mktuple4_@_1
          (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_2 @lb5))))
        (is-FStar.RBSet.N
         (FStar.Pervasives.Native.Mktuple4_@_2
          (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_2 @lb5))))
        (is-FStar.RBSet.R
         (FStar.Pervasives.Native.Mktuple4_@_1
          (FStar.RBSet.N_@_0
           (FStar.Pervasives.Native.Mktuple4_@_2
            (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_2 @lb5)))))))
       (FStar.RBSet.N
        @x0
        (FStar.Pervasives.Native.Mktuple4
         U_zero
         U_zero
         U_zero
         U_zero
         FStar.RBSet.color
         (FStar.RBSet.t @x0)
         @x0
         (FStar.RBSet.t @x0)
         FStar.RBSet.R@tok
         (FStar.RBSet.N
          @x0
          (FStar.Pervasives.Native.Mktuple4
           U_zero
           U_zero
           U_zero
           U_zero
           FStar.RBSet.color
           (FStar.RBSet.t @x0)
           @x0
           (FStar.RBSet.t @x0)
           FStar.RBSet.B@tok
           (FStar.Pervasives.Native.Mktuple4_@_2
            (FStar.RBSet.N_@_0
             (FStar.Pervasives.Native.Mktuple4_@_2
              (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_2 @lb5)))))
           (FStar.Pervasives.Native.Mktuple4_@_3
            (FStar.RBSet.N_@_0
             (FStar.Pervasives.Native.Mktuple4_@_2
              (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_2 @lb5)))))
           (FStar.Pervasives.Native.Mktuple4_@_4
            (FStar.RBSet.N_@_0
             (FStar.Pervasives.Native.Mktuple4_@_2
              (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_2 @lb5)))))))
         (FStar.Pervasives.Native.Mktuple4_@_3
          (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_2 @lb5)))
         (FStar.RBSet.N
          @x0
          (FStar.Pervasives.Native.Mktuple4
           U_zero
           U_zero
           U_zero
           U_zero
           FStar.RBSet.color
           (FStar.RBSet.t @x0)
           @x0
           (FStar.RBSet.t @x0)
           FStar.RBSet.B@tok
           (FStar.Pervasives.Native.Mktuple4_@_4
            (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_2 @lb5)))
           (FStar.Pervasives.Native.Mktuple4_@_3 @lb5)
           (FStar.Pervasives.Native.Mktuple4_@_4 @lb5)))))
       (ite
        (and
         (is-FStar.RBSet.B (FStar.Pervasives.Native.Mktuple4_@_1 @lb5))
         (is-FStar.RBSet.N (FStar.Pervasives.Native.Mktuple4_@_4 @lb5))
         (is-FStar.RBSet.R
          (FStar.Pervasives.Native.Mktuple4_@_1
           (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_4 @lb5))))
         (is-FStar.RBSet.N
          (FStar.Pervasives.Native.Mktuple4_@_2
           (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_4 @lb5))))
         (is-FStar.RBSet.R
          (FStar.Pervasives.Native.Mktuple4_@_1
           (FStar.RBSet.N_@_0
            (FStar.Pervasives.Native.Mktuple4_@_2
             (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_4 @lb5)))))))
        (FStar.RBSet.N
         @x0
         (FStar.Pervasives.Native.Mktuple4
          U_zero
          U_zero
          U_zero
          U_zero
          FStar.RBSet.color
          (FStar.RBSet.t @x0)
          @x0
          (FStar.RBSet.t @x0)
          FStar.RBSet.R@tok
          (FStar.RBSet.N
           @x0
           (FStar.Pervasives.Native.Mktuple4
            U_zero
            U_zero
            U_zero
            U_zero
            FStar.RBSet.color
            (FStar.RBSet.t @x0)
            @x0
            (FStar.RBSet.t @x0)
            FStar.RBSet.B@tok
            (FStar.Pervasives.Native.Mktuple4_@_2 @lb5)
            (FStar.Pervasives.Native.Mktuple4_@_3 @lb5)
            (FStar.Pervasives.Native.Mktuple4_@_2
             (FStar.RBSet.N_@_0
              (FStar.Pervasives.Native.Mktuple4_@_2
               (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_4 @lb5)))))))
          (FStar.Pervasives.Native.Mktuple4_@_3
           (FStar.RBSet.N_@_0
            (FStar.Pervasives.Native.Mktuple4_@_2
             (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_4 @lb5)))))
          (FStar.RBSet.N
           @x0
           (FStar.Pervasives.Native.Mktuple4
            U_zero
            U_zero
            U_zero
            U_zero
            FStar.RBSet.color
            (FStar.RBSet.t @x0)
            @x0
            (FStar.RBSet.t @x0)
            FStar.RBSet.B@tok
            (FStar.Pervasives.Native.Mktuple4_@_4
             (FStar.RBSet.N_@_0
              (FStar.Pervasives.Native.Mktuple4_@_2
               (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_4 @lb5)))))
            (FStar.Pervasives.Native.Mktuple4_@_3
             (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_4 @lb5)))
            (FStar.Pervasives.Native.Mktuple4_@_4
             (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_4 @lb5)))))))
        (ite
         (and
          (is-FStar.RBSet.B (FStar.Pervasives.Native.Mktuple4_@_1 @lb5))
          (is-FStar.RBSet.N (FStar.Pervasives.Native.Mktuple4_@_2 @lb5))
          (is-FStar.RBSet.R
           (FStar.Pervasives.Native.Mktuple4_@_1
            (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_2 @lb5))))
          (is-FStar.RBSet.N
           (FStar.Pervasives.Native.Mktuple4_@_4
            (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_2 @lb5))))
          (is-FStar.RBSet.R
           (FStar.Pervasives.Native.Mktuple4_@_1
            (FStar.RBSet.N_@_0
             (FStar.Pervasives.Native.Mktuple4_@_4
              (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_2 @lb5)))))))
         (FStar.RBSet.N
          @x0
          (FStar.Pervasives.Native.Mktuple4
           U_zero
           U_zero
           U_zero
           U_zero
           FStar.RBSet.color
           (FStar.RBSet.t @x0)
           @x0
           (FStar.RBSet.t @x0)
           FStar.RBSet.R@tok
           (FStar.RBSet.N
            @x0
            (FStar.Pervasives.Native.Mktuple4
             U_zero
             U_zero
             U_zero
             U_zero
             FStar.RBSet.color
             (FStar.RBSet.t @x0)
             @x0
             (FStar.RBSet.t @x0)
             FStar.RBSet.B@tok
             (FStar.Pervasives.Native.Mktuple4_@_2
              (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_2 @lb5)))
             (FStar.Pervasives.Native.Mktuple4_@_3
              (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_2 @lb5)))
             (FStar.Pervasives.Native.Mktuple4_@_2
              (FStar.RBSet.N_@_0
               (FStar.Pervasives.Native.Mktuple4_@_4
                (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_2 @lb5)))))))
           (FStar.Pervasives.Native.Mktuple4_@_3
            (FStar.RBSet.N_@_0
             (FStar.Pervasives.Native.Mktuple4_@_4
              (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_2 @lb5)))))
           (FStar.RBSet.N
            @x0
            (FStar.Pervasives.Native.Mktuple4
             U_zero
             U_zero
             U_zero
             U_zero
             FStar.RBSet.color
             (FStar.RBSet.t @x0)
             @x0
             (FStar.RBSet.t @x0)
             FStar.RBSet.B@tok
             (FStar.Pervasives.Native.Mktuple4_@_4
              (FStar.RBSet.N_@_0
               (FStar.Pervasives.Native.Mktuple4_@_4
                (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_2 @lb5)))))
             (FStar.Pervasives.Native.Mktuple4_@_3 @lb5)
             (FStar.Pervasives.Native.Mktuple4_@_4 @lb5)))))
         (ite
          (and
           (is-FStar.RBSet.B (FStar.Pervasives.Native.Mktuple4_@_1 @lb5))
           (is-FStar.RBSet.N (FStar.Pervasives.Native.Mktuple4_@_4 @lb5))
           (is-FStar.RBSet.R
            (FStar.Pervasives.Native.Mktuple4_@_1
             (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_4 @lb5))))
           (is-FStar.RBSet.N
            (FStar.Pervasives.Native.Mktuple4_@_4
             (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_4 @lb5))))
           (is-FStar.RBSet.R
            (FStar.Pervasives.Native.Mktuple4_@_1
             (FStar.RBSet.N_@_0
              (FStar.Pervasives.Native.Mktuple4_@_4
               (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_4 @lb5)))))))
          (FStar.RBSet.N
           @x0
           (FStar.Pervasives.Native.Mktuple4
            U_zero
            U_zero
            U_zero
            U_zero
            FStar.RBSet.color
            (FStar.RBSet.t @x0)
            @x0
            (FStar.RBSet.t @x0)
            FStar.RBSet.R@tok
            (FStar.RBSet.N
             @x0
             (FStar.Pervasives.Native.Mktuple4
              U_zero
              U_zero
              U_zero
              U_zero
              FStar.RBSet.color
              (FStar.RBSet.t @x0)
              @x0
              (FStar.RBSet.t @x0)
              FStar.RBSet.B@tok
              (FStar.Pervasives.Native.Mktuple4_@_2 @lb5)
              (FStar.Pervasives.Native.Mktuple4_@_3 @lb5)
              (FStar.Pervasives.Native.Mktuple4_@_2
               (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_4 @lb5)))))
            (FStar.Pervasives.Native.Mktuple4_@_3
             (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_4 @lb5)))
            (FStar.RBSet.N
             @x0
             (FStar.Pervasives.Native.Mktuple4
              U_zero
              U_zero
              U_zero
              U_zero
              FStar.RBSet.color
              (FStar.RBSet.t @x0)
              @x0
              (FStar.RBSet.t @x0)
              FStar.RBSet.B@tok
              (FStar.Pervasives.Native.Mktuple4_@_2
               (FStar.RBSet.N_@_0
                (FStar.Pervasives.Native.Mktuple4_@_4
                 (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_4 @lb5)))))
              (FStar.Pervasives.Native.Mktuple4_@_3
               (FStar.RBSet.N_@_0
                (FStar.Pervasives.Native.Mktuple4_@_4
                 (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_4 @lb5)))))
              (FStar.Pervasives.Native.Mktuple4_@_4
               (FStar.RBSet.N_@_0
                (FStar.Pervasives.Native.Mktuple4_@_4
                 (FStar.RBSet.N_@_0 (FStar.Pervasives.Native.Mktuple4_@_4 @lb5)))))))))
          (FStar.RBSet.N
           @x0
           (FStar.Pervasives.Native.Mktuple4
            U_zero
            U_zero
            U_zero
            U_zero
            FStar.RBSet.color
            (FStar.RBSet.t @x0)
            @x0
            (FStar.RBSet.t @x0)
            (FStar.Pervasives.Native.Mktuple4_@_1 @lb5)
            (FStar.Pervasives.Native.Mktuple4_@_2 @lb5)
            (FStar.Pervasives.Native.Mktuple4_@_3 @lb5)
            (FStar.Pervasives.Native.Mktuple4_@_4 @lb5)))))))))
    :pattern ((FStar.RBSet.balance @x0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.RBSet.balance))
  :named equation_FStar.RBSet.balance))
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
;;; Fact-ids: Name FStar.RBSet.balance; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(36,4-36,11); use=FStar.RBSet.fst(36,4-36,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 FStar.RBSet.color)
      (HasType @x2 (FStar.RBSet.t @x0))
      (HasType @x3 @x0)
      (HasType @x4 (FStar.RBSet.t @x0)))
     (HasType (FStar.RBSet.balance @x0 @x1 @x2 @x3 @x4) (FStar.RBSet.t @x0)))
    :pattern ((FStar.RBSet.balance @x0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.RBSet.balance))
  :named typing_FStar.RBSet.balance))
; free var typing
;;; Fact-ids: Name FStar.RBSet.uu___is_L; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(27,4-27,5); use=FStar.RBSet.fst(27,4-27,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (FStar.RBSet.t @x0)))
     (HasType (FStar.RBSet.uu___is_L @x0 @x1) Prims.bool))
    :pattern ((FStar.RBSet.uu___is_L @x0 @x1))
    :qid typing_FStar.RBSet.uu___is_L))
  :named typing_FStar.RBSet.uu___is_L))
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
(declare-fun Tm_refine_77a3976c0969798d5fd292c01d107925 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(50,16-56,12); use=FStar.RBSet.fst(50,16-56,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_77a3976c0969798d5fd292c01d107925 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_77a3976c0969798d5fd292c01d107925 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_77a3976c0969798d5fd292c01d107925))
  :named refinement_kinding_Tm_refine_77a3976c0969798d5fd292c01d107925))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(50,16-56,12); use=FStar.RBSet.fst(50,16-56,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_77a3976c0969798d5fd292c01d107925 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBSet.t @x2))
      ;; def=FStar.RBSet.fst(51,4-56,12); use=FStar.RBSet.fst(51,4-56,12)
      ;; def=FStar.RBSet.fst(51,4-56,12); use=FStar.RBSet.fst(51,4-56,12)
      (Valid
       ;; def=FStar.RBSet.fst(51,4-56,12); use=FStar.RBSet.fst(51,4-56,12)
       (Prims.precedes U_zero U_zero (FStar.RBSet.t @x2) (FStar.RBSet.t @x2) @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_77a3976c0969798d5fd292c01d107925 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_77a3976c0969798d5fd292c01d107925))
  :named refinement_interpretation_Tm_refine_77a3976c0969798d5fd292c01d107925))
; haseq for Tm_refine_77a3976c0969798d5fd292c01d107925
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(50,16-56,12); use=FStar.RBSet.fst(50,16-56,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_77a3976c0969798d5fd292c01d107925 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.RBSet.t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_77a3976c0969798d5fd292c01d107925 @x0 @x1))))
    :qid haseqTm_refine_77a3976c0969798d5fd292c01d107925))
  :named haseqTm_refine_77a3976c0969798d5fd292c01d107925))

; s: t 'a {s << s} -> r: t 'a {N? r}
(declare-fun Tm_arrow_db7ed6c7be7267e6695863dcb064b056 (Term Term) Term)
; kinding_Tm_arrow_db7ed6c7be7267e6695863dcb064b056
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(50,16-56,12); use=FStar.RBSet.fst(50,16-56,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_db7ed6c7be7267e6695863dcb064b056 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_db7ed6c7be7267e6695863dcb064b056 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_db7ed6c7be7267e6695863dcb064b056))
  :named kinding_Tm_arrow_db7ed6c7be7267e6695863dcb064b056))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(50,16-56,12); use=FStar.RBSet.fst(50,16-56,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_db7ed6c7be7267e6695863dcb064b056 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_db7ed6c7be7267e6695863dcb064b056 @x2 @x3)))
    :qid FStar.RBSet_pre_typing_Tm_arrow_db7ed6c7be7267e6695863dcb064b056))
  :named FStar.RBSet_pre_typing_Tm_arrow_db7ed6c7be7267e6695863dcb064b056))
; interpretation_Tm_arrow_db7ed6c7be7267e6695863dcb064b056
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(50,16-56,12); use=FStar.RBSet.fst(50,16-56,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_db7ed6c7be7267e6695863dcb064b056 @x1 @x2))
     (and
      ;; def=FStar.RBSet.fst(50,16-56,12); use=FStar.RBSet.fst(50,16-56,12)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_77a3976c0969798d5fd292c01d107925 @x1 @x2))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x1)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.RBSet_interpretation_Tm_arrow_db7ed6c7be7267e6695863dcb064b056.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_db7ed6c7be7267e6695863dcb064b056 @x1 @x2)))
    :qid FStar.RBSet_interpretation_Tm_arrow_db7ed6c7be7267e6695863dcb064b056))
  :named FStar.RBSet_interpretation_Tm_arrow_db7ed6c7be7267e6695863dcb064b056))










; Encoding query formula : forall ('a: Type0)
;   (_: FStar.Class.Ord.Raw.ord 'a)
;   (x: 'a)
;   (s: FStar.RBSet.t 'a)
;   (s: FStar.RBSet.t 'a)
;   (add': (s: FStar.RBSet.t 'a {s << s} -> r: FStar.RBSet.t 'a {N? r})).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (r: FStar.RBSet.t 'a {N? r})).
;     (forall (x: r: FStar.RBSet.t 'a {N? r}). {:pattern Prims.guard_free (k x)} k x) ==>
;     (~(L? s) /\ ~(N? s) ==> Prims.l_False) /\
;     (s == FStar.RBSet.L ==> N? (FStar.RBSet.N (FStar.RBSet.R, FStar.RBSet.L, x, FStar.RBSet.L))) /\
;     (~(L? s) ==>
;       (forall (b: FStar.RBSet.color) (b: FStar.RBSet.t 'a) (b: 'a) (b: FStar.RBSet.t 'a).
;           s == FStar.RBSet.N (b, b, b, b) ==>
;           (forall (k: Prims.pure_post (r: FStar.RBSet.t 'a {N? r})).
;               (forall (x: r: FStar.RBSet.t 'a {N? r}). {:pattern Prims.guard_free (k x)} k x) ==>
;               (x <? b == true ==>
;                 b << s /\
;                 (forall (any_result: FStar.RBSet.t 'a).
;                     b == any_result ==>
;                     (forall (any_result: r: FStar.RBSet.t 'a {N? r}).
;                         add' b == any_result ==>
;                         (forall (return_val: r: FStar.RBSet.t 'a {N? r}).
;                             return_val == add' b ==>
;                             add' b == return_val ==>
;                             (forall (any_result: FStar.RBSet.t 'a).
;                                 FStar.RBSet.balance b (add' b) b b == any_result ==>
;                                 N? (FStar.RBSet.balance b (add' b) b b)))))) /\
;               (~(x <? b = true) ==>
;                 (forall (b: Prims.bool).
;                     x <? b == b ==>
;                     (forall (k: Prims.pure_post (r: FStar.RBSet.t 'a {N? r})).
;                         (forall (x: r: FStar.RBSet.t 'a {N? r}). {:pattern Prims.guard_free (k x)}
;                             k x) ==>
;                         (x >? b == true ==>
;                           b << s /\
;                           (forall (any_result: FStar.RBSet.t 'a).
;                               b == any_result ==>
;                               (forall (any_result: r: FStar.RBSet.t 'a {N? r}).
;                                   add' b == any_result ==>
;                                   (forall (return_val: r: FStar.RBSet.t 'a {N? r}).
;                                       return_val == add' b ==>
;                                       add' b == return_val ==>
;                                       (forall (any_result: FStar.RBSet.t 'a).
;                                           FStar.RBSet.balance b b b (add' b) == any_result ==>
;                                           N? (FStar.RBSet.balance b b b (add' b))))))) /\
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
       (HasType @x2 @x0)
       (HasType @x3 (FStar.RBSet.t @x0))
       (HasType @x4 (FStar.RBSet.t @x0))
       (HasType @x5 (Tm_arrow_db7ed6c7be7267e6695863dcb064b056 @x0 @x4)))
      ;; def=FStar.RBSet.fst(49,45-58,20); use=FStar.RBSet.fst(49,45-58,20)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(51,4-56,12)
          (forall ((@x7 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(51,4-56,12)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(51,4-56,12)
             (ApplyTT @x6 @x7))
            :pattern ((ApplyTT @x6 @x7))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(51,4-56,12)
         (and
          (implies
           ;; def=FStar.RBSet.fst(50,16-50,17); use=FStar.RBSet.fst(51,10-51,11)
           (and
            ;; def=FStar.RBSet.fst(50,16-50,17); use=FStar.RBSet.fst(51,10-51,11)
            (not
             ;; def=FStar.RBSet.fst(50,16-50,17); use=FStar.RBSet.fst(51,10-51,11)
             (BoxBool_proj_0 (FStar.RBSet.uu___is_L @x0 @x4)))
            ;; def=FStar.RBSet.fst(50,16-50,17); use=FStar.RBSet.fst(51,10-51,11)
            (not
             ;; def=FStar.RBSet.fst(50,16-50,17); use=FStar.RBSet.fst(51,10-51,11)
             (BoxBool_proj_0 (FStar.RBSet.uu___is_N @x0 @x4))))
           label_1)
          (implies
           ;; def=FStar.RBSet.fst(50,16-52,7); use=FStar.RBSet.fst(51,10-52,7)
           (= @x4 (FStar.RBSet.L @x0))
           ;; def=FStar.RBSet.fst(50,35-50,39); use=FStar.RBSet.fst(52,11-52,25)
           (or
            label_2
            ;; def=FStar.RBSet.fst(50,35-50,39); use=FStar.RBSet.fst(52,11-52,25)
            (BoxBool_proj_0
             (FStar.RBSet.uu___is_N
              @x0
              (FStar.RBSet.N
               @x0
               (FStar.Pervasives.Native.Mktuple4
                U_zero
                U_zero
                U_zero
                U_zero
                FStar.RBSet.color
                (FStar.RBSet.t @x0)
                @x0
                (FStar.RBSet.t @x0)
                FStar.RBSet.R@tok
                (FStar.RBSet.L @x0)
                @x2
                (FStar.RBSet.L @x0)))))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(51,4-56,12)
           (not
            ;; def=FStar.RBSet.fst(50,16-50,17); use=FStar.RBSet.fst(51,10-51,11)
            (BoxBool_proj_0 (FStar.RBSet.uu___is_L @x0 @x4)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(51,4-56,12)
           (forall ((@x7 Term))
            (! (implies
              (HasType @x7 FStar.RBSet.color)
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(51,4-56,12)
              (forall ((@x8 Term))
               (! (implies
                 (HasType @x8 (FStar.RBSet.t @x0))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(51,4-56,12)
                 (forall ((@x9 Term))
                  (! (implies
                    (HasType @x9 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(51,4-56,12)
                    (forall ((@x10 Term))
                     (! (implies
                       (and
                        (HasType @x10 (FStar.RBSet.t @x0))
                        ;; def=FStar.RBSet.fst(50,16-53,20); use=FStar.RBSet.fst(51,10-53,20)
                        (=
                         @x4
                         (FStar.RBSet.N
                          @x0
                          (FStar.Pervasives.Native.Mktuple4
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBSet.color
                           (FStar.RBSet.t @x0)
                           @x0
                           (FStar.RBSet.t @x0)
                           @x7
                           @x8
                           @x9
                           @x10))))
                       ;; def=FStar.RBSet.fst(49,45-58,20); use=FStar.RBSet.fst(49,45-58,20)
                       (forall ((@x11 Term))
                        (! (implies
                          (and
                           (HasType
                            @x11
                            (Prims.pure_post U_zero (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0)))
                           ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(51,4-56,12)
                           (forall ((@x12 Term))
                            (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(51,4-56,12)
                             (Valid
                              ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(51,4-56,12)
                              (ApplyTT @x11 @x12))
                             :pattern ((ApplyTT @x11 @x12))
                             :qid @query.8)))
                          ;; def=Prims.fst(355,2-355,39); use=FStar.RBSet.fst(51,4-56,12)
                          (and
                           (implies
                            ;; def=FStar.RBSet.fst(54,9-54,15); use=FStar.RBSet.fst(54,9-54,15)
                            (=
                             (FStar.Class.Ord.Raw.op_Less_Question U_zero @x0 @x1 @x2 @x9)
                             (BoxBool true))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(51,4-56,12)
                            (and
                             ;; def=FStar.RBSet.fst(51,4-56,12); use=FStar.RBSet.fst(54,37-54,38)
                             (or
                              label_3
                              ;; def=FStar.RBSet.fst(51,4-56,12); use=FStar.RBSet.fst(54,37-54,38)
                              (Valid
                               ;; def=FStar.RBSet.fst(51,4-56,12); use=FStar.RBSet.fst(54,37-54,38)
                               (Prims.precedes
                                U_zero
                                U_zero
                                (FStar.RBSet.t @x0)
                                (FStar.RBSet.t @x0)
                                @x8
                                @x4)))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(51,4-56,12)
                             (forall ((@x12 Term))
                              (! (implies
                                (and
                                 (HasType @x12 (FStar.RBSet.t @x0))
                                 ;; def=FStar.RBSet.fst(50,16-53,13); use=FStar.RBSet.fst(51,4-56,12)
                                 (= @x8 @x12))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(51,4-56,12)
                                (forall ((@x13 Term))
                                 (! (implies
                                   (and
                                    (HasType @x13 (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0))
                                    ;; def=FStar.RBSet.fst(50,26-54,39); use=FStar.RBSet.fst(51,4-56,12)
                                    (= (ApplyTT @x5 @x8) @x13))
                                   ;; def=Prims.fst(322,2-322,58); use=FStar.RBSet.fst(51,4-56,12)
                                   (forall ((@x14 Term))
                                    (! (implies
                                      (and
                                       (HasType
                                        @x14
                                        (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0))
                                       ;; def=Prims.fst(322,26-322,41); use=FStar.RBSet.fst(51,4-56,12)
                                       (= @x14 (ApplyTT @x5 @x8))
                                       ;; def=FStar.RBSet.fst(36,14-54,39); use=FStar.RBSet.fst(51,4-56,12)
                                       (= (ApplyTT @x5 @x8) @x14))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(51,4-56,12)
                                      (forall ((@x15 Term))
                                       (! (implies
                                         (and
                                          (HasType @x15 (FStar.RBSet.t @x0))
                                          ;; def=FStar.RBSet.fst(50,26-54,43); use=FStar.RBSet.fst(51,4-56,12)
                                          (=
                                           (FStar.RBSet.balance @x0 @x7 (ApplyTT @x5 @x8) @x9 @x10)
                                           @x15))
                                         ;; def=FStar.RBSet.fst(50,35-50,39); use=FStar.RBSet.fst(54,21-54,43)
                                         (or
                                          label_4
                                          ;; def=FStar.RBSet.fst(50,35-50,39); use=FStar.RBSet.fst(54,21-54,43)
                                          (BoxBool_proj_0
                                           (FStar.RBSet.uu___is_N
                                            @x0
                                            (FStar.RBSet.balance @x0 @x7 (ApplyTT @x5 @x8) @x9 @x10)))))
                                        :qid @query.12)))
                                     :qid @query.11)))
                                  :qid @query.10)))
                               :qid @query.9))))
                           (implies
                            ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(51,4-56,12)
                            (not
                             ;; def=FStar.RBSet.fst(54,9-54,15); use=FStar.RBSet.fst(54,9-54,15)
                             (=
                              (FStar.Class.Ord.Raw.op_Less_Question U_zero @x0 @x1 @x2 @x9)
                              (BoxBool true)))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(51,4-56,12)
                            (forall ((@x12 Term))
                             (! (implies
                               (and
                                (HasType @x12 Prims.bool)
                                ;; def=FStar.RBSet.fst(54,9-56,12); use=FStar.RBSet.fst(54,9-56,12)
                                (=
                                 (FStar.Class.Ord.Raw.op_Less_Question U_zero @x0 @x1 @x2 @x9)
                                 @x12))
                               ;; def=FStar.RBSet.fst(49,45-58,20); use=FStar.RBSet.fst(49,45-58,20)
                               (forall ((@x13 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x13
                                    (Prims.pure_post
                                     U_zero
                                     (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0)))
                                   ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(51,4-56,12)
                                   (forall ((@x14 Term))
                                    (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(51,4-56,12)
                                     (Valid
                                      ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(51,4-56,12)
                                      (ApplyTT @x13 @x14))
                                     :pattern ((ApplyTT @x13 @x14))
                                     :qid @query.15)))
                                  ;; def=Prims.fst(355,2-355,39); use=FStar.RBSet.fst(51,4-56,12)
                                  (and
                                   (implies
                                    ;; def=FStar.RBSet.fst(55,14-55,20); use=FStar.RBSet.fst(55,14-55,20)
                                    (=
                                     (FStar.Class.Ord.Raw.op_Greater_Question U_zero @x0 @x1 @x2 @x9)
                                     (BoxBool true))
                                    ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(51,4-56,12)
                                    (and
                                     ;; def=FStar.RBSet.fst(51,4-56,12); use=FStar.RBSet.fst(55,46-55,47)
                                     (or
                                      label_5
                                      ;; def=FStar.RBSet.fst(51,4-56,12); use=FStar.RBSet.fst(55,46-55,47)
                                      (Valid
                                       ;; def=FStar.RBSet.fst(51,4-56,12); use=FStar.RBSet.fst(55,46-55,47)
                                       (Prims.precedes
                                        U_zero
                                        U_zero
                                        (FStar.RBSet.t @x0)
                                        (FStar.RBSet.t @x0)
                                        @x10
                                        @x4)))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(51,4-56,12)
                                     (forall ((@x14 Term))
                                      (! (implies
                                        (and
                                         (HasType @x14 (FStar.RBSet.t @x0))
                                         ;; def=FStar.RBSet.fst(50,16-53,19); use=FStar.RBSet.fst(51,4-56,12)
                                         (= @x10 @x14))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(51,4-56,12)
                                        (forall ((@x15 Term))
                                         (! (implies
                                           (and
                                            (HasType
                                             @x15
                                             (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0))
                                            ;; def=FStar.RBSet.fst(50,26-55,48); use=FStar.RBSet.fst(51,4-56,12)
                                            (= (ApplyTT @x5 @x10) @x15))
                                           ;; def=Prims.fst(322,2-322,58); use=FStar.RBSet.fst(51,4-56,12)
                                           (forall ((@x16 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x16
                                                (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0))
                                               ;; def=Prims.fst(322,26-322,41); use=FStar.RBSet.fst(51,4-56,12)
                                               (= @x16 (ApplyTT @x5 @x10))
                                               ;; def=FStar.RBSet.fst(36,18-55,48); use=FStar.RBSet.fst(51,4-56,12)
                                               (= (ApplyTT @x5 @x10) @x16))
                                              ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(51,4-56,12)
                                              (forall ((@x17 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x17 (FStar.RBSet.t @x0))
                                                  ;; def=FStar.RBSet.fst(50,26-55,48); use=FStar.RBSet.fst(51,4-56,12)
                                                  (=
                                                   (FStar.RBSet.balance
                                                    @x0
                                                    @x7
                                                    @x8
                                                    @x9
                                                    (ApplyTT @x5 @x10))
                                                   @x17))
                                                 ;; def=FStar.RBSet.fst(50,35-50,39); use=FStar.RBSet.fst(55,26-55,48)
                                                 (or
                                                  label_6
                                                  ;; def=FStar.RBSet.fst(50,35-50,39); use=FStar.RBSet.fst(55,26-55,48)
                                                  (BoxBool_proj_0
                                                   (FStar.RBSet.uu___is_N
                                                    @x0
                                                    (FStar.RBSet.balance
                                                     @x0
                                                     @x7
                                                     @x8
                                                     @x9
                                                     (ApplyTT @x5 @x10))))))
                                                :qid @query.19)))
                                             :qid @query.18)))
                                          :qid @query.17)))
                                       :qid @query.16))))
                                   (implies
                                    ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(51,4-56,12)
                                    (not
                                     ;; def=FStar.RBSet.fst(55,14-55,20); use=FStar.RBSet.fst(55,14-55,20)
                                     (=
                                      (FStar.Class.Ord.Raw.op_Greater_Question
                                       U_zero
                                       @x0
                                       @x1
                                       @x2
                                       @x9)
                                      (BoxBool true)))
                                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(51,4-56,12)
                                    (forall ((@x14 Term))
                                     (! (implies
                                       (and
                                        (HasType @x14 Prims.bool)
                                        ;; def=FStar.RBSet.fst(55,14-56,12); use=FStar.RBSet.fst(55,14-56,12)
                                        (=
                                         (FStar.Class.Ord.Raw.op_Greater_Question
                                          U_zero
                                          @x0
                                          @x1
                                          @x2
                                          @x9)
                                         @x14))
                                       ;; def=FStar.RBSet.fst(50,35-50,39); use=FStar.RBSet.fst(56,11-56,12)
                                       (or
                                        label_7
                                        ;; def=FStar.RBSet.fst(50,35-50,39); use=FStar.RBSet.fst(56,11-56,12)
                                        (BoxBool_proj_0 (FStar.RBSet.uu___is_N @x0 @x4))))
                                      :qid @query.20)))))
                                 :qid @query.14)))
                              :qid @query.13)))))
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

; QUERY ID: (FStar.RBSet.add, 1)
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
       (HasType @x2 @x0)
       (HasType @x3 (FStar.RBSet.t @x0))
       (HasType @x4 (FStar.RBSet.t @x0))
       (HasType @x5 (Tm_arrow_db7ed6c7be7267e6695863dcb064b056 @x0 @x4)))
      ;; def=FStar.RBSet.fst(49,45-58,20); use=FStar.RBSet.fst(49,45-58,20)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(51,4-56,12)
          (forall ((@x7 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(51,4-56,12)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(51,4-56,12)
             (ApplyTT @x6 @x7))
            :pattern ((ApplyTT @x6 @x7))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(51,4-56,12)
         (and
          (implies
           ;; def=FStar.RBSet.fst(50,16-50,17); use=FStar.RBSet.fst(51,10-51,11)
           (and
            ;; def=FStar.RBSet.fst(50,16-50,17); use=FStar.RBSet.fst(51,10-51,11)
            (not
             ;; def=FStar.RBSet.fst(50,16-50,17); use=FStar.RBSet.fst(51,10-51,11)
             (BoxBool_proj_0 (FStar.RBSet.uu___is_L @x0 @x4)))
            ;; def=FStar.RBSet.fst(50,16-50,17); use=FStar.RBSet.fst(51,10-51,11)
            (not
             ;; def=FStar.RBSet.fst(50,16-50,17); use=FStar.RBSet.fst(51,10-51,11)
             (BoxBool_proj_0 (FStar.RBSet.uu___is_N @x0 @x4))))
           label_1)
          (implies
           ;; def=FStar.RBSet.fst(50,16-52,7); use=FStar.RBSet.fst(51,10-52,7)
           (= @x4 (FStar.RBSet.L @x0))
           ;; def=FStar.RBSet.fst(50,35-50,39); use=FStar.RBSet.fst(52,11-52,25)
           (or
            label_2
            ;; def=FStar.RBSet.fst(50,35-50,39); use=FStar.RBSet.fst(52,11-52,25)
            (BoxBool_proj_0
             (FStar.RBSet.uu___is_N
              @x0
              (FStar.RBSet.N
               @x0
               (FStar.Pervasives.Native.Mktuple4
                U_zero
                U_zero
                U_zero
                U_zero
                FStar.RBSet.color
                (FStar.RBSet.t @x0)
                @x0
                (FStar.RBSet.t @x0)
                FStar.RBSet.R@tok
                (FStar.RBSet.L @x0)
                @x2
                (FStar.RBSet.L @x0)))))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(51,4-56,12)
           (not
            ;; def=FStar.RBSet.fst(50,16-50,17); use=FStar.RBSet.fst(51,10-51,11)
            (BoxBool_proj_0 (FStar.RBSet.uu___is_L @x0 @x4)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(51,4-56,12)
           (forall ((@x7 Term))
            (! (implies
              (HasType @x7 FStar.RBSet.color)
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(51,4-56,12)
              (forall ((@x8 Term))
               (! (implies
                 (HasType @x8 (FStar.RBSet.t @x0))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(51,4-56,12)
                 (forall ((@x9 Term))
                  (! (implies
                    (HasType @x9 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(51,4-56,12)
                    (forall ((@x10 Term))
                     (! (implies
                       (and
                        (HasType @x10 (FStar.RBSet.t @x0))
                        ;; def=FStar.RBSet.fst(50,16-53,20); use=FStar.RBSet.fst(51,10-53,20)
                        (=
                         @x4
                         (FStar.RBSet.N
                          @x0
                          (FStar.Pervasives.Native.Mktuple4
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBSet.color
                           (FStar.RBSet.t @x0)
                           @x0
                           (FStar.RBSet.t @x0)
                           @x7
                           @x8
                           @x9
                           @x10))))
                       ;; def=FStar.RBSet.fst(49,45-58,20); use=FStar.RBSet.fst(49,45-58,20)
                       (forall ((@x11 Term))
                        (! (implies
                          (and
                           (HasType
                            @x11
                            (Prims.pure_post U_zero (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0)))
                           ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(51,4-56,12)
                           (forall ((@x12 Term))
                            (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(51,4-56,12)
                             (Valid
                              ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(51,4-56,12)
                              (ApplyTT @x11 @x12))
                             :pattern ((ApplyTT @x11 @x12))
                             :qid @query.8)))
                          ;; def=Prims.fst(355,2-355,39); use=FStar.RBSet.fst(51,4-56,12)
                          (and
                           (implies
                            ;; def=FStar.RBSet.fst(54,9-54,15); use=FStar.RBSet.fst(54,9-54,15)
                            (=
                             (FStar.Class.Ord.Raw.op_Less_Question U_zero @x0 @x1 @x2 @x9)
                             (BoxBool true))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(51,4-56,12)
                            (and
                             ;; def=FStar.RBSet.fst(51,4-56,12); use=FStar.RBSet.fst(54,37-54,38)
                             (or
                              label_3
                              ;; def=FStar.RBSet.fst(51,4-56,12); use=FStar.RBSet.fst(54,37-54,38)
                              (Valid
                               ;; def=FStar.RBSet.fst(51,4-56,12); use=FStar.RBSet.fst(54,37-54,38)
                               (Prims.precedes
                                U_zero
                                U_zero
                                (FStar.RBSet.t @x0)
                                (FStar.RBSet.t @x0)
                                @x8
                                @x4)))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(51,4-56,12)
                             (forall ((@x12 Term))
                              (! (implies
                                (and
                                 (HasType @x12 (FStar.RBSet.t @x0))
                                 ;; def=FStar.RBSet.fst(50,16-53,13); use=FStar.RBSet.fst(51,4-56,12)
                                 (= @x8 @x12))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(51,4-56,12)
                                (forall ((@x13 Term))
                                 (! (implies
                                   (and
                                    (HasType @x13 (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0))
                                    ;; def=FStar.RBSet.fst(50,26-54,39); use=FStar.RBSet.fst(51,4-56,12)
                                    (= (ApplyTT @x5 @x8) @x13))
                                   ;; def=Prims.fst(322,2-322,58); use=FStar.RBSet.fst(51,4-56,12)
                                   (forall ((@x14 Term))
                                    (! (implies
                                      (and
                                       (HasType
                                        @x14
                                        (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0))
                                       ;; def=Prims.fst(322,26-322,41); use=FStar.RBSet.fst(51,4-56,12)
                                       (= @x14 (ApplyTT @x5 @x8))
                                       ;; def=FStar.RBSet.fst(36,14-54,39); use=FStar.RBSet.fst(51,4-56,12)
                                       (= (ApplyTT @x5 @x8) @x14))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(51,4-56,12)
                                      (forall ((@x15 Term))
                                       (! (implies
                                         (and
                                          (HasType @x15 (FStar.RBSet.t @x0))
                                          ;; def=FStar.RBSet.fst(50,26-54,43); use=FStar.RBSet.fst(51,4-56,12)
                                          (=
                                           (FStar.RBSet.balance @x0 @x7 (ApplyTT @x5 @x8) @x9 @x10)
                                           @x15))
                                         ;; def=FStar.RBSet.fst(50,35-50,39); use=FStar.RBSet.fst(54,21-54,43)
                                         (or
                                          label_4
                                          ;; def=FStar.RBSet.fst(50,35-50,39); use=FStar.RBSet.fst(54,21-54,43)
                                          (BoxBool_proj_0
                                           (FStar.RBSet.uu___is_N
                                            @x0
                                            (FStar.RBSet.balance @x0 @x7 (ApplyTT @x5 @x8) @x9 @x10)))))
                                        :qid @query.12)))
                                     :qid @query.11)))
                                  :qid @query.10)))
                               :qid @query.9))))
                           (implies
                            ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(51,4-56,12)
                            (not
                             ;; def=FStar.RBSet.fst(54,9-54,15); use=FStar.RBSet.fst(54,9-54,15)
                             (=
                              (FStar.Class.Ord.Raw.op_Less_Question U_zero @x0 @x1 @x2 @x9)
                              (BoxBool true)))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(51,4-56,12)
                            (forall ((@x12 Term))
                             (! (implies
                               (and
                                (HasType @x12 Prims.bool)
                                ;; def=FStar.RBSet.fst(54,9-56,12); use=FStar.RBSet.fst(54,9-56,12)
                                (=
                                 (FStar.Class.Ord.Raw.op_Less_Question U_zero @x0 @x1 @x2 @x9)
                                 @x12))
                               ;; def=FStar.RBSet.fst(49,45-58,20); use=FStar.RBSet.fst(49,45-58,20)
                               (forall ((@x13 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x13
                                    (Prims.pure_post
                                     U_zero
                                     (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0)))
                                   ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(51,4-56,12)
                                   (forall ((@x14 Term))
                                    (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(51,4-56,12)
                                     (Valid
                                      ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(51,4-56,12)
                                      (ApplyTT @x13 @x14))
                                     :pattern ((ApplyTT @x13 @x14))
                                     :qid @query.15)))
                                  ;; def=Prims.fst(355,2-355,39); use=FStar.RBSet.fst(51,4-56,12)
                                  (and
                                   (implies
                                    ;; def=FStar.RBSet.fst(55,14-55,20); use=FStar.RBSet.fst(55,14-55,20)
                                    (=
                                     (FStar.Class.Ord.Raw.op_Greater_Question U_zero @x0 @x1 @x2 @x9)
                                     (BoxBool true))
                                    ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(51,4-56,12)
                                    (and
                                     ;; def=FStar.RBSet.fst(51,4-56,12); use=FStar.RBSet.fst(55,46-55,47)
                                     (or
                                      label_5
                                      ;; def=FStar.RBSet.fst(51,4-56,12); use=FStar.RBSet.fst(55,46-55,47)
                                      (Valid
                                       ;; def=FStar.RBSet.fst(51,4-56,12); use=FStar.RBSet.fst(55,46-55,47)
                                       (Prims.precedes
                                        U_zero
                                        U_zero
                                        (FStar.RBSet.t @x0)
                                        (FStar.RBSet.t @x0)
                                        @x10
                                        @x4)))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(51,4-56,12)
                                     (forall ((@x14 Term))
                                      (! (implies
                                        (and
                                         (HasType @x14 (FStar.RBSet.t @x0))
                                         ;; def=FStar.RBSet.fst(50,16-53,19); use=FStar.RBSet.fst(51,4-56,12)
                                         (= @x10 @x14))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(51,4-56,12)
                                        (forall ((@x15 Term))
                                         (! (implies
                                           (and
                                            (HasType
                                             @x15
                                             (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0))
                                            ;; def=FStar.RBSet.fst(50,26-55,48); use=FStar.RBSet.fst(51,4-56,12)
                                            (= (ApplyTT @x5 @x10) @x15))
                                           ;; def=Prims.fst(322,2-322,58); use=FStar.RBSet.fst(51,4-56,12)
                                           (forall ((@x16 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x16
                                                (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0))
                                               ;; def=Prims.fst(322,26-322,41); use=FStar.RBSet.fst(51,4-56,12)
                                               (= @x16 (ApplyTT @x5 @x10))
                                               ;; def=FStar.RBSet.fst(36,18-55,48); use=FStar.RBSet.fst(51,4-56,12)
                                               (= (ApplyTT @x5 @x10) @x16))
                                              ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(51,4-56,12)
                                              (forall ((@x17 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x17 (FStar.RBSet.t @x0))
                                                  ;; def=FStar.RBSet.fst(50,26-55,48); use=FStar.RBSet.fst(51,4-56,12)
                                                  (=
                                                   (FStar.RBSet.balance
                                                    @x0
                                                    @x7
                                                    @x8
                                                    @x9
                                                    (ApplyTT @x5 @x10))
                                                   @x17))
                                                 ;; def=FStar.RBSet.fst(50,35-50,39); use=FStar.RBSet.fst(55,26-55,48)
                                                 (or
                                                  label_6
                                                  ;; def=FStar.RBSet.fst(50,35-50,39); use=FStar.RBSet.fst(55,26-55,48)
                                                  (BoxBool_proj_0
                                                   (FStar.RBSet.uu___is_N
                                                    @x0
                                                    (FStar.RBSet.balance
                                                     @x0
                                                     @x7
                                                     @x8
                                                     @x9
                                                     (ApplyTT @x5 @x10))))))
                                                :qid @query.19)))
                                             :qid @query.18)))
                                          :qid @query.17)))
                                       :qid @query.16))))
                                   (implies
                                    ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(51,4-56,12)
                                    (not
                                     ;; def=FStar.RBSet.fst(55,14-55,20); use=FStar.RBSet.fst(55,14-55,20)
                                     (=
                                      (FStar.Class.Ord.Raw.op_Greater_Question
                                       U_zero
                                       @x0
                                       @x1
                                       @x2
                                       @x9)
                                      (BoxBool true)))
                                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(51,4-56,12)
                                    (forall ((@x14 Term))
                                     (! (implies
                                       (and
                                        (HasType @x14 Prims.bool)
                                        ;; def=FStar.RBSet.fst(55,14-56,12); use=FStar.RBSet.fst(55,14-56,12)
                                        (=
                                         (FStar.Class.Ord.Raw.op_Greater_Question
                                          U_zero
                                          @x0
                                          @x1
                                          @x2
                                          @x9)
                                         @x14))
                                       ;; def=FStar.RBSet.fst(50,35-50,39); use=FStar.RBSet.fst(56,11-56,12)
                                       (or
                                        label_7
                                        ;; def=FStar.RBSet.fst(50,35-50,39); use=FStar.RBSet.fst(56,11-56,12)
                                        (BoxBool_proj_0 (FStar.RBSet.uu___is_N @x0 @x4))))
                                      :qid @query.20)))))
                                 :qid @query.14)))
                              :qid @query.13)))))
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

; QUERY ID: (FStar.RBSet.add, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.RBSet.add (Term Term Term Term) Term)
; _: a -> Prims.bool
(declare-fun Tm_arrow_84543425b818e2d10a976186b8e8c250 (Term) Term)
; Inner let rec
(declare-fun inner_let_rec_FStar.RBSet_222 () Term)
; interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: Name FStar.List.Tot.Base.list_refb; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,41-575,20); use=FStar.List.Tot.Base.fst(575,8-575,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1))
     (and
      ;; def=FStar.List.Tot.Base.fst(570,41-575,20); use=FStar.List.Tot.Base.fst(575,8-575,20)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; Equation for FStar.RBSet.add
;;; Fact-ids: Name FStar.RBSet.add; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(49,4-49,7); use=FStar.RBSet.fst(49,4-49,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.RBSet.add @x0 @x1 @x2 @x3) inner_let_rec_FStar.RBSet_222)
    :pattern ((FStar.RBSet.add @x0 @x1 @x2 @x3))
    :qid equation_FStar.RBSet.add))
  :named equation_FStar.RBSet.add))
; kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: Name FStar.List.Tot.Base.list_refb; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(570,41-575,20); use=FStar.List.Tot.Base.fst(575,8-575,20)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; free var typing
;;; Fact-ids: Name FStar.RBSet.add; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(49,4-49,7); use=FStar.RBSet.fst(49,4-49,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x2 @x0)
      (HasType @x3 (FStar.RBSet.t @x0)))
     (HasType (FStar.RBSet.add @x0 @x1 @x2 @x3) (FStar.RBSet.t @x0)))
    :pattern ((FStar.RBSet.add @x0 @x1 @x2 @x3))
    :qid typing_FStar.RBSet.add))
  :named typing_FStar.RBSet.add))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_77a3976c0969798d5fd292c01d107925 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(61,19-65,60); use=FStar.RBSet.fst(61,19-65,60)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_77a3976c0969798d5fd292c01d107925 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_77a3976c0969798d5fd292c01d107925 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_77a3976c0969798d5fd292c01d107925))
  :named refinement_kinding_Tm_refine_77a3976c0969798d5fd292c01d107925))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(61,19-65,60); use=FStar.RBSet.fst(61,19-65,60)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_77a3976c0969798d5fd292c01d107925 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBSet.t @x2))
      ;; def=FStar.RBSet.fst(62,4-65,60); use=FStar.RBSet.fst(62,4-65,60)
      ;; def=FStar.RBSet.fst(62,4-65,60); use=FStar.RBSet.fst(62,4-65,60)
      (Valid
       ;; def=FStar.RBSet.fst(62,4-65,60); use=FStar.RBSet.fst(62,4-65,60)
       (Prims.precedes U_zero U_zero (FStar.RBSet.t @x2) (FStar.RBSet.t @x2) @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_77a3976c0969798d5fd292c01d107925 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_77a3976c0969798d5fd292c01d107925))
  :named refinement_interpretation_Tm_refine_77a3976c0969798d5fd292c01d107925))
; haseq for Tm_refine_77a3976c0969798d5fd292c01d107925
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(61,19-65,60); use=FStar.RBSet.fst(61,19-65,60)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_77a3976c0969798d5fd292c01d107925 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.RBSet.t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_77a3976c0969798d5fd292c01d107925 @x0 @x1))))
    :qid haseqTm_refine_77a3976c0969798d5fd292c01d107925))
  :named haseqTm_refine_77a3976c0969798d5fd292c01d107925))
; acc: t 'a -> s: t 'a {s << s} -> Tot (t 'a)
(declare-fun Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d (Term Term) Term)
; kinding_Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(61,19-65,60); use=FStar.RBSet.fst(61,19-65,60)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d))
  :named kinding_Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(61,19-65,60); use=FStar.RBSet.fst(61,19-65,60)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d @x2 @x3)))
    :qid FStar.RBSet_pre_typing_Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d))
  :named FStar.RBSet_pre_typing_Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d))
; interpretation_Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(61,19-65,60); use=FStar.RBSet.fst(61,19-65,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d @x1 @x2))
     (and
      ;; def=FStar.RBSet.fst(61,19-65,60); use=FStar.RBSet.fst(61,19-65,60)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.RBSet.t @x1))
          (HasType @x4 (Tm_refine_77a3976c0969798d5fd292c01d107925 @x1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) (FStar.RBSet.t @x1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.RBSet_interpretation_Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d.1))
      (IsTotFun @x0)
      ;; def=FStar.RBSet.fst(61,19-65,60); use=FStar.RBSet.fst(61,19-65,60)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (FStar.RBSet.t @x1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.RBSet_interpretation_Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d @x1 @x2)))
    :qid FStar.RBSet_interpretation_Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d))
  :named FStar.RBSet_interpretation_Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d))
; Encoding query formula : forall ('a: Type0)
;   (_: FStar.Class.Ord.Raw.ord 'a)
;   (predicate: (_: 'a -> Prims.bool))
;   (set: FStar.RBSet.t 'a)
;   (acc: FStar.RBSet.t 'a)
;   (s: FStar.RBSet.t 'a)
;   (aux: (acc: FStar.RBSet.t 'a -> s: FStar.RBSet.t 'a {s << s} -> Prims.Tot (FStar.RBSet.t 'a))).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (FStar.RBSet.t 'a)).
;     (forall (x: FStar.RBSet.t 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;     (~(L? s) /\ ~(N? s) ==> Prims.l_False) /\
;     (~(L? s) ==>
;       (forall (b: FStar.RBSet.color) (b: FStar.RBSet.t 'a) (b: 'a) (b: FStar.RBSet.t 'a).
;           s == FStar.RBSet.N (b, b, b, b) ==>
;           (forall (k: Prims.pure_post (FStar.RBSet.t 'a)).
;               (forall (x: FStar.RBSet.t 'a). {:pattern Prims.guard_free (k x)}
;                   ((match predicate b with
;                       | true -> FStar.RBSet.add b acc
;                       | _ -> acc) ==
;                     x ==>
;                     b << s /\
;                     (forall (any_result: FStar.RBSet.t 'a).
;                         b == any_result ==>
;                         (forall (any_result: FStar.RBSet.t 'a).
;                             aux (match predicate b with
;                                 | true -> FStar.RBSet.add b acc
;                                 | _ -> acc)
;                               b ==
;                             any_result ==>
;                             b << s))) ==>
;                   k x) ==>
;               (predicate b == true ==> (forall (any_result: FStar.RBSet.t 'a). k any_result)) /\
;               (~(predicate b = true) ==>
;                 (forall (b: Prims.bool).
;                     predicate b == b ==> (forall (any_result: FStar.RBSet.t 'a). k any_result))))))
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
       (HasType @x2 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
       (HasType @x3 (FStar.RBSet.t @x0))
       (HasType @x4 (FStar.RBSet.t @x0))
       (HasType @x5 (FStar.RBSet.t @x0))
       (HasType @x6 (Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d @x0 @x5)))
      ;; def=FStar.RBSet.fst(60,67-66,23); use=FStar.RBSet.fst(60,67-66,23)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero (FStar.RBSet.t @x0)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(62,4-65,60)
          (forall ((@x8 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(62,4-65,60)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(62,4-65,60)
             (ApplyTT @x7 @x8))
            :pattern ((ApplyTT @x7 @x8))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(62,4-65,60)
         (and
          (implies
           ;; def=FStar.RBSet.fst(61,19-61,20); use=FStar.RBSet.fst(62,10-62,11)
           (and
            ;; def=FStar.RBSet.fst(61,19-61,20); use=FStar.RBSet.fst(62,10-62,11)
            (not
             ;; def=FStar.RBSet.fst(61,19-61,20); use=FStar.RBSet.fst(62,10-62,11)
             (BoxBool_proj_0 (FStar.RBSet.uu___is_L @x0 @x5)))
            ;; def=FStar.RBSet.fst(61,19-61,20); use=FStar.RBSet.fst(62,10-62,11)
            (not
             ;; def=FStar.RBSet.fst(61,19-61,20); use=FStar.RBSet.fst(62,10-62,11)
             (BoxBool_proj_0 (FStar.RBSet.uu___is_N @x0 @x5))))
           label_1)
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(62,4-65,60)
           (not
            ;; def=FStar.RBSet.fst(61,19-61,20); use=FStar.RBSet.fst(62,10-62,11)
            (BoxBool_proj_0 (FStar.RBSet.uu___is_L @x0 @x5)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(62,4-65,60)
           (forall ((@x8 Term))
            (! (implies
              (HasType @x8 FStar.RBSet.color)
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(62,4-65,60)
              (forall ((@x9 Term))
               (! (implies
                 (HasType @x9 (FStar.RBSet.t @x0))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(62,4-65,60)
                 (forall ((@x10 Term))
                  (! (implies
                    (HasType @x10 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(62,4-65,60)
                    (forall ((@x11 Term))
                     (! (implies
                       (and
                        (HasType @x11 (FStar.RBSet.t @x0))
                        ;; def=FStar.RBSet.fst(61,19-64,20); use=FStar.RBSet.fst(62,10-64,20)
                        (=
                         @x5
                         (FStar.RBSet.N
                          @x0
                          (FStar.Pervasives.Native.Mktuple4
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBSet.color
                           (FStar.RBSet.t @x0)
                           @x0
                           (FStar.RBSet.t @x0)
                           @x8
                           @x9
                           @x10
                           @x11))))
                       ;; def=Prims.fst(368,4-368,99); use=FStar.RBSet.fst(62,4-65,60)
                       (forall ((@x12 Term))
                        (! (implies
                          (and
                           (HasType @x12 (Prims.pure_post U_zero (FStar.RBSet.t @x0)))
                           ;; def=Prims.fst(368,4-368,99); use=FStar.RBSet.fst(62,4-65,60)
                           (forall ((@x13 Term))
                            (! (implies
                              (implies
                               ;; def=FStar.RBSet.fst(61,15-65,55); use=FStar.RBSet.fst(62,4-65,60)
                               (=
                                (let ((@lb14 (ApplyTT @x2 @x10)))
                                 (ite
                                  (= @lb14 (BoxBool true))
                                  (FStar.RBSet.add @x0 @x1 @x10 @x4)
                                  @x4))
                                @x13)
                               ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(62,4-65,60)
                               (and
                                ;; def=FStar.RBSet.fst(62,4-65,60); use=FStar.RBSet.fst(65,56-65,57)
                                (or
                                 label_2
                                 ;; def=FStar.RBSet.fst(62,4-65,60); use=FStar.RBSet.fst(65,56-65,57)
                                 (Valid
                                  ;; def=FStar.RBSet.fst(62,4-65,60); use=FStar.RBSet.fst(65,56-65,57)
                                  (Prims.precedes
                                   U_zero
                                   U_zero
                                   (FStar.RBSet.t @x0)
                                   (FStar.RBSet.t @x0)
                                   @x9
                                   @x5)))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(62,4-65,60)
                                (forall ((@x14 Term))
                                 (! (implies
                                   (and
                                    (HasType @x14 (FStar.RBSet.t @x0))
                                    ;; def=FStar.RBSet.fst(61,19-64,13); use=FStar.RBSet.fst(62,4-65,60)
                                    (= @x9 @x14))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(62,4-65,60)
                                   (forall ((@x15 Term))
                                    (! (implies
                                      (and
                                       (HasType @x15 (FStar.RBSet.t @x0))
                                       ;; def=FStar.RBSet.fst(61,15-65,58); use=FStar.RBSet.fst(62,4-65,60)
                                       (=
                                        (ApplyTT
                                         (ApplyTT
                                          @x6
                                          (let ((@lb16 (ApplyTT @x2 @x10)))
                                           (ite
                                            (= @lb16 (BoxBool true))
                                            (FStar.RBSet.add @x0 @x1 @x10 @x4)
                                            @x4)))
                                         @x9)
                                        @x15))
                                      ;; def=FStar.RBSet.fst(62,4-65,60); use=FStar.RBSet.fst(65,59-65,60)
                                      (or
                                       label_3
                                       ;; def=FStar.RBSet.fst(62,4-65,60); use=FStar.RBSet.fst(65,59-65,60)
                                       (Valid
                                        ;; def=FStar.RBSet.fst(62,4-65,60); use=FStar.RBSet.fst(65,59-65,60)
                                        (Prims.precedes
                                         U_zero
                                         U_zero
                                         (FStar.RBSet.t @x0)
                                         (FStar.RBSet.t @x0)
                                         @x11
                                         @x5))))
                                     :qid @query.10)))
                                  :qid @query.9))))
                              ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(62,4-65,60)
                              (Valid
                               ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(62,4-65,60)
                               (ApplyTT @x12 @x13)))
                             :weight 0
                             :pattern ((ApplyTT @x12 @x13))
                             :qid @query.8)))
                          ;; def=Prims.fst(355,2-355,39); use=FStar.RBSet.fst(62,4-65,60)
                          (and
                           (implies
                            ;; def=FStar.RBSet.fst(65,19-65,30); use=FStar.RBSet.fst(65,19-65,30)
                            (= (ApplyTT @x2 @x10) (BoxBool true))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(62,4-65,60)
                            (forall ((@x13 Term))
                             (! (implies
                               (HasType @x13 (FStar.RBSet.t @x0))
                               ;; def=Prims.fst(419,90-419,102); use=FStar.RBSet.fst(62,4-65,60)
                               (Valid
                                ;; def=Prims.fst(419,90-419,102); use=FStar.RBSet.fst(62,4-65,60)
                                (ApplyTT @x12 @x13)))
                              :qid @query.11)))
                           (implies
                            ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(62,4-65,60)
                            (not
                             ;; def=FStar.RBSet.fst(65,19-65,30); use=FStar.RBSet.fst(65,19-65,30)
                             (= (ApplyTT @x2 @x10) (BoxBool true)))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(62,4-65,60)
                            (forall ((@x13 Term))
                             (! (implies
                               (and
                                (HasType @x13 Prims.bool)
                                ;; def=FStar.RBSet.fst(65,19-65,54); use=FStar.RBSet.fst(65,19-65,54)
                                (= (ApplyTT @x2 @x10) @x13))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(62,4-65,60)
                               (forall ((@x14 Term))
                                (! (implies
                                  (HasType @x14 (FStar.RBSet.t @x0))
                                  ;; def=Prims.fst(419,90-419,102); use=FStar.RBSet.fst(62,4-65,60)
                                  (Valid
                                   ;; def=Prims.fst(419,90-419,102); use=FStar.RBSet.fst(62,4-65,60)
                                   (ApplyTT @x12 @x14)))
                                 :qid @query.13)))
                              :qid @query.12)))))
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

; QUERY ID: (FStar.RBSet.filter, 1)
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
       (HasType @x2 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
       (HasType @x3 (FStar.RBSet.t @x0))
       (HasType @x4 (FStar.RBSet.t @x0))
       (HasType @x5 (FStar.RBSet.t @x0))
       (HasType @x6 (Tm_arrow_2f956342dc8c2eabaebc33fb786dba7d @x0 @x5)))
      ;; def=FStar.RBSet.fst(60,67-66,23); use=FStar.RBSet.fst(60,67-66,23)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero (FStar.RBSet.t @x0)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(62,4-65,60)
          (forall ((@x8 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(62,4-65,60)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(62,4-65,60)
             (ApplyTT @x7 @x8))
            :pattern ((ApplyTT @x7 @x8))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(62,4-65,60)
         (and
          (implies
           ;; def=FStar.RBSet.fst(61,19-61,20); use=FStar.RBSet.fst(62,10-62,11)
           (and
            ;; def=FStar.RBSet.fst(61,19-61,20); use=FStar.RBSet.fst(62,10-62,11)
            (not
             ;; def=FStar.RBSet.fst(61,19-61,20); use=FStar.RBSet.fst(62,10-62,11)
             (BoxBool_proj_0 (FStar.RBSet.uu___is_L @x0 @x5)))
            ;; def=FStar.RBSet.fst(61,19-61,20); use=FStar.RBSet.fst(62,10-62,11)
            (not
             ;; def=FStar.RBSet.fst(61,19-61,20); use=FStar.RBSet.fst(62,10-62,11)
             (BoxBool_proj_0 (FStar.RBSet.uu___is_N @x0 @x5))))
           label_1)
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(62,4-65,60)
           (not
            ;; def=FStar.RBSet.fst(61,19-61,20); use=FStar.RBSet.fst(62,10-62,11)
            (BoxBool_proj_0 (FStar.RBSet.uu___is_L @x0 @x5)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(62,4-65,60)
           (forall ((@x8 Term))
            (! (implies
              (HasType @x8 FStar.RBSet.color)
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(62,4-65,60)
              (forall ((@x9 Term))
               (! (implies
                 (HasType @x9 (FStar.RBSet.t @x0))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(62,4-65,60)
                 (forall ((@x10 Term))
                  (! (implies
                    (HasType @x10 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(62,4-65,60)
                    (forall ((@x11 Term))
                     (! (implies
                       (and
                        (HasType @x11 (FStar.RBSet.t @x0))
                        ;; def=FStar.RBSet.fst(61,19-64,20); use=FStar.RBSet.fst(62,10-64,20)
                        (=
                         @x5
                         (FStar.RBSet.N
                          @x0
                          (FStar.Pervasives.Native.Mktuple4
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBSet.color
                           (FStar.RBSet.t @x0)
                           @x0
                           (FStar.RBSet.t @x0)
                           @x8
                           @x9
                           @x10
                           @x11))))
                       ;; def=Prims.fst(368,4-368,99); use=FStar.RBSet.fst(62,4-65,60)
                       (forall ((@x12 Term))
                        (! (implies
                          (and
                           (HasType @x12 (Prims.pure_post U_zero (FStar.RBSet.t @x0)))
                           ;; def=Prims.fst(368,4-368,99); use=FStar.RBSet.fst(62,4-65,60)
                           (forall ((@x13 Term))
                            (! (implies
                              (implies
                               ;; def=FStar.RBSet.fst(61,15-65,55); use=FStar.RBSet.fst(62,4-65,60)
                               (=
                                (let ((@lb14 (ApplyTT @x2 @x10)))
                                 (ite
                                  (= @lb14 (BoxBool true))
                                  (FStar.RBSet.add @x0 @x1 @x10 @x4)
                                  @x4))
                                @x13)
                               ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(62,4-65,60)
                               (and
                                ;; def=FStar.RBSet.fst(62,4-65,60); use=FStar.RBSet.fst(65,56-65,57)
                                (or
                                 label_2
                                 ;; def=FStar.RBSet.fst(62,4-65,60); use=FStar.RBSet.fst(65,56-65,57)
                                 (Valid
                                  ;; def=FStar.RBSet.fst(62,4-65,60); use=FStar.RBSet.fst(65,56-65,57)
                                  (Prims.precedes
                                   U_zero
                                   U_zero
                                   (FStar.RBSet.t @x0)
                                   (FStar.RBSet.t @x0)
                                   @x9
                                   @x5)))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(62,4-65,60)
                                (forall ((@x14 Term))
                                 (! (implies
                                   (and
                                    (HasType @x14 (FStar.RBSet.t @x0))
                                    ;; def=FStar.RBSet.fst(61,19-64,13); use=FStar.RBSet.fst(62,4-65,60)
                                    (= @x9 @x14))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(62,4-65,60)
                                   (forall ((@x15 Term))
                                    (! (implies
                                      (and
                                       (HasType @x15 (FStar.RBSet.t @x0))
                                       ;; def=FStar.RBSet.fst(61,15-65,58); use=FStar.RBSet.fst(62,4-65,60)
                                       (=
                                        (ApplyTT
                                         (ApplyTT
                                          @x6
                                          (let ((@lb16 (ApplyTT @x2 @x10)))
                                           (ite
                                            (= @lb16 (BoxBool true))
                                            (FStar.RBSet.add @x0 @x1 @x10 @x4)
                                            @x4)))
                                         @x9)
                                        @x15))
                                      ;; def=FStar.RBSet.fst(62,4-65,60); use=FStar.RBSet.fst(65,59-65,60)
                                      (or
                                       label_3
                                       ;; def=FStar.RBSet.fst(62,4-65,60); use=FStar.RBSet.fst(65,59-65,60)
                                       (Valid
                                        ;; def=FStar.RBSet.fst(62,4-65,60); use=FStar.RBSet.fst(65,59-65,60)
                                        (Prims.precedes
                                         U_zero
                                         U_zero
                                         (FStar.RBSet.t @x0)
                                         (FStar.RBSet.t @x0)
                                         @x11
                                         @x5))))
                                     :qid @query.10)))
                                  :qid @query.9))))
                              ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(62,4-65,60)
                              (Valid
                               ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(62,4-65,60)
                               (ApplyTT @x12 @x13)))
                             :weight 0
                             :pattern ((ApplyTT @x12 @x13))
                             :qid @query.8)))
                          ;; def=Prims.fst(355,2-355,39); use=FStar.RBSet.fst(62,4-65,60)
                          (and
                           (implies
                            ;; def=FStar.RBSet.fst(65,19-65,30); use=FStar.RBSet.fst(65,19-65,30)
                            (= (ApplyTT @x2 @x10) (BoxBool true))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(62,4-65,60)
                            (forall ((@x13 Term))
                             (! (implies
                               (HasType @x13 (FStar.RBSet.t @x0))
                               ;; def=Prims.fst(419,90-419,102); use=FStar.RBSet.fst(62,4-65,60)
                               (Valid
                                ;; def=Prims.fst(419,90-419,102); use=FStar.RBSet.fst(62,4-65,60)
                                (ApplyTT @x12 @x13)))
                              :qid @query.11)))
                           (implies
                            ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(62,4-65,60)
                            (not
                             ;; def=FStar.RBSet.fst(65,19-65,30); use=FStar.RBSet.fst(65,19-65,30)
                             (= (ApplyTT @x2 @x10) (BoxBool true)))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(62,4-65,60)
                            (forall ((@x13 Term))
                             (! (implies
                               (and
                                (HasType @x13 Prims.bool)
                                ;; def=FStar.RBSet.fst(65,19-65,54); use=FStar.RBSet.fst(65,19-65,54)
                                (= (ApplyTT @x2 @x10) @x13))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(62,4-65,60)
                               (forall ((@x14 Term))
                                (! (implies
                                  (HasType @x14 (FStar.RBSet.t @x0))
                                  ;; def=Prims.fst(419,90-419,102); use=FStar.RBSet.fst(62,4-65,60)
                                  (Valid
                                   ;; def=Prims.fst(419,90-419,102); use=FStar.RBSet.fst(62,4-65,60)
                                   (ApplyTT @x12 @x14)))
                                 :qid @query.13)))
                              :qid @query.12)))))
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

; QUERY ID: (FStar.RBSet.filter, 1)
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
 FStar.Pervasives.Native.__proj__Mktuple4__item___2
 (Universe Universe Universe Universe Term Term Term Term Term)
 Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.RBSet.__proj__N__item___0 (Term Term) Term)
(declare-fun FStar.RBSet.is_empty (Term Term) Term)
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
; Equation for FStar.RBSet.is_empty
;;; Fact-ids: Name FStar.RBSet.is_empty; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(34,4-34,12); use=FStar.RBSet.fst(34,4-34,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.RBSet.is_empty @x0 @x1) (FStar.RBSet.uu___is_L @x0 @x1))
    :pattern ((FStar.RBSet.is_empty @x0 @x1))
    :qid equation_FStar.RBSet.is_empty))
  :named equation_FStar.RBSet.is_empty))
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
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,49-62,51); use=FStar.Pervasives.Native.fst(62,49-62,51)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple4__item___2 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8)
     (FStar.Pervasives.Native.Mktuple4_@_2 @x8))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple4__item___2 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple4_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple4_@_2))
; Projector equation
;;; Fact-ids: Name FStar.RBSet.__proj__N__item___0; Namespace FStar.RBSet
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.RBSet.__proj__N__item___0 @x0 @x1) (FStar.RBSet.N_@_0 @x1))
    :pattern ((FStar.RBSet.__proj__N__item___0 @x0 @x1))
    :qid proj_equation_FStar.RBSet.N_@_0))
  :named proj_equation_FStar.RBSet.N_@_0))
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
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,49-62,51); use=FStar.Pervasives.Native.fst(62,49-62,51)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      (HasType @x4 (Tm_type @u0))
      (HasType @x5 (Tm_type @u1))
      (HasType @x6 (Tm_type @u2))
      (HasType @x7 (Tm_type @u3))
      (HasType @x8 (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple4__item___2 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8)
      @x5))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple4__item___2 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple4__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple4__item___2))
; free var typing
;;; Fact-ids: Name FStar.RBSet.__proj__N__item___0; Namespace FStar.RBSet
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_refine_238f7f43a537472ff9d619c4f3953b78 @x0)))
     (HasType
      (FStar.RBSet.__proj__N__item___0 @x0 @x1)
      (FStar.Pervasives.Native.tuple4
       U_zero
       U_zero
       U_zero
       U_zero
       FStar.RBSet.color
       (FStar.RBSet.t @x0)
       @x0
       (FStar.RBSet.t @x0))))
    :pattern ((FStar.RBSet.__proj__N__item___0 @x0 @x1))
    :qid typing_FStar.RBSet.__proj__N__item___0))
  :named typing_FStar.RBSet.__proj__N__item___0))
; free var typing
;;; Fact-ids: Name FStar.RBSet.is_empty; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(34,4-34,12); use=FStar.RBSet.fst(34,4-34,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (FStar.RBSet.t @x0)))
     (HasType (FStar.RBSet.is_empty @x0 @x1) Prims.bool))
    :pattern ((FStar.RBSet.is_empty @x0 @x1))
    :qid typing_FStar.RBSet.is_empty))
  :named typing_FStar.RBSet.is_empty))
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
; uu___2 : FStar.Class.Ord.Raw.ord a (FStar.Class.Ord.Raw.ord a)
(declare-fun x_d9583e64aa7f9ce262d15ee355506c4e_1 () Term)
; binder_x_d9583e64aa7f9ce262d15ee355506c4e_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_d9583e64aa7f9ce262d15ee355506c4e_1
   (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_d9583e64aa7f9ce262d15ee355506c4e_1))
; s : s: FStar.RBSet.t a {Prims.op_Negation (FStar.RBSet.is_empty s)} (s: FStar.RBSet.t a {Prims.op_Negation (FStar.RBSet.is_empty s)})
(declare-fun x_1965262a987c382a2c3540e0cd3e3707_2 () Term)
(declare-fun Tm_refine_c2209f92469217bcaede1182fe52fe35 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_c2209f92469217bcaede1182fe52fe35 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_c2209f92469217bcaede1182fe52fe35))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(68,35-68,62); use=FStar.RBSet.fst(68,35-68,62)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_c2209f92469217bcaede1182fe52fe35)
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
      (not (BoxBool_proj_0 (FStar.RBSet.is_empty x_f9b4393cc603a1faf096d292b75c2298_0 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_c2209f92469217bcaede1182fe52fe35))
    :qid refinement_interpretation_Tm_refine_c2209f92469217bcaede1182fe52fe35))
  :named refinement_interpretation_Tm_refine_c2209f92469217bcaede1182fe52fe35))
; haseq for Tm_refine_c2209f92469217bcaede1182fe52fe35
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_c2209f92469217bcaede1182fe52fe35))
   (Valid (Prims.hasEq U_zero (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))))
  :named haseqTm_refine_c2209f92469217bcaede1182fe52fe35))
; binder_x_1965262a987c382a2c3540e0cd3e3707_2
;;; Fact-ids: 
(assert
 (! (HasType x_1965262a987c382a2c3540e0cd3e3707_2 Tm_refine_c2209f92469217bcaede1182fe52fe35)
  :named binder_x_1965262a987c382a2c3540e0cd3e3707_2))
(declare-fun Tm_refine_e7228c97f2ebf94e5ca255cb28dcbcc1 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(68,25-73,23); use=FStar.RBSet.fst(68,25-73,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e7228c97f2ebf94e5ca255cb28dcbcc1 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e7228c97f2ebf94e5ca255cb28dcbcc1 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e7228c97f2ebf94e5ca255cb28dcbcc1))
  :named refinement_kinding_Tm_refine_e7228c97f2ebf94e5ca255cb28dcbcc1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(68,25-73,23); use=FStar.RBSet.fst(68,25-73,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e7228c97f2ebf94e5ca255cb28dcbcc1 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBSet.t @x2))
      (not (BoxBool_proj_0 (FStar.RBSet.is_empty @x2 @x1)))
      ;; def=FStar.RBSet.fst(68,25-73,23); use=FStar.RBSet.fst(68,25-73,23)
      ;; def=FStar.RBSet.fst(68,25-73,23); use=FStar.RBSet.fst(68,25-73,23)
      (or
       ;; def=FStar.RBSet.fst(69,2-73,23); use=FStar.RBSet.fst(69,2-73,23)
       (Valid
        ;; def=FStar.RBSet.fst(69,2-73,23); use=FStar.RBSet.fst(69,2-73,23)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.Class.Ord.Raw.ord U_zero @x2)
         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
         @x3
         x_d9583e64aa7f9ce262d15ee355506c4e_1))
       ;; def=FStar.RBSet.fst(68,25-73,23); use=FStar.RBSet.fst(68,25-73,23)
       (and
        ;; def=FStar.RBSet.fst(68,25-68,31); use=FStar.RBSet.fst(68,25-68,31)
        (Valid
         ;; def=FStar.RBSet.fst(68,25-68,31); use=FStar.RBSet.fst(68,25-68,31)
         (Prims.op_Equals_Equals_Equals
          U_zero
          (FStar.Class.Ord.Raw.ord U_zero @x2)
          (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
          @x3
          x_d9583e64aa7f9ce262d15ee355506c4e_1))
        ;; def=FStar.RBSet.fst(69,2-73,23); use=FStar.RBSet.fst(69,2-73,23)
        (Valid
         ;; def=FStar.RBSet.fst(69,2-73,23); use=FStar.RBSet.fst(69,2-73,23)
         (Prims.precedes
          U_zero
          U_zero
          (FStar.RBSet.t @x2)
          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
          @x1
          x_1965262a987c382a2c3540e0cd3e3707_2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e7228c97f2ebf94e5ca255cb28dcbcc1 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_e7228c97f2ebf94e5ca255cb28dcbcc1))
  :named refinement_interpretation_Tm_refine_e7228c97f2ebf94e5ca255cb28dcbcc1))
; haseq for Tm_refine_e7228c97f2ebf94e5ca255cb28dcbcc1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(68,25-73,23); use=FStar.RBSet.fst(68,25-73,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e7228c97f2ebf94e5ca255cb28dcbcc1 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.RBSet.t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e7228c97f2ebf94e5ca255cb28dcbcc1 @x0 @x1))))
    :qid haseqTm_refine_e7228c97f2ebf94e5ca255cb28dcbcc1))
  :named haseqTm_refine_e7228c97f2ebf94e5ca255cb28dcbcc1))
(declare-fun FStar.RBSet.extract_min (Term Term Term) Term)

; {| _: ord a |} -> s: (s: t a {op_Negation (is_empty s)}){_ << _ \/ _ === _ /\ s << s} -> t a & a
(declare-fun Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6 () Term)
; kinding_Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(68,25-73,23); use=FStar.RBSet.fst(68,8-73,23)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6))
    :qid FStar.RBSet_pre_typing_Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6))
  :named FStar.RBSet_pre_typing_Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6))
; interpretation_Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(68,25-73,23); use=FStar.RBSet.fst(68,8-73,23)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6)
     (and
      ;; def=FStar.RBSet.fst(68,25-73,23); use=FStar.RBSet.fst(68,8-73,23)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x3 (Tm_refine_e7228c97f2ebf94e5ca255cb28dcbcc1 @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (FStar.Pervasives.Native.tuple2 U_zero U_zero (FStar.RBSet.t @x1) @x1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBSet_interpretation_Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6.1))
      (IsTotFun @x0)
      ;; def=FStar.RBSet.fst(68,25-73,23); use=FStar.RBSet.fst(68,8-73,23)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBSet_interpretation_Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6.2))
      ;; def=FStar.RBSet.fst(68,25-73,23); use=FStar.RBSet.fst(68,8-73,23)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBSet_interpretation_Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6))
    :qid FStar.RBSet_interpretation_Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6))
  :named FStar.RBSet_interpretation_Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6))
(declare-fun FStar.RBSet.extract_min@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(68,8-68,19); use=FStar.RBSet.fst(68,8-68,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.extract_min@tok @x0) @x1) @x2)
     (FStar.RBSet.extract_min @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.RBSet.extract_min@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.RBSet.extract_min))
  :named token_correspondence_FStar.RBSet.extract_min))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(68,8-68,19); use=FStar.RBSet.fst(68,8-68,19)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBSet.extract_min@tok Tm_arrow_ac797f861c5f444ab34027d7a0ce2da6))
     ;; def=FStar.RBSet.fst(68,8-68,19); use=FStar.RBSet.fst(68,8-68,19)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.extract_min@tok @x1) @x2) @x3)
        (FStar.RBSet.extract_min @x1 @x2 @x3))
       :pattern ((FStar.RBSet.extract_min @x1 @x2 @x3))
       :qid function_token_typing_FStar.RBSet.extract_min.1)))
    :pattern ((ApplyTT @x0 FStar.RBSet.extract_min@tok))
    :qid function_token_typing_FStar.RBSet.extract_min))
  :named function_token_typing_FStar.RBSet.extract_min))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(68,8-68,19); use=FStar.RBSet.fst(68,8-68,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x2 (Tm_refine_e7228c97f2ebf94e5ca255cb28dcbcc1 @x0 @x1)))
     (HasType
      (FStar.RBSet.extract_min @x0 @x1 @x2)
      (FStar.Pervasives.Native.tuple2 U_zero U_zero (FStar.RBSet.t @x0) @x0)))
    :pattern ((FStar.RBSet.extract_min @x0 @x1 @x2))
    :qid typing_FStar.RBSet.extract_min))
  :named typing_FStar.RBSet.extract_min))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.RBSet.t a & a)).
;   (forall (x: FStar.RBSet.t a & a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(N? s && L? s._0._2) /\ ~(N? s) ==> Prims.l_False) /\
;   (~(N? s && L? s._0._2) ==>
;     (forall (b: FStar.RBSet.color) (b: FStar.RBSet.t a) (b: a) (b: FStar.RBSet.t a).
;         s == FStar.RBSet.N (b, b, b, b) ==>
;         Prims.op_Negation (FStar.RBSet.is_empty b) /\ (_ << _ \/ b << s)))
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
          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
          x_f9b4393cc603a1faf096d292b75c2298_0)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(69,2-73,23)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(69,2-73,23)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(69,2-73,23)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(69,2-73,23)
      (and
       (implies
        ;; def=FStar.RBSet.fst(68,36-70,17); use=FStar.RBSet.fst(69,8-70,17)
        (and
         ;; def=FStar.RBSet.fst(68,36-70,17); use=FStar.RBSet.fst(69,8-70,17)
         (not
          ;; def=FStar.RBSet.fst(68,36-70,17); use=FStar.RBSet.fst(69,8-70,17)
          (and
           (BoxBool_proj_0
            (FStar.RBSet.uu___is_N
             x_f9b4393cc603a1faf096d292b75c2298_0
             x_1965262a987c382a2c3540e0cd3e3707_2))
           (BoxBool_proj_0
            (FStar.RBSet.uu___is_L
             x_f9b4393cc603a1faf096d292b75c2298_0
             (FStar.Pervasives.Native.__proj__Mktuple4__item___2
              U_zero
              U_zero
              U_zero
              U_zero
              FStar.RBSet.color
              (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
              x_f9b4393cc603a1faf096d292b75c2298_0
              (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
              (FStar.RBSet.__proj__N__item___0
               x_f9b4393cc603a1faf096d292b75c2298_0
               x_1965262a987c382a2c3540e0cd3e3707_2))))))
         ;; def=FStar.RBSet.fst(68,36-68,37); use=FStar.RBSet.fst(69,8-69,9)
         (not
          ;; def=FStar.RBSet.fst(68,36-68,37); use=FStar.RBSet.fst(69,8-69,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_1965262a987c382a2c3540e0cd3e3707_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(69,2-73,23)
        (not
         ;; def=FStar.RBSet.fst(68,36-70,17); use=FStar.RBSet.fst(69,8-70,17)
         (and
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_1965262a987c382a2c3540e0cd3e3707_2))
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            (FStar.Pervasives.Native.__proj__Mktuple4__item___2
             U_zero
             U_zero
             U_zero
             U_zero
             FStar.RBSet.color
             (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
             x_f9b4393cc603a1faf096d292b75c2298_0
             (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
             (FStar.RBSet.__proj__N__item___0
              x_f9b4393cc603a1faf096d292b75c2298_0
              x_1965262a987c382a2c3540e0cd3e3707_2))))))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(69,2-73,23)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(69,2-73,23)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(69,2-73,23)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(69,2-73,23)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(68,36-71,18); use=FStar.RBSet.fst(69,8-71,18)
                     (=
                      x_1965262a987c382a2c3540e0cd3e3707_2
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    ;; def=FStar.RBSet.fst(68,25-73,23); use=FStar.RBSet.fst(72,30-72,31)
                    (and
                     ;; def=FStar.RBSet.fst(71,10-71,11); use=FStar.RBSet.fst(72,30-72,31)
                     (or
                      label_2
                      (not
                       (BoxBool_proj_0
                        (FStar.RBSet.is_empty x_f9b4393cc603a1faf096d292b75c2298_0 @x2))))
                     ;; def=FStar.RBSet.fst(68,25-73,23); use=FStar.RBSet.fst(72,30-72,31)
                     (or
                      label_3
                      ;; def=FStar.RBSet.fst(69,2-73,23); use=FStar.RBSet.fst(72,30-72,31)
                      (Valid
                       ;; def=FStar.RBSet.fst(69,2-73,23); use=FStar.RBSet.fst(72,30-72,31)
                       (Prims.precedes
                        U_zero
                        U_zero
                        (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                        (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_d9583e64aa7f9ce262d15ee355506c4e_1
                        x_d9583e64aa7f9ce262d15ee355506c4e_1))
                      ;; def=FStar.RBSet.fst(69,2-73,23); use=FStar.RBSet.fst(72,30-72,31)
                      (Valid
                       ;; def=FStar.RBSet.fst(69,2-73,23); use=FStar.RBSet.fst(72,30-72,31)
                       (Prims.precedes
                        U_zero
                        U_zero
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x2
                        x_1965262a987c382a2c3540e0cd3e3707_2)))))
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

; QUERY ID: (FStar.RBSet.extract_min, 1)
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
; uu___3 : FStar.Class.Ord.Raw.ord 'a (FStar.Class.Ord.Raw.ord 'a)
(declare-fun x_d9583e64aa7f9ce262d15ee355506c4e_1 () Term)
; binder_x_d9583e64aa7f9ce262d15ee355506c4e_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_d9583e64aa7f9ce262d15ee355506c4e_1
   (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_d9583e64aa7f9ce262d15ee355506c4e_1))
; x : 'a ('a)
(declare-fun x_d23e9099c156b3cbafddff381d638d4e_2 () Term)
; binder_x_d23e9099c156b3cbafddff381d638d4e_2
;;; Fact-ids: 
(assert
 (! (HasType x_d23e9099c156b3cbafddff381d638d4e_2 x_f9b4393cc603a1faf096d292b75c2298_0)
  :named binder_x_d23e9099c156b3cbafddff381d638d4e_2))
; s : FStar.RBSet.t 'a (FStar.RBSet.t 'a)
(declare-fun x_a643ace5f22500d63a37988e44d953c7_3 () Term)
; binder_x_a643ace5f22500d63a37988e44d953c7_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_a643ace5f22500d63a37988e44d953c7_3
   (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_a643ace5f22500d63a37988e44d953c7_3))
(declare-fun Tm_refine_93a4f875d8d8353a123283a749fb626d (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(78,17-90,25); use=FStar.RBSet.fst(78,17-90,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_93a4f875d8d8353a123283a749fb626d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_93a4f875d8d8353a123283a749fb626d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_93a4f875d8d8353a123283a749fb626d))
  :named refinement_kinding_Tm_refine_93a4f875d8d8353a123283a749fb626d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(78,17-90,25); use=FStar.RBSet.fst(78,17-90,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_93a4f875d8d8353a123283a749fb626d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBSet.t @x2))
      ;; def=FStar.RBSet.fst(78,17-90,25); use=FStar.RBSet.fst(78,17-90,25)
      ;; def=FStar.RBSet.fst(78,17-90,25); use=FStar.RBSet.fst(78,17-90,25)
      (or
       ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(79,2-90,25)
       (Valid
        ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(79,2-90,25)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.Class.Ord.Raw.ord U_zero @x2)
         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
         @x3
         x_d9583e64aa7f9ce262d15ee355506c4e_1))
       ;; def=FStar.RBSet.fst(78,17-90,25); use=FStar.RBSet.fst(78,17-90,25)
       (and
        ;; def=FStar.RBSet.fst(78,17-78,24); use=FStar.RBSet.fst(78,17-78,24)
        (Valid
         ;; def=FStar.RBSet.fst(78,17-78,24); use=FStar.RBSet.fst(78,17-78,24)
         (Prims.op_Equals_Equals_Equals
          U_zero
          (FStar.Class.Ord.Raw.ord U_zero @x2)
          (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
          @x3
          x_d9583e64aa7f9ce262d15ee355506c4e_1))
        ;; def=FStar.RBSet.fst(78,29-90,25); use=FStar.RBSet.fst(78,29-90,25)
        (or
         ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(79,2-90,25)
         (Valid
          ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(79,2-90,25)
          (Prims.precedes
           U_zero
           U_zero
           @x2
           x_f9b4393cc603a1faf096d292b75c2298_0
           @x4
           x_d23e9099c156b3cbafddff381d638d4e_2))
         ;; def=FStar.RBSet.fst(78,29-90,25); use=FStar.RBSet.fst(78,29-90,25)
         (and
          ;; def=FStar.RBSet.fst(78,29-78,30); use=FStar.RBSet.fst(78,29-78,30)
          (Valid
           ;; def=FStar.RBSet.fst(78,29-78,30); use=FStar.RBSet.fst(78,29-78,30)
           (Prims.op_Equals_Equals_Equals
            U_zero
            @x2
            x_f9b4393cc603a1faf096d292b75c2298_0
            @x4
            x_d23e9099c156b3cbafddff381d638d4e_2))
          ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(79,2-90,25)
          (Valid
           ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(79,2-90,25)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.RBSet.t @x2)
            (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
            @x1
            x_a643ace5f22500d63a37988e44d953c7_3))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_93a4f875d8d8353a123283a749fb626d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_93a4f875d8d8353a123283a749fb626d))
  :named refinement_interpretation_Tm_refine_93a4f875d8d8353a123283a749fb626d))
; haseq for Tm_refine_93a4f875d8d8353a123283a749fb626d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(78,17-90,25); use=FStar.RBSet.fst(78,17-90,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_93a4f875d8d8353a123283a749fb626d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.RBSet.t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_93a4f875d8d8353a123283a749fb626d @x0 @x1 @x2))))
    :qid haseqTm_refine_93a4f875d8d8353a123283a749fb626d))
  :named haseqTm_refine_93a4f875d8d8353a123283a749fb626d))
(declare-fun FStar.RBSet.remove (Term Term Term Term) Term)

; {| _: ord 'a |} -> x: 'a -> s: t 'a {_ << _ \/ _ === _ /\ (x << x \/ x === x /\ s << s)} -> t 'a
(declare-fun Tm_arrow_66d083286c1c742d7c0af3fabf6f8730 () Term)
; kinding_Tm_arrow_66d083286c1c742d7c0af3fabf6f8730
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_66d083286c1c742d7c0af3fabf6f8730 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_66d083286c1c742d7c0af3fabf6f8730))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(78,17-90,25); use=FStar.RBSet.fst(78,17-90,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_66d083286c1c742d7c0af3fabf6f8730)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_66d083286c1c742d7c0af3fabf6f8730))
    :qid FStar.RBSet_pre_typing_Tm_arrow_66d083286c1c742d7c0af3fabf6f8730))
  :named FStar.RBSet_pre_typing_Tm_arrow_66d083286c1c742d7c0af3fabf6f8730))
; interpretation_Tm_arrow_66d083286c1c742d7c0af3fabf6f8730
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(78,17-90,25); use=FStar.RBSet.fst(78,17-90,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_66d083286c1c742d7c0af3fabf6f8730)
     (and
      ;; def=FStar.RBSet.fst(78,17-90,25); use=FStar.RBSet.fst(78,17-90,25)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x3 @x1)
          (HasType @x4 (Tm_refine_93a4f875d8d8353a123283a749fb626d @x1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) (FStar.RBSet.t @x1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid FStar.RBSet_interpretation_Tm_arrow_66d083286c1c742d7c0af3fabf6f8730.1))
      (IsTotFun @x0)
      ;; def=FStar.RBSet.fst(78,17-90,25); use=FStar.RBSet.fst(78,17-90,25)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBSet_interpretation_Tm_arrow_66d083286c1c742d7c0af3fabf6f8730.2))
      ;; def=FStar.RBSet.fst(78,17-90,25); use=FStar.RBSet.fst(78,17-90,25)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBSet_interpretation_Tm_arrow_66d083286c1c742d7c0af3fabf6f8730.3))
      ;; def=FStar.RBSet.fst(78,17-90,25); use=FStar.RBSet.fst(78,17-90,25)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x3 @x1))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBSet_interpretation_Tm_arrow_66d083286c1c742d7c0af3fabf6f8730.4))))
    :pattern ((HasTypeZ @x0 Tm_arrow_66d083286c1c742d7c0af3fabf6f8730))
    :qid FStar.RBSet_interpretation_Tm_arrow_66d083286c1c742d7c0af3fabf6f8730))
  :named FStar.RBSet_interpretation_Tm_arrow_66d083286c1c742d7c0af3fabf6f8730))
(declare-fun FStar.RBSet.remove@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(78,8-78,14); use=FStar.RBSet.fst(78,8-78,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.remove@tok @x0) @x1) @x2) @x3)
     (FStar.RBSet.remove @x0 @x1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.remove@tok @x0) @x1) @x2) @x3))
    :qid token_correspondence_FStar.RBSet.remove))
  :named token_correspondence_FStar.RBSet.remove))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(78,8-78,14); use=FStar.RBSet.fst(78,8-78,14)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBSet.remove@tok Tm_arrow_66d083286c1c742d7c0af3fabf6f8730))
     ;; def=FStar.RBSet.fst(78,8-78,14); use=FStar.RBSet.fst(78,8-78,14)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.remove@tok @x1) @x2) @x3) @x4)
        (FStar.RBSet.remove @x1 @x2 @x3 @x4))
       :pattern ((FStar.RBSet.remove @x1 @x2 @x3 @x4))
       :qid function_token_typing_FStar.RBSet.remove.1)))
    :pattern ((ApplyTT @x0 FStar.RBSet.remove@tok))
    :qid function_token_typing_FStar.RBSet.remove))
  :named function_token_typing_FStar.RBSet.remove))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(78,8-78,14); use=FStar.RBSet.fst(78,8-78,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x2 @x0)
      (HasType @x3 (Tm_refine_93a4f875d8d8353a123283a749fb626d @x0 @x1 @x2)))
     (HasType (FStar.RBSet.remove @x0 @x1 @x2 @x3) (FStar.RBSet.t @x0)))
    :pattern ((FStar.RBSet.remove @x0 @x1 @x2 @x3))
    :qid typing_FStar.RBSet.remove))
  :named typing_FStar.RBSet.remove))
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.RBSet.t 'a)).
;   (forall (x: FStar.RBSet.t 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(L? s) /\ ~(N? s) ==> Prims.l_False) /\
;   (~(L? s) ==>
;     (forall (b: FStar.RBSet.color) (b: FStar.RBSet.t 'a) (b: 'a) (b: FStar.RBSet.t 'a).
;         s == FStar.RBSet.N (b, b, b, b) ==>
;         (forall (k: Prims.pure_post (FStar.RBSet.t 'a)).
;             (forall (x: FStar.RBSet.t 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;             (x <? b == true ==> _ << _ \/ (x << x \/ b << s)) /\
;             (~(x <? b = true) ==>
;               (forall (b: Prims.bool).
;                   x <? b == b ==>
;                   (forall (k: Prims.pure_post (FStar.RBSet.t 'a)).
;                       (forall (x: FStar.RBSet.t 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;                       (x >? b == true ==> _ << _ \/ (x << x \/ b << s)) /\
;                       (~(x >? b = true) ==>
;                         (forall (b: Prims.bool).
;                             x >? b == b ==>
;                             (forall (k: Prims.pure_post (FStar.RBSet.t 'a)).
;                                 (forall (x: FStar.RBSet.t 'a). {:pattern Prims.guard_free (k x)} k x
;                                 ) ==>
;                                 ~(L? b = true) ==>
;                                 (forall (b: Prims.bool).
;                                     L? b == b ==> Prims.op_Negation (FStar.RBSet.is_empty b)))))))))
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
       (HasType @x0 (Prims.pure_post U_zero (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(79,2-90,25)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(79,2-90,25)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(79,2-90,25)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(79,2-90,25)
      (and
       (implies
        ;; def=FStar.RBSet.fst(78,36-78,37); use=FStar.RBSet.fst(79,8-79,9)
        (and
         ;; def=FStar.RBSet.fst(78,36-78,37); use=FStar.RBSet.fst(79,8-79,9)
         (not
          ;; def=FStar.RBSet.fst(78,36-78,37); use=FStar.RBSet.fst(79,8-79,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_3)))
         ;; def=FStar.RBSet.fst(78,36-78,37); use=FStar.RBSet.fst(79,8-79,9)
         (not
          ;; def=FStar.RBSet.fst(78,36-78,37); use=FStar.RBSet.fst(79,8-79,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(79,2-90,25)
        (not
         ;; def=FStar.RBSet.fst(78,36-78,37); use=FStar.RBSet.fst(79,8-79,9)
         (BoxBool_proj_0
          (FStar.RBSet.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_a643ace5f22500d63a37988e44d953c7_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(79,2-90,25)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(79,2-90,25)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(79,2-90,25)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(79,2-90,25)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(78,36-81,18); use=FStar.RBSet.fst(79,8-81,18)
                     (=
                      x_a643ace5f22500d63a37988e44d953c7_3
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (Prims.pure_post
                          U_zero
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)))
                        ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(79,2-90,25)
                        (forall ((@x6 Term))
                         (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(79,2-90,25)
                          (Valid
                           ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(79,2-90,25)
                           (ApplyTT @x5 @x6))
                          :pattern ((ApplyTT @x5 @x6))
                          :qid @query.7)))
                       ;; def=Prims.fst(355,2-355,39); use=FStar.RBSet.fst(79,2-90,25)
                       (and
                        (implies
                         ;; def=FStar.RBSet.fst(82,7-82,13); use=FStar.RBSet.fst(82,7-82,13)
                         (=
                          (FStar.Class.Ord.Raw.op_Less_Question
                           U_zero
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_d9583e64aa7f9ce262d15ee355506c4e_1
                           x_d23e9099c156b3cbafddff381d638d4e_2
                           @x3)
                          (BoxBool true))
                         ;; def=FStar.RBSet.fst(78,17-90,25); use=FStar.RBSet.fst(82,39-82,40)
                         (or
                          label_2
                          ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(82,39-82,40)
                          (Valid
                           ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(82,39-82,40)
                           (Prims.precedes
                            U_zero
                            U_zero
                            (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                            (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                            x_d9583e64aa7f9ce262d15ee355506c4e_1
                            x_d9583e64aa7f9ce262d15ee355506c4e_1))
                          ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(82,39-82,40)
                          (Valid
                           ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(82,39-82,40)
                           (Prims.precedes
                            U_zero
                            U_zero
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_d23e9099c156b3cbafddff381d638d4e_2
                            x_d23e9099c156b3cbafddff381d638d4e_2))
                          ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(82,39-82,40)
                          (Valid
                           ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(82,39-82,40)
                           (Prims.precedes
                            U_zero
                            U_zero
                            (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                            (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                            @x2
                            x_a643ace5f22500d63a37988e44d953c7_3))))
                        (implies
                         ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(79,2-90,25)
                         (not
                          ;; def=FStar.RBSet.fst(82,7-82,13); use=FStar.RBSet.fst(82,7-82,13)
                          (=
                           (FStar.Class.Ord.Raw.op_Less_Question
                            U_zero
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_d9583e64aa7f9ce262d15ee355506c4e_1
                            x_d23e9099c156b3cbafddff381d638d4e_2
                            @x3)
                           (BoxBool true)))
                         ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(79,2-90,25)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.bool)
                             ;; def=FStar.RBSet.fst(82,7-90,25); use=FStar.RBSet.fst(82,7-90,25)
                             (=
                              (FStar.Class.Ord.Raw.op_Less_Question
                               U_zero
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d9583e64aa7f9ce262d15ee355506c4e_1
                               x_d23e9099c156b3cbafddff381d638d4e_2
                               @x3)
                              @x6))
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x7
                                 (Prims.pure_post
                                  U_zero
                                  (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)))
                                ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(79,2-90,25)
                                (forall ((@x8 Term))
                                 (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(79,2-90,25)
                                  (Valid
                                   ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(79,2-90,25)
                                   (ApplyTT @x7 @x8))
                                  :pattern ((ApplyTT @x7 @x8))
                                  :qid @query.10)))
                               ;; def=Prims.fst(355,2-355,39); use=FStar.RBSet.fst(79,2-90,25)
                               (and
                                (implies
                                 ;; def=FStar.RBSet.fst(83,12-83,18); use=FStar.RBSet.fst(83,12-83,18)
                                 (=
                                  (FStar.Class.Ord.Raw.op_Greater_Question
                                   U_zero
                                   x_f9b4393cc603a1faf096d292b75c2298_0
                                   x_d9583e64aa7f9ce262d15ee355506c4e_1
                                   x_d23e9099c156b3cbafddff381d638d4e_2
                                   @x3)
                                  (BoxBool true))
                                 ;; def=FStar.RBSet.fst(78,17-90,25); use=FStar.RBSet.fst(83,48-83,49)
                                 (or
                                  label_3
                                  ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(83,48-83,49)
                                  (Valid
                                   ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(83,48-83,49)
                                   (Prims.precedes
                                    U_zero
                                    U_zero
                                    (FStar.Class.Ord.Raw.ord
                                     U_zero
                                     x_f9b4393cc603a1faf096d292b75c2298_0)
                                    (FStar.Class.Ord.Raw.ord
                                     U_zero
                                     x_f9b4393cc603a1faf096d292b75c2298_0)
                                    x_d9583e64aa7f9ce262d15ee355506c4e_1
                                    x_d9583e64aa7f9ce262d15ee355506c4e_1))
                                  ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(83,48-83,49)
                                  (Valid
                                   ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(83,48-83,49)
                                   (Prims.precedes
                                    U_zero
                                    U_zero
                                    x_f9b4393cc603a1faf096d292b75c2298_0
                                    x_f9b4393cc603a1faf096d292b75c2298_0
                                    x_d23e9099c156b3cbafddff381d638d4e_2
                                    x_d23e9099c156b3cbafddff381d638d4e_2))
                                  ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(83,48-83,49)
                                  (Valid
                                   ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(83,48-83,49)
                                   (Prims.precedes
                                    U_zero
                                    U_zero
                                    (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                                    (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                                    @x4
                                    x_a643ace5f22500d63a37988e44d953c7_3))))
                                (implies
                                 ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(79,2-90,25)
                                 (not
                                  ;; def=FStar.RBSet.fst(83,12-83,18); use=FStar.RBSet.fst(83,12-83,18)
                                  (=
                                   (FStar.Class.Ord.Raw.op_Greater_Question
                                    U_zero
                                    x_f9b4393cc603a1faf096d292b75c2298_0
                                    x_d9583e64aa7f9ce262d15ee355506c4e_1
                                    x_d23e9099c156b3cbafddff381d638d4e_2
                                    @x3)
                                   (BoxBool true)))
                                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(79,2-90,25)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 Prims.bool)
                                     ;; def=FStar.RBSet.fst(83,12-90,25); use=FStar.RBSet.fst(83,12-90,25)
                                     (=
                                      (FStar.Class.Ord.Raw.op_Greater_Question
                                       U_zero
                                       x_f9b4393cc603a1faf096d292b75c2298_0
                                       x_d9583e64aa7f9ce262d15ee355506c4e_1
                                       x_d23e9099c156b3cbafddff381d638d4e_2
                                       @x3)
                                      @x8))
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType
                                         @x9
                                         (Prims.pure_post
                                          U_zero
                                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)))
                                        ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(79,2-90,25)
                                        (forall ((@x10 Term))
                                         (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(79,2-90,25)
                                          (Valid
                                           ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(79,2-90,25)
                                           (ApplyTT @x9 @x10))
                                          :pattern ((ApplyTT @x9 @x10))
                                          :qid @query.13))
                                        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(79,2-90,25)
                                        (not
                                         ;; def=FStar.RBSet.fst(85,9-85,13); use=FStar.RBSet.fst(85,9-85,13)
                                         (=
                                          (FStar.RBSet.uu___is_L
                                           x_f9b4393cc603a1faf096d292b75c2298_0
                                           @x4)
                                          (BoxBool true))))
                                       ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(79,2-90,25)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (HasType @x10 Prims.bool)
                                           ;; def=FStar.RBSet.fst(85,9-90,25); use=FStar.RBSet.fst(85,9-90,25)
                                           (=
                                            (FStar.RBSet.uu___is_L
                                             x_f9b4393cc603a1faf096d292b75c2298_0
                                             @x4)
                                            @x10))
                                          ;; def=FStar.RBSet.fst(81,16-81,17); use=FStar.RBSet.fst(89,35-89,36)
                                          (or
                                           label_4
                                           (not
                                            (BoxBool_proj_0
                                             (FStar.RBSet.is_empty
                                              x_f9b4393cc603a1faf096d292b75c2298_0
                                              @x4)))))
                                         :qid @query.14)))
                                      :qid @query.12)))
                                   :qid @query.11)))))
                              :qid @query.9)))
                           :qid @query.8)))))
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

; QUERY ID: (FStar.RBSet.remove, 1)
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
       (HasType @x0 (Prims.pure_post U_zero (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(79,2-90,25)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(79,2-90,25)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(79,2-90,25)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(79,2-90,25)
      (and
       (implies
        ;; def=FStar.RBSet.fst(78,36-78,37); use=FStar.RBSet.fst(79,8-79,9)
        (and
         ;; def=FStar.RBSet.fst(78,36-78,37); use=FStar.RBSet.fst(79,8-79,9)
         (not
          ;; def=FStar.RBSet.fst(78,36-78,37); use=FStar.RBSet.fst(79,8-79,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_3)))
         ;; def=FStar.RBSet.fst(78,36-78,37); use=FStar.RBSet.fst(79,8-79,9)
         (not
          ;; def=FStar.RBSet.fst(78,36-78,37); use=FStar.RBSet.fst(79,8-79,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(79,2-90,25)
        (not
         ;; def=FStar.RBSet.fst(78,36-78,37); use=FStar.RBSet.fst(79,8-79,9)
         (BoxBool_proj_0
          (FStar.RBSet.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_a643ace5f22500d63a37988e44d953c7_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(79,2-90,25)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(79,2-90,25)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(79,2-90,25)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(79,2-90,25)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(78,36-81,18); use=FStar.RBSet.fst(79,8-81,18)
                     (=
                      x_a643ace5f22500d63a37988e44d953c7_3
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (Prims.pure_post
                          U_zero
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)))
                        ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(79,2-90,25)
                        (forall ((@x6 Term))
                         (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(79,2-90,25)
                          (Valid
                           ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(79,2-90,25)
                           (ApplyTT @x5 @x6))
                          :pattern ((ApplyTT @x5 @x6))
                          :qid @query.7)))
                       ;; def=Prims.fst(355,2-355,39); use=FStar.RBSet.fst(79,2-90,25)
                       (and
                        (implies
                         ;; def=FStar.RBSet.fst(82,7-82,13); use=FStar.RBSet.fst(82,7-82,13)
                         (=
                          (FStar.Class.Ord.Raw.op_Less_Question
                           U_zero
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_d9583e64aa7f9ce262d15ee355506c4e_1
                           x_d23e9099c156b3cbafddff381d638d4e_2
                           @x3)
                          (BoxBool true))
                         ;; def=FStar.RBSet.fst(78,17-90,25); use=FStar.RBSet.fst(82,39-82,40)
                         (or
                          label_2
                          ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(82,39-82,40)
                          (Valid
                           ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(82,39-82,40)
                           (Prims.precedes
                            U_zero
                            U_zero
                            (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                            (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                            x_d9583e64aa7f9ce262d15ee355506c4e_1
                            x_d9583e64aa7f9ce262d15ee355506c4e_1))
                          ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(82,39-82,40)
                          (Valid
                           ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(82,39-82,40)
                           (Prims.precedes
                            U_zero
                            U_zero
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_d23e9099c156b3cbafddff381d638d4e_2
                            x_d23e9099c156b3cbafddff381d638d4e_2))
                          ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(82,39-82,40)
                          (Valid
                           ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(82,39-82,40)
                           (Prims.precedes
                            U_zero
                            U_zero
                            (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                            (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                            @x2
                            x_a643ace5f22500d63a37988e44d953c7_3))))
                        (implies
                         ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(79,2-90,25)
                         (not
                          ;; def=FStar.RBSet.fst(82,7-82,13); use=FStar.RBSet.fst(82,7-82,13)
                          (=
                           (FStar.Class.Ord.Raw.op_Less_Question
                            U_zero
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_d9583e64aa7f9ce262d15ee355506c4e_1
                            x_d23e9099c156b3cbafddff381d638d4e_2
                            @x3)
                           (BoxBool true)))
                         ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(79,2-90,25)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.bool)
                             ;; def=FStar.RBSet.fst(82,7-90,25); use=FStar.RBSet.fst(82,7-90,25)
                             (=
                              (FStar.Class.Ord.Raw.op_Less_Question
                               U_zero
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d9583e64aa7f9ce262d15ee355506c4e_1
                               x_d23e9099c156b3cbafddff381d638d4e_2
                               @x3)
                              @x6))
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x7
                                 (Prims.pure_post
                                  U_zero
                                  (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)))
                                ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(79,2-90,25)
                                (forall ((@x8 Term))
                                 (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(79,2-90,25)
                                  (Valid
                                   ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(79,2-90,25)
                                   (ApplyTT @x7 @x8))
                                  :pattern ((ApplyTT @x7 @x8))
                                  :qid @query.10)))
                               ;; def=Prims.fst(355,2-355,39); use=FStar.RBSet.fst(79,2-90,25)
                               (and
                                (implies
                                 ;; def=FStar.RBSet.fst(83,12-83,18); use=FStar.RBSet.fst(83,12-83,18)
                                 (=
                                  (FStar.Class.Ord.Raw.op_Greater_Question
                                   U_zero
                                   x_f9b4393cc603a1faf096d292b75c2298_0
                                   x_d9583e64aa7f9ce262d15ee355506c4e_1
                                   x_d23e9099c156b3cbafddff381d638d4e_2
                                   @x3)
                                  (BoxBool true))
                                 ;; def=FStar.RBSet.fst(78,17-90,25); use=FStar.RBSet.fst(83,48-83,49)
                                 (or
                                  label_3
                                  ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(83,48-83,49)
                                  (Valid
                                   ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(83,48-83,49)
                                   (Prims.precedes
                                    U_zero
                                    U_zero
                                    (FStar.Class.Ord.Raw.ord
                                     U_zero
                                     x_f9b4393cc603a1faf096d292b75c2298_0)
                                    (FStar.Class.Ord.Raw.ord
                                     U_zero
                                     x_f9b4393cc603a1faf096d292b75c2298_0)
                                    x_d9583e64aa7f9ce262d15ee355506c4e_1
                                    x_d9583e64aa7f9ce262d15ee355506c4e_1))
                                  ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(83,48-83,49)
                                  (Valid
                                   ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(83,48-83,49)
                                   (Prims.precedes
                                    U_zero
                                    U_zero
                                    x_f9b4393cc603a1faf096d292b75c2298_0
                                    x_f9b4393cc603a1faf096d292b75c2298_0
                                    x_d23e9099c156b3cbafddff381d638d4e_2
                                    x_d23e9099c156b3cbafddff381d638d4e_2))
                                  ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(83,48-83,49)
                                  (Valid
                                   ;; def=FStar.RBSet.fst(79,2-90,25); use=FStar.RBSet.fst(83,48-83,49)
                                   (Prims.precedes
                                    U_zero
                                    U_zero
                                    (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                                    (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                                    @x4
                                    x_a643ace5f22500d63a37988e44d953c7_3))))
                                (implies
                                 ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(79,2-90,25)
                                 (not
                                  ;; def=FStar.RBSet.fst(83,12-83,18); use=FStar.RBSet.fst(83,12-83,18)
                                  (=
                                   (FStar.Class.Ord.Raw.op_Greater_Question
                                    U_zero
                                    x_f9b4393cc603a1faf096d292b75c2298_0
                                    x_d9583e64aa7f9ce262d15ee355506c4e_1
                                    x_d23e9099c156b3cbafddff381d638d4e_2
                                    @x3)
                                   (BoxBool true)))
                                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(79,2-90,25)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 Prims.bool)
                                     ;; def=FStar.RBSet.fst(83,12-90,25); use=FStar.RBSet.fst(83,12-90,25)
                                     (=
                                      (FStar.Class.Ord.Raw.op_Greater_Question
                                       U_zero
                                       x_f9b4393cc603a1faf096d292b75c2298_0
                                       x_d9583e64aa7f9ce262d15ee355506c4e_1
                                       x_d23e9099c156b3cbafddff381d638d4e_2
                                       @x3)
                                      @x8))
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType
                                         @x9
                                         (Prims.pure_post
                                          U_zero
                                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)))
                                        ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(79,2-90,25)
                                        (forall ((@x10 Term))
                                         (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(79,2-90,25)
                                          (Valid
                                           ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(79,2-90,25)
                                           (ApplyTT @x9 @x10))
                                          :pattern ((ApplyTT @x9 @x10))
                                          :qid @query.13))
                                        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(79,2-90,25)
                                        (not
                                         ;; def=FStar.RBSet.fst(85,9-85,13); use=FStar.RBSet.fst(85,9-85,13)
                                         (=
                                          (FStar.RBSet.uu___is_L
                                           x_f9b4393cc603a1faf096d292b75c2298_0
                                           @x4)
                                          (BoxBool true))))
                                       ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(79,2-90,25)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (HasType @x10 Prims.bool)
                                           ;; def=FStar.RBSet.fst(85,9-90,25); use=FStar.RBSet.fst(85,9-90,25)
                                           (=
                                            (FStar.RBSet.uu___is_L
                                             x_f9b4393cc603a1faf096d292b75c2298_0
                                             @x4)
                                            @x10))
                                          ;; def=FStar.RBSet.fst(81,16-81,17); use=FStar.RBSet.fst(89,35-89,36)
                                          (or
                                           label_4
                                           (not
                                            (BoxBool_proj_0
                                             (FStar.RBSet.is_empty
                                              x_f9b4393cc603a1faf096d292b75c2298_0
                                              @x4)))))
                                         :qid @query.14)))
                                      :qid @query.12)))
                                   :qid @query.11)))))
                              :qid @query.9)))
                           :qid @query.8)))))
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

; QUERY ID: (FStar.RBSet.remove, 1)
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
; uu___4 : FStar.Class.Ord.Raw.ord 'a (FStar.Class.Ord.Raw.ord 'a)
(declare-fun x_d9583e64aa7f9ce262d15ee355506c4e_1 () Term)
; binder_x_d9583e64aa7f9ce262d15ee355506c4e_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_d9583e64aa7f9ce262d15ee355506c4e_1
   (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_d9583e64aa7f9ce262d15ee355506c4e_1))
; x : 'a ('a)
(declare-fun x_d23e9099c156b3cbafddff381d638d4e_2 () Term)
; binder_x_d23e9099c156b3cbafddff381d638d4e_2
;;; Fact-ids: 
(assert
 (! (HasType x_d23e9099c156b3cbafddff381d638d4e_2 x_f9b4393cc603a1faf096d292b75c2298_0)
  :named binder_x_d23e9099c156b3cbafddff381d638d4e_2))
; s : FStar.RBSet.t 'a (FStar.RBSet.t 'a)
(declare-fun x_a643ace5f22500d63a37988e44d953c7_3 () Term)
; binder_x_a643ace5f22500d63a37988e44d953c7_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_a643ace5f22500d63a37988e44d953c7_3
   (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_a643ace5f22500d63a37988e44d953c7_3))
(declare-fun Tm_refine_93a4f875d8d8353a123283a749fb626d (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(92,14-98,13); use=FStar.RBSet.fst(92,14-98,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_93a4f875d8d8353a123283a749fb626d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_93a4f875d8d8353a123283a749fb626d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_93a4f875d8d8353a123283a749fb626d))
  :named refinement_kinding_Tm_refine_93a4f875d8d8353a123283a749fb626d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(92,14-98,13); use=FStar.RBSet.fst(92,14-98,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_93a4f875d8d8353a123283a749fb626d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBSet.t @x2))
      ;; def=FStar.RBSet.fst(92,14-98,13); use=FStar.RBSet.fst(92,14-98,13)
      ;; def=FStar.RBSet.fst(92,14-98,13); use=FStar.RBSet.fst(92,14-98,13)
      (or
       ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(93,2-98,13)
       (Valid
        ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(93,2-98,13)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.Class.Ord.Raw.ord U_zero @x2)
         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
         @x3
         x_d9583e64aa7f9ce262d15ee355506c4e_1))
       ;; def=FStar.RBSet.fst(92,14-98,13); use=FStar.RBSet.fst(92,14-98,13)
       (and
        ;; def=FStar.RBSet.fst(92,14-92,21); use=FStar.RBSet.fst(92,14-92,21)
        (Valid
         ;; def=FStar.RBSet.fst(92,14-92,21); use=FStar.RBSet.fst(92,14-92,21)
         (Prims.op_Equals_Equals_Equals
          U_zero
          (FStar.Class.Ord.Raw.ord U_zero @x2)
          (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
          @x3
          x_d9583e64aa7f9ce262d15ee355506c4e_1))
        ;; def=FStar.RBSet.fst(92,26-98,13); use=FStar.RBSet.fst(92,26-98,13)
        (or
         ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(93,2-98,13)
         (Valid
          ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(93,2-98,13)
          (Prims.precedes
           U_zero
           U_zero
           @x2
           x_f9b4393cc603a1faf096d292b75c2298_0
           @x4
           x_d23e9099c156b3cbafddff381d638d4e_2))
         ;; def=FStar.RBSet.fst(92,26-98,13); use=FStar.RBSet.fst(92,26-98,13)
         (and
          ;; def=FStar.RBSet.fst(92,26-92,27); use=FStar.RBSet.fst(92,26-92,27)
          (Valid
           ;; def=FStar.RBSet.fst(92,26-92,27); use=FStar.RBSet.fst(92,26-92,27)
           (Prims.op_Equals_Equals_Equals
            U_zero
            @x2
            x_f9b4393cc603a1faf096d292b75c2298_0
            @x4
            x_d23e9099c156b3cbafddff381d638d4e_2))
          ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(93,2-98,13)
          (Valid
           ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(93,2-98,13)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.RBSet.t @x2)
            (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
            @x1
            x_a643ace5f22500d63a37988e44d953c7_3))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_93a4f875d8d8353a123283a749fb626d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_93a4f875d8d8353a123283a749fb626d))
  :named refinement_interpretation_Tm_refine_93a4f875d8d8353a123283a749fb626d))
; haseq for Tm_refine_93a4f875d8d8353a123283a749fb626d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(92,14-98,13); use=FStar.RBSet.fst(92,14-98,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_93a4f875d8d8353a123283a749fb626d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.RBSet.t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_93a4f875d8d8353a123283a749fb626d @x0 @x1 @x2))))
    :qid haseqTm_refine_93a4f875d8d8353a123283a749fb626d))
  :named haseqTm_refine_93a4f875d8d8353a123283a749fb626d))
(declare-fun FStar.RBSet.mem (Term Term Term Term) Term)

; {| _: ord 'a |} -> x: 'a -> s: t 'a {_ << _ \/ _ === _ /\ (x << x \/ x === x /\ s << s)} -> bool
(declare-fun Tm_arrow_7be5affb8902aad6b23117a8a6225482 () Term)
; kinding_Tm_arrow_7be5affb8902aad6b23117a8a6225482
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_7be5affb8902aad6b23117a8a6225482 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_7be5affb8902aad6b23117a8a6225482))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(92,14-98,13); use=FStar.RBSet.fst(92,14-98,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_7be5affb8902aad6b23117a8a6225482)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_7be5affb8902aad6b23117a8a6225482))
    :qid FStar.RBSet_pre_typing_Tm_arrow_7be5affb8902aad6b23117a8a6225482))
  :named FStar.RBSet_pre_typing_Tm_arrow_7be5affb8902aad6b23117a8a6225482))
; interpretation_Tm_arrow_7be5affb8902aad6b23117a8a6225482
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(92,14-98,13); use=FStar.RBSet.fst(92,14-98,13)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_7be5affb8902aad6b23117a8a6225482)
     (and
      ;; def=FStar.RBSet.fst(92,14-98,13); use=FStar.RBSet.fst(92,14-98,13)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x3 @x1)
          (HasType @x4 (Tm_refine_93a4f875d8d8353a123283a749fb626d @x1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid FStar.RBSet_interpretation_Tm_arrow_7be5affb8902aad6b23117a8a6225482.1))
      (IsTotFun @x0)
      ;; def=FStar.RBSet.fst(92,14-98,13); use=FStar.RBSet.fst(92,14-98,13)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBSet_interpretation_Tm_arrow_7be5affb8902aad6b23117a8a6225482.2))
      ;; def=FStar.RBSet.fst(92,14-98,13); use=FStar.RBSet.fst(92,14-98,13)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBSet_interpretation_Tm_arrow_7be5affb8902aad6b23117a8a6225482.3))
      ;; def=FStar.RBSet.fst(92,14-98,13); use=FStar.RBSet.fst(92,14-98,13)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x3 @x1))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBSet_interpretation_Tm_arrow_7be5affb8902aad6b23117a8a6225482.4))))
    :pattern ((HasTypeZ @x0 Tm_arrow_7be5affb8902aad6b23117a8a6225482))
    :qid FStar.RBSet_interpretation_Tm_arrow_7be5affb8902aad6b23117a8a6225482))
  :named FStar.RBSet_interpretation_Tm_arrow_7be5affb8902aad6b23117a8a6225482))
(declare-fun FStar.RBSet.mem@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(92,8-92,11); use=FStar.RBSet.fst(92,8-92,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.mem@tok @x0) @x1) @x2) @x3)
     (FStar.RBSet.mem @x0 @x1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.mem@tok @x0) @x1) @x2) @x3))
    :qid token_correspondence_FStar.RBSet.mem))
  :named token_correspondence_FStar.RBSet.mem))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(92,8-92,11); use=FStar.RBSet.fst(92,8-92,11)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBSet.mem@tok Tm_arrow_7be5affb8902aad6b23117a8a6225482))
     ;; def=FStar.RBSet.fst(92,8-92,11); use=FStar.RBSet.fst(92,8-92,11)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.mem@tok @x1) @x2) @x3) @x4)
        (FStar.RBSet.mem @x1 @x2 @x3 @x4))
       :pattern ((FStar.RBSet.mem @x1 @x2 @x3 @x4))
       :qid function_token_typing_FStar.RBSet.mem.1)))
    :pattern ((ApplyTT @x0 FStar.RBSet.mem@tok))
    :qid function_token_typing_FStar.RBSet.mem))
  :named function_token_typing_FStar.RBSet.mem))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(92,8-92,11); use=FStar.RBSet.fst(92,8-92,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x2 @x0)
      (HasType @x3 (Tm_refine_93a4f875d8d8353a123283a749fb626d @x0 @x1 @x2)))
     (HasType (FStar.RBSet.mem @x0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.RBSet.mem @x0 @x1 @x2 @x3))
    :qid typing_FStar.RBSet.mem))
  :named typing_FStar.RBSet.mem))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(L? s) /\ ~(N? s) ==> Prims.l_False) /\
;   (~(L? s) ==>
;     (forall (b: FStar.RBSet.color) (b: FStar.RBSet.t 'a) (b: 'a) (b: FStar.RBSet.t 'a).
;         s == FStar.RBSet.N (b, b, b, b) ==>
;         (forall (k: Prims.pure_post Prims.bool).
;             (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;             (x <? b == true ==> _ << _ \/ (x << x \/ b << s)) /\
;             (~(x <? b = true) ==>
;               (forall (b: Prims.bool).
;                   x <? b == b ==>
;                   (forall (k: Prims.pure_post Prims.bool).
;                       (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;                       x >? b == true ==> _ << _ \/ (x << x \/ b << s)))))))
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
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(93,2-98,13)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(93,2-98,13)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(93,2-98,13)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(93,2-98,13)
      (and
       (implies
        ;; def=FStar.RBSet.fst(92,33-92,34); use=FStar.RBSet.fst(93,8-93,9)
        (and
         ;; def=FStar.RBSet.fst(92,33-92,34); use=FStar.RBSet.fst(93,8-93,9)
         (not
          ;; def=FStar.RBSet.fst(92,33-92,34); use=FStar.RBSet.fst(93,8-93,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_3)))
         ;; def=FStar.RBSet.fst(92,33-92,34); use=FStar.RBSet.fst(93,8-93,9)
         (not
          ;; def=FStar.RBSet.fst(92,33-92,34); use=FStar.RBSet.fst(93,8-93,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(93,2-98,13)
        (not
         ;; def=FStar.RBSet.fst(92,33-92,34); use=FStar.RBSet.fst(93,8-93,9)
         (BoxBool_proj_0
          (FStar.RBSet.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_a643ace5f22500d63a37988e44d953c7_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(93,2-98,13)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(93,2-98,13)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(93,2-98,13)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(93,2-98,13)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(92,33-95,18); use=FStar.RBSet.fst(93,8-95,18)
                     (=
                      x_a643ace5f22500d63a37988e44d953c7_3
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 (Prims.pure_post U_zero Prims.bool))
                        ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(93,2-98,13)
                        (forall ((@x6 Term))
                         (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(93,2-98,13)
                          (Valid
                           ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(93,2-98,13)
                           (ApplyTT @x5 @x6))
                          :pattern ((ApplyTT @x5 @x6))
                          :qid @query.7)))
                       ;; def=Prims.fst(355,2-355,39); use=FStar.RBSet.fst(93,2-98,13)
                       (and
                        (implies
                         ;; def=FStar.RBSet.fst(96,7-96,13); use=FStar.RBSet.fst(96,7-96,13)
                         (=
                          (FStar.Class.Ord.Raw.op_Less_Question
                           U_zero
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_d9583e64aa7f9ce262d15ee355506c4e_1
                           x_d23e9099c156b3cbafddff381d638d4e_2
                           @x3)
                          (BoxBool true))
                         ;; def=FStar.RBSet.fst(92,14-98,13); use=FStar.RBSet.fst(96,25-96,26)
                         (or
                          label_2
                          ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(96,25-96,26)
                          (Valid
                           ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(96,25-96,26)
                           (Prims.precedes
                            U_zero
                            U_zero
                            (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                            (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                            x_d9583e64aa7f9ce262d15ee355506c4e_1
                            x_d9583e64aa7f9ce262d15ee355506c4e_1))
                          ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(96,25-96,26)
                          (Valid
                           ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(96,25-96,26)
                           (Prims.precedes
                            U_zero
                            U_zero
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_d23e9099c156b3cbafddff381d638d4e_2
                            x_d23e9099c156b3cbafddff381d638d4e_2))
                          ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(96,25-96,26)
                          (Valid
                           ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(96,25-96,26)
                           (Prims.precedes
                            U_zero
                            U_zero
                            (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                            (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                            @x2
                            x_a643ace5f22500d63a37988e44d953c7_3))))
                        (implies
                         ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(93,2-98,13)
                         (not
                          ;; def=FStar.RBSet.fst(96,7-96,13); use=FStar.RBSet.fst(96,7-96,13)
                          (=
                           (FStar.Class.Ord.Raw.op_Less_Question
                            U_zero
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_d9583e64aa7f9ce262d15ee355506c4e_1
                            x_d23e9099c156b3cbafddff381d638d4e_2
                            @x3)
                           (BoxBool true)))
                         ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(93,2-98,13)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.bool)
                             ;; def=FStar.RBSet.fst(96,7-98,13); use=FStar.RBSet.fst(96,7-98,13)
                             (=
                              (FStar.Class.Ord.Raw.op_Less_Question
                               U_zero
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d9583e64aa7f9ce262d15ee355506c4e_1
                               x_d23e9099c156b3cbafddff381d638d4e_2
                               @x3)
                              @x6))
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 (Prims.pure_post U_zero Prims.bool))
                                ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(93,2-98,13)
                                (forall ((@x8 Term))
                                 (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(93,2-98,13)
                                  (Valid
                                   ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(93,2-98,13)
                                   (ApplyTT @x7 @x8))
                                  :pattern ((ApplyTT @x7 @x8))
                                  :qid @query.10))
                                ;; def=FStar.RBSet.fst(97,12-97,18); use=FStar.RBSet.fst(97,12-97,18)
                                (=
                                 (FStar.Class.Ord.Raw.op_Greater_Question
                                  U_zero
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_d9583e64aa7f9ce262d15ee355506c4e_1
                                  x_d23e9099c156b3cbafddff381d638d4e_2
                                  @x3)
                                 (BoxBool true)))
                               ;; def=FStar.RBSet.fst(92,14-98,13); use=FStar.RBSet.fst(97,30-97,31)
                               (or
                                label_3
                                ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(97,30-97,31)
                                (Valid
                                 ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(97,30-97,31)
                                 (Prims.precedes
                                  U_zero
                                  U_zero
                                  (FStar.Class.Ord.Raw.ord
                                   U_zero
                                   x_f9b4393cc603a1faf096d292b75c2298_0)
                                  (FStar.Class.Ord.Raw.ord
                                   U_zero
                                   x_f9b4393cc603a1faf096d292b75c2298_0)
                                  x_d9583e64aa7f9ce262d15ee355506c4e_1
                                  x_d9583e64aa7f9ce262d15ee355506c4e_1))
                                ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(97,30-97,31)
                                (Valid
                                 ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(97,30-97,31)
                                 (Prims.precedes
                                  U_zero
                                  U_zero
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_d23e9099c156b3cbafddff381d638d4e_2
                                  x_d23e9099c156b3cbafddff381d638d4e_2))
                                ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(97,30-97,31)
                                (Valid
                                 ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(97,30-97,31)
                                 (Prims.precedes
                                  U_zero
                                  U_zero
                                  (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                                  (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                                  @x4
                                  x_a643ace5f22500d63a37988e44d953c7_3))))
                              :qid @query.9)))
                           :qid @query.8)))))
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

; QUERY ID: (FStar.RBSet.mem, 1)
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
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(93,2-98,13)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(93,2-98,13)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(93,2-98,13)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(93,2-98,13)
      (and
       (implies
        ;; def=FStar.RBSet.fst(92,33-92,34); use=FStar.RBSet.fst(93,8-93,9)
        (and
         ;; def=FStar.RBSet.fst(92,33-92,34); use=FStar.RBSet.fst(93,8-93,9)
         (not
          ;; def=FStar.RBSet.fst(92,33-92,34); use=FStar.RBSet.fst(93,8-93,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_3)))
         ;; def=FStar.RBSet.fst(92,33-92,34); use=FStar.RBSet.fst(93,8-93,9)
         (not
          ;; def=FStar.RBSet.fst(92,33-92,34); use=FStar.RBSet.fst(93,8-93,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(93,2-98,13)
        (not
         ;; def=FStar.RBSet.fst(92,33-92,34); use=FStar.RBSet.fst(93,8-93,9)
         (BoxBool_proj_0
          (FStar.RBSet.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_a643ace5f22500d63a37988e44d953c7_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(93,2-98,13)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(93,2-98,13)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(93,2-98,13)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(93,2-98,13)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(92,33-95,18); use=FStar.RBSet.fst(93,8-95,18)
                     (=
                      x_a643ace5f22500d63a37988e44d953c7_3
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 (Prims.pure_post U_zero Prims.bool))
                        ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(93,2-98,13)
                        (forall ((@x6 Term))
                         (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(93,2-98,13)
                          (Valid
                           ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(93,2-98,13)
                           (ApplyTT @x5 @x6))
                          :pattern ((ApplyTT @x5 @x6))
                          :qid @query.7)))
                       ;; def=Prims.fst(355,2-355,39); use=FStar.RBSet.fst(93,2-98,13)
                       (and
                        (implies
                         ;; def=FStar.RBSet.fst(96,7-96,13); use=FStar.RBSet.fst(96,7-96,13)
                         (=
                          (FStar.Class.Ord.Raw.op_Less_Question
                           U_zero
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_d9583e64aa7f9ce262d15ee355506c4e_1
                           x_d23e9099c156b3cbafddff381d638d4e_2
                           @x3)
                          (BoxBool true))
                         ;; def=FStar.RBSet.fst(92,14-98,13); use=FStar.RBSet.fst(96,25-96,26)
                         (or
                          label_2
                          ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(96,25-96,26)
                          (Valid
                           ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(96,25-96,26)
                           (Prims.precedes
                            U_zero
                            U_zero
                            (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                            (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                            x_d9583e64aa7f9ce262d15ee355506c4e_1
                            x_d9583e64aa7f9ce262d15ee355506c4e_1))
                          ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(96,25-96,26)
                          (Valid
                           ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(96,25-96,26)
                           (Prims.precedes
                            U_zero
                            U_zero
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_d23e9099c156b3cbafddff381d638d4e_2
                            x_d23e9099c156b3cbafddff381d638d4e_2))
                          ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(96,25-96,26)
                          (Valid
                           ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(96,25-96,26)
                           (Prims.precedes
                            U_zero
                            U_zero
                            (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                            (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                            @x2
                            x_a643ace5f22500d63a37988e44d953c7_3))))
                        (implies
                         ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(93,2-98,13)
                         (not
                          ;; def=FStar.RBSet.fst(96,7-96,13); use=FStar.RBSet.fst(96,7-96,13)
                          (=
                           (FStar.Class.Ord.Raw.op_Less_Question
                            U_zero
                            x_f9b4393cc603a1faf096d292b75c2298_0
                            x_d9583e64aa7f9ce262d15ee355506c4e_1
                            x_d23e9099c156b3cbafddff381d638d4e_2
                            @x3)
                           (BoxBool true)))
                         ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(93,2-98,13)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.bool)
                             ;; def=FStar.RBSet.fst(96,7-98,13); use=FStar.RBSet.fst(96,7-98,13)
                             (=
                              (FStar.Class.Ord.Raw.op_Less_Question
                               U_zero
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d9583e64aa7f9ce262d15ee355506c4e_1
                               x_d23e9099c156b3cbafddff381d638d4e_2
                               @x3)
                              @x6))
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 (Prims.pure_post U_zero Prims.bool))
                                ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(93,2-98,13)
                                (forall ((@x8 Term))
                                 (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(93,2-98,13)
                                  (Valid
                                   ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(93,2-98,13)
                                   (ApplyTT @x7 @x8))
                                  :pattern ((ApplyTT @x7 @x8))
                                  :qid @query.10))
                                ;; def=FStar.RBSet.fst(97,12-97,18); use=FStar.RBSet.fst(97,12-97,18)
                                (=
                                 (FStar.Class.Ord.Raw.op_Greater_Question
                                  U_zero
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_d9583e64aa7f9ce262d15ee355506c4e_1
                                  x_d23e9099c156b3cbafddff381d638d4e_2
                                  @x3)
                                 (BoxBool true)))
                               ;; def=FStar.RBSet.fst(92,14-98,13); use=FStar.RBSet.fst(97,30-97,31)
                               (or
                                label_3
                                ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(97,30-97,31)
                                (Valid
                                 ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(97,30-97,31)
                                 (Prims.precedes
                                  U_zero
                                  U_zero
                                  (FStar.Class.Ord.Raw.ord
                                   U_zero
                                   x_f9b4393cc603a1faf096d292b75c2298_0)
                                  (FStar.Class.Ord.Raw.ord
                                   U_zero
                                   x_f9b4393cc603a1faf096d292b75c2298_0)
                                  x_d9583e64aa7f9ce262d15ee355506c4e_1
                                  x_d9583e64aa7f9ce262d15ee355506c4e_1))
                                ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(97,30-97,31)
                                (Valid
                                 ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(97,30-97,31)
                                 (Prims.precedes
                                  U_zero
                                  U_zero
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_f9b4393cc603a1faf096d292b75c2298_0
                                  x_d23e9099c156b3cbafddff381d638d4e_2
                                  x_d23e9099c156b3cbafddff381d638d4e_2))
                                ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(97,30-97,31)
                                (Valid
                                 ;; def=FStar.RBSet.fst(93,2-98,13); use=FStar.RBSet.fst(97,30-97,31)
                                 (Prims.precedes
                                  U_zero
                                  U_zero
                                  (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                                  (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                                  @x4
                                  x_a643ace5f22500d63a37988e44d953c7_3))))
                              :qid @query.9)))
                           :qid @query.8)))))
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

; QUERY ID: (FStar.RBSet.mem, 1)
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
; s : FStar.RBSet.t 'a (FStar.RBSet.t 'a)
(declare-fun x_a643ace5f22500d63a37988e44d953c7_1 () Term)
; binder_x_a643ace5f22500d63a37988e44d953c7_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_a643ace5f22500d63a37988e44d953c7_1
   (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_a643ace5f22500d63a37988e44d953c7_1))
(declare-fun Tm_refine_e12852618fc9a33e7c52ae00cb9e57bb (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(101,2-103,45)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_e12852618fc9a33e7c52ae00cb9e57bb @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e12852618fc9a33e7c52ae00cb9e57bb @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e12852618fc9a33e7c52ae00cb9e57bb))
  :named refinement_kinding_Tm_refine_e12852618fc9a33e7c52ae00cb9e57bb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(101,2-103,45)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e12852618fc9a33e7c52ae00cb9e57bb @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBSet.t @x2))
      ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(101,2-103,45)
      ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(101,2-103,45)
      (Valid
       ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(101,2-103,45)
       (Prims.precedes
        U_zero
        U_zero
        (FStar.RBSet.t @x2)
        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
        @x1
        x_a643ace5f22500d63a37988e44d953c7_1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e12852618fc9a33e7c52ae00cb9e57bb @x2)))
    :qid refinement_interpretation_Tm_refine_e12852618fc9a33e7c52ae00cb9e57bb))
  :named refinement_interpretation_Tm_refine_e12852618fc9a33e7c52ae00cb9e57bb))
; haseq for Tm_refine_e12852618fc9a33e7c52ae00cb9e57bb
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(101,2-103,45)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e12852618fc9a33e7c52ae00cb9e57bb @x0)))
     (Valid (Prims.hasEq U_zero (FStar.RBSet.t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e12852618fc9a33e7c52ae00cb9e57bb @x0))))
    :qid haseqTm_refine_e12852618fc9a33e7c52ae00cb9e57bb))
  :named haseqTm_refine_e12852618fc9a33e7c52ae00cb9e57bb))
(declare-fun FStar.RBSet.elems (Term Term) Term)

; s: t 'a {s << s} -> list 'a
(declare-fun Tm_arrow_0f386f4621396444571b97cc60974100 () Term)
; kinding_Tm_arrow_0f386f4621396444571b97cc60974100
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_0f386f4621396444571b97cc60974100 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_0f386f4621396444571b97cc60974100))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(100,8-103,45)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_0f386f4621396444571b97cc60974100)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_0f386f4621396444571b97cc60974100))
    :qid FStar.RBSet_pre_typing_Tm_arrow_0f386f4621396444571b97cc60974100))
  :named FStar.RBSet_pre_typing_Tm_arrow_0f386f4621396444571b97cc60974100))
; interpretation_Tm_arrow_0f386f4621396444571b97cc60974100
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(100,8-103,45)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_0f386f4621396444571b97cc60974100)
     (and
      ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(100,8-103,45)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_refine_e12852618fc9a33e7c52ae00cb9e57bb @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) (Prims.list U_zero @x1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBSet_interpretation_Tm_arrow_0f386f4621396444571b97cc60974100.1))
      (IsTotFun @x0)
      ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(100,8-103,45)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBSet_interpretation_Tm_arrow_0f386f4621396444571b97cc60974100.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_0f386f4621396444571b97cc60974100))
    :qid FStar.RBSet_interpretation_Tm_arrow_0f386f4621396444571b97cc60974100))
  :named FStar.RBSet_interpretation_Tm_arrow_0f386f4621396444571b97cc60974100))
(declare-fun FStar.RBSet.elems@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(100,8-100,13); use=FStar.RBSet.fst(100,8-100,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT FStar.RBSet.elems@tok @x0) @x1) (FStar.RBSet.elems @x0 @x1))
    :pattern ((ApplyTT (ApplyTT FStar.RBSet.elems@tok @x0) @x1))
    :qid token_correspondence_FStar.RBSet.elems))
  :named token_correspondence_FStar.RBSet.elems))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(100,8-100,13); use=FStar.RBSet.fst(100,8-100,13)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBSet.elems@tok Tm_arrow_0f386f4621396444571b97cc60974100))
     ;; def=FStar.RBSet.fst(100,8-100,13); use=FStar.RBSet.fst(100,8-100,13)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT FStar.RBSet.elems@tok @x1) @x2) (FStar.RBSet.elems @x1 @x2))
       :pattern ((FStar.RBSet.elems @x1 @x2))
       :qid function_token_typing_FStar.RBSet.elems.1)))
    :pattern ((ApplyTT @x0 FStar.RBSet.elems@tok))
    :qid function_token_typing_FStar.RBSet.elems))
  :named function_token_typing_FStar.RBSet.elems))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(100,8-100,13); use=FStar.RBSet.fst(100,8-100,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_refine_e12852618fc9a33e7c52ae00cb9e57bb @x0)))
     (HasType (FStar.RBSet.elems @x0 @x1) (Prims.list U_zero @x0)))
    :pattern ((FStar.RBSet.elems @x0 @x1))
    :qid typing_FStar.RBSet.elems))
  :named typing_FStar.RBSet.elems))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Prims.list 'a)).
;   (forall (x: Prims.list 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(L? s) /\ ~(N? s) ==> Prims.l_False) /\
;   (~(L? s) ==>
;     (forall (b: FStar.RBSet.color) (b: FStar.RBSet.t 'a) (b: 'a) (b: FStar.RBSet.t 'a).
;         s == FStar.RBSet.N (b, b, b, b) ==>
;         b << s /\
;         (forall (any_result: FStar.RBSet.t 'a).
;             b == any_result ==>
;             (forall (any_result: Prims.list 'a). FStar.RBSet.elems b == any_result ==> b << s))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec elems’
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
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(101,2-103,45)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(101,2-103,45)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(101,2-103,45)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(101,2-103,45)
      (and
       (implies
        ;; def=FStar.RBSet.fst(100,15-100,16); use=FStar.RBSet.fst(101,8-101,9)
        (and
         ;; def=FStar.RBSet.fst(100,15-100,16); use=FStar.RBSet.fst(101,8-101,9)
         (not
          ;; def=FStar.RBSet.fst(100,15-100,16); use=FStar.RBSet.fst(101,8-101,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_1)))
         ;; def=FStar.RBSet.fst(100,15-100,16); use=FStar.RBSet.fst(101,8-101,9)
         (not
          ;; def=FStar.RBSet.fst(100,15-100,16); use=FStar.RBSet.fst(101,8-101,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_1))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(101,2-103,45)
        (not
         ;; def=FStar.RBSet.fst(100,15-100,16); use=FStar.RBSet.fst(101,8-101,9)
         (BoxBool_proj_0
          (FStar.RBSet.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_a643ace5f22500d63a37988e44d953c7_1)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(101,2-103,45)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(101,2-103,45)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(101,2-103,45)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(101,2-103,45)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(100,15-103,18); use=FStar.RBSet.fst(101,8-103,18)
                     (=
                      x_a643ace5f22500d63a37988e44d953c7_1
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(101,2-103,45)
                    (and
                     ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(103,28-103,29)
                     (or
                      label_2
                      ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(103,28-103,29)
                      (Valid
                       ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(103,28-103,29)
                       (Prims.precedes
                        U_zero
                        U_zero
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x2
                        x_a643ace5f22500d63a37988e44d953c7_1)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(101,2-103,45)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                         ;; def=FStar.RBSet.fsti(45,11-45,12); use=FStar.RBSet.fst(101,2-103,45)
                         (= @x2 @x5))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(101,2-103,45)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (Prims.list U_zero x_f9b4393cc603a1faf096d292b75c2298_0))
                            ;; def=FStar.List.Tot.Base.fst(124,10-124,11); use=FStar.RBSet.fst(101,2-103,45)
                            (= (FStar.RBSet.elems x_f9b4393cc603a1faf096d292b75c2298_0 @x2) @x6))
                           ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(103,44-103,45)
                           (or
                            label_3
                            ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(103,44-103,45)
                            (Valid
                             ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(103,44-103,45)
                             (Prims.precedes
                              U_zero
                              U_zero
                              (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                              (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                              @x4
                              x_a643ace5f22500d63a37988e44d953c7_1))))
                          :qid @query.7)))
                       :qid @query.6))))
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

; QUERY ID: (FStar.RBSet.elems, 1)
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
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(101,2-103,45)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(101,2-103,45)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(101,2-103,45)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(101,2-103,45)
      (and
       (implies
        ;; def=FStar.RBSet.fst(100,15-100,16); use=FStar.RBSet.fst(101,8-101,9)
        (and
         ;; def=FStar.RBSet.fst(100,15-100,16); use=FStar.RBSet.fst(101,8-101,9)
         (not
          ;; def=FStar.RBSet.fst(100,15-100,16); use=FStar.RBSet.fst(101,8-101,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_1)))
         ;; def=FStar.RBSet.fst(100,15-100,16); use=FStar.RBSet.fst(101,8-101,9)
         (not
          ;; def=FStar.RBSet.fst(100,15-100,16); use=FStar.RBSet.fst(101,8-101,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_1))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(101,2-103,45)
        (not
         ;; def=FStar.RBSet.fst(100,15-100,16); use=FStar.RBSet.fst(101,8-101,9)
         (BoxBool_proj_0
          (FStar.RBSet.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_a643ace5f22500d63a37988e44d953c7_1)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(101,2-103,45)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(101,2-103,45)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(101,2-103,45)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(101,2-103,45)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(100,15-103,18); use=FStar.RBSet.fst(101,8-103,18)
                     (=
                      x_a643ace5f22500d63a37988e44d953c7_1
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(101,2-103,45)
                    (and
                     ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(103,28-103,29)
                     (or
                      label_2
                      ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(103,28-103,29)
                      (Valid
                       ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(103,28-103,29)
                       (Prims.precedes
                        U_zero
                        U_zero
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x2
                        x_a643ace5f22500d63a37988e44d953c7_1)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(101,2-103,45)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                         ;; def=FStar.RBSet.fsti(45,11-45,12); use=FStar.RBSet.fst(101,2-103,45)
                         (= @x2 @x5))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(101,2-103,45)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (Prims.list U_zero x_f9b4393cc603a1faf096d292b75c2298_0))
                            ;; def=FStar.List.Tot.Base.fst(124,10-124,11); use=FStar.RBSet.fst(101,2-103,45)
                            (= (FStar.RBSet.elems x_f9b4393cc603a1faf096d292b75c2298_0 @x2) @x6))
                           ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(103,44-103,45)
                           (or
                            label_3
                            ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(103,44-103,45)
                            (Valid
                             ;; def=FStar.RBSet.fst(101,2-103,45); use=FStar.RBSet.fst(103,44-103,45)
                             (Prims.precedes
                              U_zero
                              U_zero
                              (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                              (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                              @x4
                              x_a643ace5f22500d63a37988e44d953c7_1))))
                          :qid @query.7)))
                       :qid @query.6))))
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

; QUERY ID: (FStar.RBSet.elems, 1)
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
; uu___6 : FStar.Class.Ord.Raw.ord 'a (FStar.Class.Ord.Raw.ord 'a)
(declare-fun x_d9583e64aa7f9ce262d15ee355506c4e_1 () Term)
; binder_x_d9583e64aa7f9ce262d15ee355506c4e_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_d9583e64aa7f9ce262d15ee355506c4e_1
   (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_d9583e64aa7f9ce262d15ee355506c4e_1))
; s1 : FStar.RBSet.t 'a (FStar.RBSet.t 'a)
(declare-fun x_a643ace5f22500d63a37988e44d953c7_2 () Term)
; binder_x_a643ace5f22500d63a37988e44d953c7_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_a643ace5f22500d63a37988e44d953c7_2
   (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_a643ace5f22500d63a37988e44d953c7_2))
; s2 : FStar.RBSet.t 'a (FStar.RBSet.t 'a)
(declare-fun x_a643ace5f22500d63a37988e44d953c7_3 () Term)
; binder_x_a643ace5f22500d63a37988e44d953c7_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_a643ace5f22500d63a37988e44d953c7_3
   (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_a643ace5f22500d63a37988e44d953c7_3))
(declare-fun Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(109,16-112,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a))
  :named refinement_kinding_Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(109,16-112,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBSet.t @x2))
      ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(109,16-112,50)
      ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(109,16-112,50)
      (or
       ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(110,2-112,50)
       (Valid
        ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(110,2-112,50)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.Class.Ord.Raw.ord U_zero @x2)
         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
         @x3
         x_d9583e64aa7f9ce262d15ee355506c4e_1))
       ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(109,16-112,50)
       (and
        ;; def=FStar.RBSet.fst(109,16-109,23); use=FStar.RBSet.fst(109,16-109,23)
        (Valid
         ;; def=FStar.RBSet.fst(109,16-109,23); use=FStar.RBSet.fst(109,16-109,23)
         (Prims.op_Equals_Equals_Equals
          U_zero
          (FStar.Class.Ord.Raw.ord U_zero @x2)
          (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
          @x3
          x_d9583e64aa7f9ce262d15ee355506c4e_1))
        ;; def=FStar.RBSet.fst(109,28-112,50); use=FStar.RBSet.fst(109,28-112,50)
        (or
         ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(110,2-112,50)
         (Valid
          ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(110,2-112,50)
          (Prims.precedes
           U_zero
           U_zero
           (FStar.RBSet.t @x2)
           (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
           @x4
           x_a643ace5f22500d63a37988e44d953c7_2))
         ;; def=FStar.RBSet.fst(109,28-112,50); use=FStar.RBSet.fst(109,28-112,50)
         (and
          ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(109,28-109,30)
          (Valid
           ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(109,28-109,30)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (FStar.RBSet.t @x2)
            (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
            @x4
            x_a643ace5f22500d63a37988e44d953c7_2))
          ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(110,2-112,50)
          (Valid
           ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(110,2-112,50)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.RBSet.t @x2)
            (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
            @x1
            x_a643ace5f22500d63a37988e44d953c7_3))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a))
  :named refinement_interpretation_Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a))
; haseq for Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(109,16-112,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.RBSet.t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a @x0 @x1 @x2))))
    :qid haseqTm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a))
  :named haseqTm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a))
(declare-fun FStar.RBSet.union (Term Term Term Term) Term)

; {| _: ord 'a |} -> s1: t 'a -> s2: t 'a {_ << _ \/ _ === _ /\ (s1 << s1 \/ s1 === s1 /\ s2 << s2)}   -> t 'a
(declare-fun Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e () Term)
; kinding_Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(109,8-112,50)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e))
    :qid FStar.RBSet_pre_typing_Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e))
  :named FStar.RBSet_pre_typing_Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e))
; interpretation_Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(109,8-112,50)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e)
     (and
      ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(109,8-112,50)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x3 (FStar.RBSet.t @x1))
          (HasType @x4 (Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a @x1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) (FStar.RBSet.t @x1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid FStar.RBSet_interpretation_Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e.1))
      (IsTotFun @x0)
      ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(109,8-112,50)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBSet_interpretation_Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e.2))
      ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(109,8-112,50)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBSet_interpretation_Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e.3))
      ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(109,8-112,50)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x3 (FStar.RBSet.t @x1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBSet_interpretation_Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e.4))))
    :pattern ((HasTypeZ @x0 Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e))
    :qid FStar.RBSet_interpretation_Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e))
  :named FStar.RBSet_interpretation_Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e))
(declare-fun FStar.RBSet.union@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(109,8-109,13); use=FStar.RBSet.fst(109,8-109,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.union@tok @x0) @x1) @x2) @x3)
     (FStar.RBSet.union @x0 @x1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.union@tok @x0) @x1) @x2) @x3))
    :qid token_correspondence_FStar.RBSet.union))
  :named token_correspondence_FStar.RBSet.union))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(109,8-109,13); use=FStar.RBSet.fst(109,8-109,13)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBSet.union@tok Tm_arrow_a6b6d8f196e5be990b1ddd826ad2e54e))
     ;; def=FStar.RBSet.fst(109,8-109,13); use=FStar.RBSet.fst(109,8-109,13)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.union@tok @x1) @x2) @x3) @x4)
        (FStar.RBSet.union @x1 @x2 @x3 @x4))
       :pattern ((FStar.RBSet.union @x1 @x2 @x3 @x4))
       :qid function_token_typing_FStar.RBSet.union.1)))
    :pattern ((ApplyTT @x0 FStar.RBSet.union@tok))
    :qid function_token_typing_FStar.RBSet.union))
  :named function_token_typing_FStar.RBSet.union))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(109,8-109,13); use=FStar.RBSet.fst(109,8-109,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x2 (FStar.RBSet.t @x0))
      (HasType @x3 (Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a @x0 @x1 @x2)))
     (HasType (FStar.RBSet.union @x0 @x1 @x2 @x3) (FStar.RBSet.t @x0)))
    :pattern ((FStar.RBSet.union @x0 @x1 @x2 @x3))
    :qid typing_FStar.RBSet.union))
  :named typing_FStar.RBSet.union))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_dfe29b259329176198863330a5fe9392 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(112,31-112,36)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_dfe29b259329176198863330a5fe9392 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_dfe29b259329176198863330a5fe9392 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dfe29b259329176198863330a5fe9392))
  :named refinement_kinding_Tm_refine_dfe29b259329176198863330a5fe9392))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(112,31-112,36)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dfe29b259329176198863330a5fe9392 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
      ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(112,31-112,36)
      ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(112,31-112,36)
      (or
       ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,31-112,36)
       (Valid
        ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,31-112,36)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
         x_d9583e64aa7f9ce262d15ee355506c4e_1
         x_d9583e64aa7f9ce262d15ee355506c4e_1))
       ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,31-112,36)
       (Valid
        ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,31-112,36)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
         @x2
         x_a643ace5f22500d63a37988e44d953c7_2))
       ;; def=FStar.RBSet.fst(109,28-112,50); use=FStar.RBSet.fst(112,31-112,36)
       (and
        ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(112,31-112,36)
        (Valid
         ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(112,31-112,36)
         (Prims.op_Equals_Equals_Equals
          U_zero
          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
          @x2
          x_a643ace5f22500d63a37988e44d953c7_2))
        ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,31-112,36)
        (Valid
         ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,31-112,36)
         (Prims.precedes
          U_zero
          U_zero
          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
          @x1
          x_a643ace5f22500d63a37988e44d953c7_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dfe29b259329176198863330a5fe9392 @x2)))
    :qid refinement_interpretation_Tm_refine_dfe29b259329176198863330a5fe9392))
  :named refinement_interpretation_Tm_refine_dfe29b259329176198863330a5fe9392))
; haseq for Tm_refine_dfe29b259329176198863330a5fe9392
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(112,31-112,36)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_dfe29b259329176198863330a5fe9392 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_dfe29b259329176198863330a5fe9392 @x0))))
    :qid haseqTm_refine_dfe29b259329176198863330a5fe9392))
  :named haseqTm_refine_dfe29b259329176198863330a5fe9392))
; Encoding query formula : forall (k: Prims.pure_post (FStar.RBSet.t 'a)).
;   (forall (x: FStar.RBSet.t 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(L? s1) /\ ~(N? s1) ==> Prims.l_False) /\
;   (~(L? s1) ==>
;     (forall (b: FStar.RBSet.color) (b: FStar.RBSet.t 'a) (b: 'a) (b: FStar.RBSet.t 'a).
;         s1 == FStar.RBSet.N (b, b, b, b) ==>
;         (_ << _ \/ (b << s1 \/ b === s1 /\ FStar.RBSet.add b s2 << s2)) /\
;         (forall (return_val: s2: FStar.RBSet.t 'a {_ << _ \/ (b << s1 \/ b === s1 /\ s2 << s2)}).
;             return_val == FStar.RBSet.add b s2 ==>
;             (forall (any_result: FStar.RBSet.t 'a).
;                 FStar.RBSet.union b (FStar.RBSet.add b s2) == any_result ==>
;                 _ << _ \/ (b << s1 \/ b === s1 /\ FStar.RBSet.union b (FStar.RBSet.add b s2) << s2))
;         )))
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
       (HasType @x0 (Prims.pure_post U_zero (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(110,2-112,50)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(110,2-112,50)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(110,2-112,50)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(110,2-112,50)
      (and
       (implies
        ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(110,8-110,10)
        (and
         ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(110,8-110,10)
         (not
          ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(110,8-110,10)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_2)))
         ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(110,8-110,10)
         (not
          ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(110,8-110,10)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(110,2-112,50)
        (not
         ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(110,8-110,10)
         (BoxBool_proj_0
          (FStar.RBSet.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_a643ace5f22500d63a37988e44d953c7_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(110,2-112,50)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(110,2-112,50)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(110,2-112,50)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(110,2-112,50)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(109,28-112,18); use=FStar.RBSet.fst(110,8-112,18)
                     (=
                      x_a643ace5f22500d63a37988e44d953c7_2
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(110,2-112,50)
                    (and
                     ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(112,39-112,49)
                     (or
                      label_2
                      ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,39-112,49)
                      (Valid
                       ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,39-112,49)
                       (Prims.precedes
                        U_zero
                        U_zero
                        (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                        (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_d9583e64aa7f9ce262d15ee355506c4e_1
                        x_d9583e64aa7f9ce262d15ee355506c4e_1))
                      ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,39-112,49)
                      (Valid
                       ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,39-112,49)
                       (Prims.precedes
                        U_zero
                        U_zero
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x4
                        x_a643ace5f22500d63a37988e44d953c7_2))
                      ;; def=FStar.RBSet.fst(109,28-112,50); use=FStar.RBSet.fst(112,39-112,49)
                      (and
                       ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(112,39-112,49)
                       (Valid
                        ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(112,39-112,49)
                        (Prims.op_Equals_Equals_Equals
                         U_zero
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         @x4
                         x_a643ace5f22500d63a37988e44d953c7_2))
                       ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,39-112,49)
                       (Valid
                        ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,39-112,49)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.add
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_d9583e64aa7f9ce262d15ee355506c4e_1
                          @x3
                          x_a643ace5f22500d63a37988e44d953c7_3)
                         x_a643ace5f22500d63a37988e44d953c7_3))))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.RBSet.fst(110,2-112,50)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Tm_refine_dfe29b259329176198863330a5fe9392 @x4))
                         ;; def=Prims.fst(322,26-322,41); use=FStar.RBSet.fst(110,2-112,50)
                         (=
                          @x5
                          (FStar.RBSet.add
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_d9583e64aa7f9ce262d15ee355506c4e_1
                           @x3
                           x_a643ace5f22500d63a37988e44d953c7_3)))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(110,2-112,50)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                            ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(110,2-112,50)
                            (=
                             (FStar.RBSet.union
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_d9583e64aa7f9ce262d15ee355506c4e_1
                              @x4
                              (FStar.RBSet.add
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d9583e64aa7f9ce262d15ee355506c4e_1
                               @x3
                               x_a643ace5f22500d63a37988e44d953c7_3))
                             @x6))
                           ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(112,30-112,50)
                           (or
                            label_3
                            ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,30-112,50)
                            (Valid
                             ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,30-112,50)
                             (Prims.precedes
                              U_zero
                              U_zero
                              (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                              (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                              x_d9583e64aa7f9ce262d15ee355506c4e_1
                              x_d9583e64aa7f9ce262d15ee355506c4e_1))
                            ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,30-112,50)
                            (Valid
                             ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,30-112,50)
                             (Prims.precedes
                              U_zero
                              U_zero
                              (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                              (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                              @x2
                              x_a643ace5f22500d63a37988e44d953c7_2))
                            ;; def=FStar.RBSet.fst(109,28-112,50); use=FStar.RBSet.fst(112,30-112,50)
                            (and
                             ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(112,30-112,50)
                             (Valid
                              ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(112,30-112,50)
                              (Prims.op_Equals_Equals_Equals
                               U_zero
                               (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                               (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                               @x2
                               x_a643ace5f22500d63a37988e44d953c7_2))
                             ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,30-112,50)
                             (Valid
                              ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,30-112,50)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                               (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                               (FStar.RBSet.union
                                x_f9b4393cc603a1faf096d292b75c2298_0
                                x_d9583e64aa7f9ce262d15ee355506c4e_1
                                @x4
                                (FStar.RBSet.add
                                 x_f9b4393cc603a1faf096d292b75c2298_0
                                 x_d9583e64aa7f9ce262d15ee355506c4e_1
                                 @x3
                                 x_a643ace5f22500d63a37988e44d953c7_3))
                               x_a643ace5f22500d63a37988e44d953c7_3)))))
                          :qid @query.7)))
                       :qid @query.6))))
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

; QUERY ID: (FStar.RBSet.union, 1)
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
       (HasType @x0 (Prims.pure_post U_zero (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(110,2-112,50)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(110,2-112,50)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(110,2-112,50)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(110,2-112,50)
      (and
       (implies
        ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(110,8-110,10)
        (and
         ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(110,8-110,10)
         (not
          ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(110,8-110,10)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_2)))
         ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(110,8-110,10)
         (not
          ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(110,8-110,10)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(110,2-112,50)
        (not
         ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(110,8-110,10)
         (BoxBool_proj_0
          (FStar.RBSet.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_a643ace5f22500d63a37988e44d953c7_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(110,2-112,50)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(110,2-112,50)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(110,2-112,50)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(110,2-112,50)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(109,28-112,18); use=FStar.RBSet.fst(110,8-112,18)
                     (=
                      x_a643ace5f22500d63a37988e44d953c7_2
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(110,2-112,50)
                    (and
                     ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(112,39-112,49)
                     (or
                      label_2
                      ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,39-112,49)
                      (Valid
                       ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,39-112,49)
                       (Prims.precedes
                        U_zero
                        U_zero
                        (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                        (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_d9583e64aa7f9ce262d15ee355506c4e_1
                        x_d9583e64aa7f9ce262d15ee355506c4e_1))
                      ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,39-112,49)
                      (Valid
                       ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,39-112,49)
                       (Prims.precedes
                        U_zero
                        U_zero
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x4
                        x_a643ace5f22500d63a37988e44d953c7_2))
                      ;; def=FStar.RBSet.fst(109,28-112,50); use=FStar.RBSet.fst(112,39-112,49)
                      (and
                       ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(112,39-112,49)
                       (Valid
                        ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(112,39-112,49)
                        (Prims.op_Equals_Equals_Equals
                         U_zero
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         @x4
                         x_a643ace5f22500d63a37988e44d953c7_2))
                       ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,39-112,49)
                       (Valid
                        ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,39-112,49)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.add
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_d9583e64aa7f9ce262d15ee355506c4e_1
                          @x3
                          x_a643ace5f22500d63a37988e44d953c7_3)
                         x_a643ace5f22500d63a37988e44d953c7_3))))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.RBSet.fst(110,2-112,50)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Tm_refine_dfe29b259329176198863330a5fe9392 @x4))
                         ;; def=Prims.fst(322,26-322,41); use=FStar.RBSet.fst(110,2-112,50)
                         (=
                          @x5
                          (FStar.RBSet.add
                           x_f9b4393cc603a1faf096d292b75c2298_0
                           x_d9583e64aa7f9ce262d15ee355506c4e_1
                           @x3
                           x_a643ace5f22500d63a37988e44d953c7_3)))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(110,2-112,50)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                            ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(110,2-112,50)
                            (=
                             (FStar.RBSet.union
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_d9583e64aa7f9ce262d15ee355506c4e_1
                              @x4
                              (FStar.RBSet.add
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d9583e64aa7f9ce262d15ee355506c4e_1
                               @x3
                               x_a643ace5f22500d63a37988e44d953c7_3))
                             @x6))
                           ;; def=FStar.RBSet.fst(109,16-112,50); use=FStar.RBSet.fst(112,30-112,50)
                           (or
                            label_3
                            ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,30-112,50)
                            (Valid
                             ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,30-112,50)
                             (Prims.precedes
                              U_zero
                              U_zero
                              (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                              (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                              x_d9583e64aa7f9ce262d15ee355506c4e_1
                              x_d9583e64aa7f9ce262d15ee355506c4e_1))
                            ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,30-112,50)
                            (Valid
                             ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,30-112,50)
                             (Prims.precedes
                              U_zero
                              U_zero
                              (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                              (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                              @x2
                              x_a643ace5f22500d63a37988e44d953c7_2))
                            ;; def=FStar.RBSet.fst(109,28-112,50); use=FStar.RBSet.fst(112,30-112,50)
                            (and
                             ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(112,30-112,50)
                             (Valid
                              ;; def=FStar.RBSet.fst(109,28-109,30); use=FStar.RBSet.fst(112,30-112,50)
                              (Prims.op_Equals_Equals_Equals
                               U_zero
                               (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                               (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                               @x2
                               x_a643ace5f22500d63a37988e44d953c7_2))
                             ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,30-112,50)
                             (Valid
                              ;; def=FStar.RBSet.fst(110,2-112,50); use=FStar.RBSet.fst(112,30-112,50)
                              (Prims.precedes
                               U_zero
                               U_zero
                               (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                               (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                               (FStar.RBSet.union
                                x_f9b4393cc603a1faf096d292b75c2298_0
                                x_d9583e64aa7f9ce262d15ee355506c4e_1
                                @x4
                                (FStar.RBSet.add
                                 x_f9b4393cc603a1faf096d292b75c2298_0
                                 x_d9583e64aa7f9ce262d15ee355506c4e_1
                                 @x3
                                 x_a643ace5f22500d63a37988e44d953c7_3))
                               x_a643ace5f22500d63a37988e44d953c7_3)))))
                          :qid @query.7)))
                       :qid @query.6))))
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

; QUERY ID: (FStar.RBSet.union, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.RBSet.mem (Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.RBSet.mem.fuel_instrumented (Fuel Term Term Term Term) Term)
(declare-fun Prims.unit () Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.RBSet.mem; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(92,8-92,11); use=FStar.RBSet.fst(92,8-92,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.RBSet.mem @x0 @x1 @x2 @x3)
     (FStar.RBSet.mem.fuel_instrumented MaxFuel @x0 @x1 @x2 @x3))
    :pattern ((FStar.RBSet.mem @x0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.RBSet.mem.fuel_instrumented))
  :named @fuel_correspondence_FStar.RBSet.mem.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.RBSet.mem; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(92,8-92,11); use=FStar.RBSet.fst(92,8-92,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.RBSet.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4)
     (FStar.RBSet.mem.fuel_instrumented ZFuel @x1 @x2 @x3 @x4))
    :pattern ((FStar.RBSet.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.RBSet.mem.fuel_instrumented))
  :named @fuel_irrelevance_FStar.RBSet.mem.fuel_instrumented))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for fuel-instrumented recursive function: FStar.RBSet.mem
;;; Fact-ids: Name FStar.RBSet.mem; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(92,8-92,11); use=FStar.RBSet.fst(92,8-92,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
      (HasType @x3 @x1)
      (HasType @x4 (FStar.RBSet.t @x1)))
     (=
      (FStar.RBSet.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-FStar.RBSet.L @lb5)
        (BoxBool false)
        (ite
         (is-FStar.RBSet.N @lb5)
         (let
           ((@lb6
             (FStar.Class.Ord.Raw.op_Less_Question
              U_zero
              @x1
              @x2
              @x3
              (FStar.Pervasives.Native.Mktuple4_@_3 (FStar.RBSet.N_@_0 @lb5)))))
          (ite
           (= @lb6 (BoxBool true))
           (FStar.RBSet.mem.fuel_instrumented
            @u0
            @x1
            @x2
            @x3
            (FStar.Pervasives.Native.Mktuple4_@_2 (FStar.RBSet.N_@_0 @lb5)))
           (let
             ((@lb7
               (FStar.Class.Ord.Raw.op_Greater_Question
                U_zero
                @x1
                @x2
                @x3
                (FStar.Pervasives.Native.Mktuple4_@_3 (FStar.RBSet.N_@_0 @lb5)))))
            (ite
             (= @lb7 (BoxBool true))
             (FStar.RBSet.mem.fuel_instrumented
              @u0
              @x1
              @x2
              @x3
              (FStar.Pervasives.Native.Mktuple4_@_4 (FStar.RBSet.N_@_0 @lb5)))
             (BoxBool true)))))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.RBSet.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.RBSet.mem.fuel_instrumented))
  :named equation_with_fuel_FStar.RBSet.mem.fuel_instrumented))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.RBSet.mem; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(92,8-92,11); use=FStar.RBSet.fst(92,8-92,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
      (HasType @x3 @x1)
      (HasType @x4 (FStar.RBSet.t @x1)))
     (HasType (FStar.RBSet.mem.fuel_instrumented @u0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.RBSet.mem.fuel_instrumented @u0 @x1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.RBSet.mem.fuel_instrumented))
  :named token_correspondence_FStar.RBSet.mem.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.RBSet.mem; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(92,8-92,11); use=FStar.RBSet.fst(92,8-92,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x2 @x0)
      (HasType @x3 (FStar.RBSet.t @x0)))
     (HasType (FStar.RBSet.mem @x0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.RBSet.mem @x0 @x1 @x2 @x3))
    :qid typing_FStar.RBSet.mem))
  :named typing_FStar.RBSet.mem))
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
(declare-fun Tm_refine_15f630ecf9ac1850934fe50e419c59da (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(115,15-121,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_15f630ecf9ac1850934fe50e419c59da @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_15f630ecf9ac1850934fe50e419c59da @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_15f630ecf9ac1850934fe50e419c59da))
  :named refinement_kinding_Tm_refine_15f630ecf9ac1850934fe50e419c59da))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(115,15-121,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_15f630ecf9ac1850934fe50e419c59da @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBSet.t @x2))
      ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(115,15-121,28)
      ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(115,15-121,28)
      (or
       ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(116,4-121,28)
       (Valid
        ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(116,4-121,28)
        (Prims.precedes U_zero U_zero (FStar.RBSet.t @x2) (FStar.RBSet.t @x2) @x3 @x4))
       ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(115,15-121,28)
       (and
        ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(115,15-115,17)
        (Valid
         ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(115,15-115,17)
         (Prims.op_Equals_Equals_Equals U_zero (FStar.RBSet.t @x2) (FStar.RBSet.t @x2) @x3 @x4))
        ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(116,4-121,28)
        (Valid
         ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(116,4-121,28)
         (Prims.precedes U_zero U_zero (FStar.RBSet.t @x2) (FStar.RBSet.t @x2) @x1 @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_15f630ecf9ac1850934fe50e419c59da @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_15f630ecf9ac1850934fe50e419c59da))
  :named refinement_interpretation_Tm_refine_15f630ecf9ac1850934fe50e419c59da))
; haseq for Tm_refine_15f630ecf9ac1850934fe50e419c59da
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(115,15-121,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_15f630ecf9ac1850934fe50e419c59da @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (FStar.RBSet.t @x0))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_15f630ecf9ac1850934fe50e419c59da @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_15f630ecf9ac1850934fe50e419c59da))
  :named haseqTm_refine_15f630ecf9ac1850934fe50e419c59da))
; s1: t 'a -> acc: t 'a {s1 << s1 \/ s1 === s1 /\ acc << acc} -> t 'a
(declare-fun Tm_arrow_41e961e3ff7344be97443a16245b8cec (Term Term Term) Term)
; kinding_Tm_arrow_41e961e3ff7344be97443a16245b8cec
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(115,15-121,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_41e961e3ff7344be97443a16245b8cec @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_41e961e3ff7344be97443a16245b8cec @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_41e961e3ff7344be97443a16245b8cec))
  :named kinding_Tm_arrow_41e961e3ff7344be97443a16245b8cec))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(115,15-121,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_41e961e3ff7344be97443a16245b8cec @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_41e961e3ff7344be97443a16245b8cec @x2 @x3 @x4)))
    :qid FStar.RBSet_pre_typing_Tm_arrow_41e961e3ff7344be97443a16245b8cec))
  :named FStar.RBSet_pre_typing_Tm_arrow_41e961e3ff7344be97443a16245b8cec))
; interpretation_Tm_arrow_41e961e3ff7344be97443a16245b8cec
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(115,15-121,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_41e961e3ff7344be97443a16245b8cec @x1 @x2 @x3))
     (and
      ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(115,15-121,28)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.RBSet.t @x1))
          (HasType @x5 (Tm_refine_15f630ecf9ac1850934fe50e419c59da @x1 @x4 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) (FStar.RBSet.t @x1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.RBSet_interpretation_Tm_arrow_41e961e3ff7344be97443a16245b8cec.1))
      (IsTotFun @x0)
      ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(115,15-121,28)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (FStar.RBSet.t @x1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.RBSet_interpretation_Tm_arrow_41e961e3ff7344be97443a16245b8cec.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_41e961e3ff7344be97443a16245b8cec @x1 @x2 @x3)))
    :qid FStar.RBSet_interpretation_Tm_arrow_41e961e3ff7344be97443a16245b8cec))
  :named FStar.RBSet_interpretation_Tm_arrow_41e961e3ff7344be97443a16245b8cec))
; Encoding query formula : forall ('a: Type0)
;   (_: FStar.Class.Ord.Raw.ord 'a)
;   (s1: FStar.RBSet.t 'a)
;   (s2: FStar.RBSet.t 'a)
;   (s1: FStar.RBSet.t 'a)
;   (acc: FStar.RBSet.t 'a)
;   (aux:
;   (s1: FStar.RBSet.t 'a -> acc: FStar.RBSet.t 'a {s1 << s1 \/ s1 === s1 /\ acc << acc}
;       -> FStar.RBSet.t 'a)).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (FStar.RBSet.t 'a)).
;     (forall (x: FStar.RBSet.t 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;     (~(L? s1) /\ ~(N? s1) ==> Prims.l_False) /\
;     (~(L? s1) ==>
;       (forall (b: FStar.RBSet.color) (b: FStar.RBSet.t 'a) (b: 'a) (b: FStar.RBSet.t 'a).
;           s1 == FStar.RBSet.N (b, b, b, b) ==>
;           (forall (k: Prims.pure_post (FStar.RBSet.t 'a)).
;               (forall (x: FStar.RBSet.t 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;               (FStar.RBSet.mem b s2 == true ==>
;                 (b << s1 \/ b === s1 /\ acc << acc) /\
;                 (forall (any_result: FStar.RBSet.t 'a).
;                     acc == any_result ==>
;                     (forall (any_result: FStar.RBSet.t 'a).
;                         aux b acc == any_result ==> b << s1 \/ b === s1 /\ aux b acc << acc))) /\
;               (~(FStar.RBSet.mem b s2 = true) ==>
;                 (forall (b: Prims.bool).
;                     FStar.RBSet.mem b s2 == b ==>
;                     (b << s1 \/ b === s1 /\ acc << acc) /\
;                     (forall (any_result: FStar.RBSet.t 'a).
;                         acc == any_result ==>
;                         (forall (any_result: FStar.RBSet.t 'a).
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
       (HasType @x2 (FStar.RBSet.t @x0))
       (HasType @x3 (FStar.RBSet.t @x0))
       (HasType @x4 (FStar.RBSet.t @x0))
       (HasType @x5 (FStar.RBSet.t @x0))
       (HasType @x6 (Tm_arrow_41e961e3ff7344be97443a16245b8cec @x0 @x4 @x5)))
      ;; def=FStar.RBSet.fst(114,51-123,10); use=FStar.RBSet.fst(114,51-123,10)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero (FStar.RBSet.t @x0)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(116,4-121,28)
          (forall ((@x8 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(116,4-121,28)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(116,4-121,28)
             (ApplyTT @x7 @x8))
            :pattern ((ApplyTT @x7 @x8))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(116,4-121,28)
         (and
          (implies
           ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(116,10-116,12)
           (and
            ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(116,10-116,12)
            (not
             ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(116,10-116,12)
             (BoxBool_proj_0 (FStar.RBSet.uu___is_L @x0 @x4)))
            ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(116,10-116,12)
            (not
             ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(116,10-116,12)
             (BoxBool_proj_0 (FStar.RBSet.uu___is_N @x0 @x4))))
           label_1)
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(116,4-121,28)
           (not
            ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(116,10-116,12)
            (BoxBool_proj_0 (FStar.RBSet.uu___is_L @x0 @x4)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(116,4-121,28)
           (forall ((@x8 Term))
            (! (implies
              (HasType @x8 FStar.RBSet.color)
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(116,4-121,28)
              (forall ((@x9 Term))
               (! (implies
                 (HasType @x9 (FStar.RBSet.t @x0))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(116,4-121,28)
                 (forall ((@x10 Term))
                  (! (implies
                    (HasType @x10 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(116,4-121,28)
                    (forall ((@x11 Term))
                     (! (implies
                       (and
                        (HasType @x11 (FStar.RBSet.t @x0))
                        ;; def=FStar.RBSet.fst(115,15-118,20); use=FStar.RBSet.fst(116,10-118,20)
                        (=
                         @x4
                         (FStar.RBSet.N
                          @x0
                          (FStar.Pervasives.Native.Mktuple4
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBSet.color
                           (FStar.RBSet.t @x0)
                           @x0
                           (FStar.RBSet.t @x0)
                           @x8
                           @x9
                           @x10
                           @x11))))
                       ;; def=FStar.RBSet.fst(114,51-123,10); use=FStar.RBSet.fst(114,51-123,10)
                       (forall ((@x12 Term))
                        (! (implies
                          (and
                           (HasType @x12 (Prims.pure_post U_zero (FStar.RBSet.t @x0)))
                           ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(116,4-121,28)
                           (forall ((@x13 Term))
                            (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(116,4-121,28)
                             (Valid
                              ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(116,4-121,28)
                              (ApplyTT @x12 @x13))
                             :pattern ((ApplyTT @x12 @x13))
                             :qid @query.8)))
                          ;; def=Prims.fst(355,2-355,39); use=FStar.RBSet.fst(116,4-121,28)
                          (and
                           (implies
                            ;; def=FStar.RBSet.fst(119,9-119,17); use=FStar.RBSet.fst(119,9-119,17)
                            (= (FStar.RBSet.mem @x0 @x1 @x10 @x3) (BoxBool true))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(116,4-121,28)
                            (and
                             ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(120,31-120,34)
                             (or
                              label_2
                              ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(120,31-120,34)
                              (Valid
                               ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(120,31-120,34)
                               (Prims.precedes
                                U_zero
                                U_zero
                                (FStar.RBSet.t @x0)
                                (FStar.RBSet.t @x0)
                                @x11
                                @x4))
                              ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(120,31-120,34)
                              (and
                               ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(120,31-120,34)
                               (Valid
                                ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(120,31-120,34)
                                (Prims.op_Equals_Equals_Equals
                                 U_zero
                                 (FStar.RBSet.t @x0)
                                 (FStar.RBSet.t @x0)
                                 @x11
                                 @x4))
                               ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(120,31-120,34)
                               (Valid
                                ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(120,31-120,34)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 (FStar.RBSet.t @x0)
                                 (FStar.RBSet.t @x0)
                                 @x5
                                 @x5))))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(116,4-121,28)
                             (forall ((@x13 Term))
                              (! (implies
                                (and
                                 (HasType @x13 (FStar.RBSet.t @x0))
                                 ;; def=FStar.RBSet.fst(115,25-115,28); use=FStar.RBSet.fst(116,4-121,28)
                                 (= @x5 @x13))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(116,4-121,28)
                                (forall ((@x14 Term))
                                 (! (implies
                                   (and
                                    (HasType @x14 (FStar.RBSet.t @x0))
                                    ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(116,4-121,28)
                                    (= (ApplyTT (ApplyTT @x6 @x11) @x5) @x14))
                                   ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(120,24-120,35)
                                   (or
                                    label_3
                                    ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(120,24-120,35)
                                    (Valid
                                     ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(120,24-120,35)
                                     (Prims.precedes
                                      U_zero
                                      U_zero
                                      (FStar.RBSet.t @x0)
                                      (FStar.RBSet.t @x0)
                                      @x9
                                      @x4))
                                    ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(120,24-120,35)
                                    (and
                                     ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(120,24-120,35)
                                     (Valid
                                      ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(120,24-120,35)
                                      (Prims.op_Equals_Equals_Equals
                                       U_zero
                                       (FStar.RBSet.t @x0)
                                       (FStar.RBSet.t @x0)
                                       @x9
                                       @x4))
                                     ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(120,24-120,35)
                                     (Valid
                                      ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(120,24-120,35)
                                      (Prims.precedes
                                       U_zero
                                       U_zero
                                       (FStar.RBSet.t @x0)
                                       (FStar.RBSet.t @x0)
                                       (ApplyTT (ApplyTT @x6 @x11) @x5)
                                       @x5)))))
                                  :qid @query.10)))
                               :qid @query.9))))
                           (implies
                            ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(116,4-121,28)
                            (not
                             ;; def=FStar.RBSet.fst(119,9-119,17); use=FStar.RBSet.fst(119,9-119,17)
                             (= (FStar.RBSet.mem @x0 @x1 @x10 @x3) (BoxBool true)))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(116,4-121,28)
                            (forall ((@x13 Term))
                             (! (implies
                               (and
                                (HasType @x13 Prims.bool)
                                ;; def=FStar.RBSet.fst(119,9-121,28); use=FStar.RBSet.fst(119,9-121,28)
                                (= (FStar.RBSet.mem @x0 @x1 @x10 @x3) @x13))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(116,4-121,28)
                               (and
                                ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(121,24-121,27)
                                (or
                                 label_4
                                 ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(121,24-121,27)
                                 (Valid
                                  ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(121,24-121,27)
                                  (Prims.precedes
                                   U_zero
                                   U_zero
                                   (FStar.RBSet.t @x0)
                                   (FStar.RBSet.t @x0)
                                   @x11
                                   @x4))
                                 ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(121,24-121,27)
                                 (and
                                  ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(121,24-121,27)
                                  (Valid
                                   ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(121,24-121,27)
                                   (Prims.op_Equals_Equals_Equals
                                    U_zero
                                    (FStar.RBSet.t @x0)
                                    (FStar.RBSet.t @x0)
                                    @x11
                                    @x4))
                                  ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(121,24-121,27)
                                  (Valid
                                   ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(121,24-121,27)
                                   (Prims.precedes
                                    U_zero
                                    U_zero
                                    (FStar.RBSet.t @x0)
                                    (FStar.RBSet.t @x0)
                                    @x5
                                    @x5))))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(116,4-121,28)
                                (forall ((@x14 Term))
                                 (! (implies
                                   (and
                                    (HasType @x14 (FStar.RBSet.t @x0))
                                    ;; def=FStar.RBSet.fst(115,25-115,28); use=FStar.RBSet.fst(116,4-121,28)
                                    (= @x5 @x14))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(116,4-121,28)
                                   (forall ((@x15 Term))
                                    (! (implies
                                      (and
                                       (HasType @x15 (FStar.RBSet.t @x0))
                                       ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(116,4-121,28)
                                       (= (ApplyTT (ApplyTT @x6 @x11) @x5) @x15))
                                      ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(121,17-121,28)
                                      (or
                                       label_5
                                       ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(121,17-121,28)
                                       (Valid
                                        ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(121,17-121,28)
                                        (Prims.precedes
                                         U_zero
                                         U_zero
                                         (FStar.RBSet.t @x0)
                                         (FStar.RBSet.t @x0)
                                         @x9
                                         @x4))
                                       ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(121,17-121,28)
                                       (and
                                        ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(121,17-121,28)
                                        (Valid
                                         ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(121,17-121,28)
                                         (Prims.op_Equals_Equals_Equals
                                          U_zero
                                          (FStar.RBSet.t @x0)
                                          (FStar.RBSet.t @x0)
                                          @x9
                                          @x4))
                                        ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(121,17-121,28)
                                        (Valid
                                         ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(121,17-121,28)
                                         (Prims.precedes
                                          U_zero
                                          U_zero
                                          (FStar.RBSet.t @x0)
                                          (FStar.RBSet.t @x0)
                                          (ApplyTT (ApplyTT @x6 @x11) @x5)
                                          @x5)))))
                                     :qid @query.13)))
                                  :qid @query.12))))
                              :qid @query.11)))))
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

; QUERY ID: (FStar.RBSet.inter, 1)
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
       (HasType @x2 (FStar.RBSet.t @x0))
       (HasType @x3 (FStar.RBSet.t @x0))
       (HasType @x4 (FStar.RBSet.t @x0))
       (HasType @x5 (FStar.RBSet.t @x0))
       (HasType @x6 (Tm_arrow_41e961e3ff7344be97443a16245b8cec @x0 @x4 @x5)))
      ;; def=FStar.RBSet.fst(114,51-123,10); use=FStar.RBSet.fst(114,51-123,10)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero (FStar.RBSet.t @x0)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(116,4-121,28)
          (forall ((@x8 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(116,4-121,28)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(116,4-121,28)
             (ApplyTT @x7 @x8))
            :pattern ((ApplyTT @x7 @x8))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(116,4-121,28)
         (and
          (implies
           ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(116,10-116,12)
           (and
            ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(116,10-116,12)
            (not
             ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(116,10-116,12)
             (BoxBool_proj_0 (FStar.RBSet.uu___is_L @x0 @x4)))
            ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(116,10-116,12)
            (not
             ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(116,10-116,12)
             (BoxBool_proj_0 (FStar.RBSet.uu___is_N @x0 @x4))))
           label_1)
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(116,4-121,28)
           (not
            ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(116,10-116,12)
            (BoxBool_proj_0 (FStar.RBSet.uu___is_L @x0 @x4)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(116,4-121,28)
           (forall ((@x8 Term))
            (! (implies
              (HasType @x8 FStar.RBSet.color)
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(116,4-121,28)
              (forall ((@x9 Term))
               (! (implies
                 (HasType @x9 (FStar.RBSet.t @x0))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(116,4-121,28)
                 (forall ((@x10 Term))
                  (! (implies
                    (HasType @x10 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(116,4-121,28)
                    (forall ((@x11 Term))
                     (! (implies
                       (and
                        (HasType @x11 (FStar.RBSet.t @x0))
                        ;; def=FStar.RBSet.fst(115,15-118,20); use=FStar.RBSet.fst(116,10-118,20)
                        (=
                         @x4
                         (FStar.RBSet.N
                          @x0
                          (FStar.Pervasives.Native.Mktuple4
                           U_zero
                           U_zero
                           U_zero
                           U_zero
                           FStar.RBSet.color
                           (FStar.RBSet.t @x0)
                           @x0
                           (FStar.RBSet.t @x0)
                           @x8
                           @x9
                           @x10
                           @x11))))
                       ;; def=FStar.RBSet.fst(114,51-123,10); use=FStar.RBSet.fst(114,51-123,10)
                       (forall ((@x12 Term))
                        (! (implies
                          (and
                           (HasType @x12 (Prims.pure_post U_zero (FStar.RBSet.t @x0)))
                           ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(116,4-121,28)
                           (forall ((@x13 Term))
                            (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(116,4-121,28)
                             (Valid
                              ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(116,4-121,28)
                              (ApplyTT @x12 @x13))
                             :pattern ((ApplyTT @x12 @x13))
                             :qid @query.8)))
                          ;; def=Prims.fst(355,2-355,39); use=FStar.RBSet.fst(116,4-121,28)
                          (and
                           (implies
                            ;; def=FStar.RBSet.fst(119,9-119,17); use=FStar.RBSet.fst(119,9-119,17)
                            (= (FStar.RBSet.mem @x0 @x1 @x10 @x3) (BoxBool true))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(116,4-121,28)
                            (and
                             ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(120,31-120,34)
                             (or
                              label_2
                              ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(120,31-120,34)
                              (Valid
                               ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(120,31-120,34)
                               (Prims.precedes
                                U_zero
                                U_zero
                                (FStar.RBSet.t @x0)
                                (FStar.RBSet.t @x0)
                                @x11
                                @x4))
                              ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(120,31-120,34)
                              (and
                               ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(120,31-120,34)
                               (Valid
                                ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(120,31-120,34)
                                (Prims.op_Equals_Equals_Equals
                                 U_zero
                                 (FStar.RBSet.t @x0)
                                 (FStar.RBSet.t @x0)
                                 @x11
                                 @x4))
                               ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(120,31-120,34)
                               (Valid
                                ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(120,31-120,34)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 (FStar.RBSet.t @x0)
                                 (FStar.RBSet.t @x0)
                                 @x5
                                 @x5))))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(116,4-121,28)
                             (forall ((@x13 Term))
                              (! (implies
                                (and
                                 (HasType @x13 (FStar.RBSet.t @x0))
                                 ;; def=FStar.RBSet.fst(115,25-115,28); use=FStar.RBSet.fst(116,4-121,28)
                                 (= @x5 @x13))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(116,4-121,28)
                                (forall ((@x14 Term))
                                 (! (implies
                                   (and
                                    (HasType @x14 (FStar.RBSet.t @x0))
                                    ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(116,4-121,28)
                                    (= (ApplyTT (ApplyTT @x6 @x11) @x5) @x14))
                                   ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(120,24-120,35)
                                   (or
                                    label_3
                                    ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(120,24-120,35)
                                    (Valid
                                     ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(120,24-120,35)
                                     (Prims.precedes
                                      U_zero
                                      U_zero
                                      (FStar.RBSet.t @x0)
                                      (FStar.RBSet.t @x0)
                                      @x9
                                      @x4))
                                    ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(120,24-120,35)
                                    (and
                                     ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(120,24-120,35)
                                     (Valid
                                      ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(120,24-120,35)
                                      (Prims.op_Equals_Equals_Equals
                                       U_zero
                                       (FStar.RBSet.t @x0)
                                       (FStar.RBSet.t @x0)
                                       @x9
                                       @x4))
                                     ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(120,24-120,35)
                                     (Valid
                                      ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(120,24-120,35)
                                      (Prims.precedes
                                       U_zero
                                       U_zero
                                       (FStar.RBSet.t @x0)
                                       (FStar.RBSet.t @x0)
                                       (ApplyTT (ApplyTT @x6 @x11) @x5)
                                       @x5)))))
                                  :qid @query.10)))
                               :qid @query.9))))
                           (implies
                            ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(116,4-121,28)
                            (not
                             ;; def=FStar.RBSet.fst(119,9-119,17); use=FStar.RBSet.fst(119,9-119,17)
                             (= (FStar.RBSet.mem @x0 @x1 @x10 @x3) (BoxBool true)))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(116,4-121,28)
                            (forall ((@x13 Term))
                             (! (implies
                               (and
                                (HasType @x13 Prims.bool)
                                ;; def=FStar.RBSet.fst(119,9-121,28); use=FStar.RBSet.fst(119,9-121,28)
                                (= (FStar.RBSet.mem @x0 @x1 @x10 @x3) @x13))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(116,4-121,28)
                               (and
                                ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(121,24-121,27)
                                (or
                                 label_4
                                 ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(121,24-121,27)
                                 (Valid
                                  ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(121,24-121,27)
                                  (Prims.precedes
                                   U_zero
                                   U_zero
                                   (FStar.RBSet.t @x0)
                                   (FStar.RBSet.t @x0)
                                   @x11
                                   @x4))
                                 ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(121,24-121,27)
                                 (and
                                  ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(121,24-121,27)
                                  (Valid
                                   ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(121,24-121,27)
                                   (Prims.op_Equals_Equals_Equals
                                    U_zero
                                    (FStar.RBSet.t @x0)
                                    (FStar.RBSet.t @x0)
                                    @x11
                                    @x4))
                                  ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(121,24-121,27)
                                  (Valid
                                   ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(121,24-121,27)
                                   (Prims.precedes
                                    U_zero
                                    U_zero
                                    (FStar.RBSet.t @x0)
                                    (FStar.RBSet.t @x0)
                                    @x5
                                    @x5))))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(116,4-121,28)
                                (forall ((@x14 Term))
                                 (! (implies
                                   (and
                                    (HasType @x14 (FStar.RBSet.t @x0))
                                    ;; def=FStar.RBSet.fst(115,25-115,28); use=FStar.RBSet.fst(116,4-121,28)
                                    (= @x5 @x14))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(116,4-121,28)
                                   (forall ((@x15 Term))
                                    (! (implies
                                      (and
                                       (HasType @x15 (FStar.RBSet.t @x0))
                                       ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(116,4-121,28)
                                       (= (ApplyTT (ApplyTT @x6 @x11) @x5) @x15))
                                      ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(121,17-121,28)
                                      (or
                                       label_5
                                       ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(121,17-121,28)
                                       (Valid
                                        ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(121,17-121,28)
                                        (Prims.precedes
                                         U_zero
                                         U_zero
                                         (FStar.RBSet.t @x0)
                                         (FStar.RBSet.t @x0)
                                         @x9
                                         @x4))
                                       ;; def=FStar.RBSet.fst(115,15-121,28); use=FStar.RBSet.fst(121,17-121,28)
                                       (and
                                        ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(121,17-121,28)
                                        (Valid
                                         ;; def=FStar.RBSet.fst(115,15-115,17); use=FStar.RBSet.fst(121,17-121,28)
                                         (Prims.op_Equals_Equals_Equals
                                          U_zero
                                          (FStar.RBSet.t @x0)
                                          (FStar.RBSet.t @x0)
                                          @x9
                                          @x4))
                                        ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(121,17-121,28)
                                        (Valid
                                         ;; def=FStar.RBSet.fst(116,4-121,28); use=FStar.RBSet.fst(121,17-121,28)
                                         (Prims.precedes
                                          U_zero
                                          U_zero
                                          (FStar.RBSet.t @x0)
                                          (FStar.RBSet.t @x0)
                                          (ApplyTT (ApplyTT @x6 @x11) @x5)
                                          @x5)))))
                                     :qid @query.13)))
                                  :qid @query.12))))
                              :qid @query.11)))))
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

; QUERY ID: (FStar.RBSet.inter, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.RBSet.extract_min (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.RBSet.extract_min.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.RBSet.remove (Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.RBSet.remove.fuel_instrumented (Fuel Term Term Term Term) Term)
(declare-fun Tm_refine_4ff4a7a9357d4adc370fb738ba163391 (Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.RBSet.extract_min; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(68,8-68,19); use=FStar.RBSet.fst(68,8-68,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.RBSet.extract_min @x0 @x1 @x2)
     (FStar.RBSet.extract_min.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.RBSet.extract_min @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.RBSet.extract_min.fuel_instrumented))
  :named @fuel_correspondence_FStar.RBSet.extract_min.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.RBSet.remove; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(78,8-78,14); use=FStar.RBSet.fst(78,8-78,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.RBSet.remove @x0 @x1 @x2 @x3)
     (FStar.RBSet.remove.fuel_instrumented MaxFuel @x0 @x1 @x2 @x3))
    :pattern ((FStar.RBSet.remove @x0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.RBSet.remove.fuel_instrumented))
  :named @fuel_correspondence_FStar.RBSet.remove.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.RBSet.extract_min; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(68,8-68,19); use=FStar.RBSet.fst(68,8-68,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.RBSet.extract_min.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.RBSet.extract_min.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.RBSet.extract_min.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.RBSet.extract_min.fuel_instrumented))
  :named @fuel_irrelevance_FStar.RBSet.extract_min.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.RBSet.remove; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(78,8-78,14); use=FStar.RBSet.fst(78,8-78,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.RBSet.remove.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4)
     (FStar.RBSet.remove.fuel_instrumented ZFuel @x1 @x2 @x3 @x4))
    :pattern ((FStar.RBSet.remove.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.RBSet.remove.fuel_instrumented))
  :named @fuel_irrelevance_FStar.RBSet.remove.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.RBSet.extract_min
;;; Fact-ids: Name FStar.RBSet.extract_min; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(68,8-68,19); use=FStar.RBSet.fst(68,8-68,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
      (HasType @x3 (Tm_refine_4ff4a7a9357d4adc370fb738ba163391 @x1)))
     (=
      (FStar.RBSet.extract_min.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (and
         (is-FStar.RBSet.N @lb4)
         (is-FStar.RBSet.L (FStar.Pervasives.Native.Mktuple4_@_2 (FStar.RBSet.N_@_0 @lb4))))
        (FStar.Pervasives.Native.Mktuple2
         U_zero
         U_zero
         (FStar.RBSet.t @x1)
         @x1
         (FStar.Pervasives.Native.Mktuple4_@_4 (FStar.RBSet.N_@_0 @lb4))
         (FStar.Pervasives.Native.Mktuple4_@_3 (FStar.RBSet.N_@_0 @lb4)))
        (ite
         (is-FStar.RBSet.N @lb4)
         (let
           ((@lb5
             (FStar.RBSet.extract_min.fuel_instrumented
              @u0
              @x1
              @x2
              (FStar.Pervasives.Native.Mktuple4_@_2 (FStar.RBSet.N_@_0 @lb4)))))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.RBSet.t @x1)
           @x1
           (FStar.RBSet.balance
            @x1
            (FStar.Pervasives.Native.Mktuple4_@_1 (FStar.RBSet.N_@_0 @lb4))
            (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)
            (FStar.Pervasives.Native.Mktuple4_@_3 (FStar.RBSet.N_@_0 @lb4))
            (FStar.Pervasives.Native.Mktuple4_@_4 (FStar.RBSet.N_@_0 @lb4)))
           (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.RBSet.extract_min.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.RBSet.extract_min.fuel_instrumented))
  :named equation_with_fuel_FStar.RBSet.extract_min.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.RBSet.remove
;;; Fact-ids: Name FStar.RBSet.remove; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(78,8-78,14); use=FStar.RBSet.fst(78,8-78,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
      (HasType @x3 @x1)
      (HasType @x4 (FStar.RBSet.t @x1)))
     (=
      (FStar.RBSet.remove.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-FStar.RBSet.L @lb5)
        (FStar.RBSet.L @x1)
        (ite
         (is-FStar.RBSet.N @lb5)
         (let
           ((@lb6
             (FStar.Class.Ord.Raw.op_Less_Question
              U_zero
              @x1
              @x2
              @x3
              (FStar.Pervasives.Native.Mktuple4_@_3 (FStar.RBSet.N_@_0 @lb5)))))
          (ite
           (= @lb6 (BoxBool true))
           (FStar.RBSet.balance
            @x1
            (FStar.Pervasives.Native.Mktuple4_@_1 (FStar.RBSet.N_@_0 @lb5))
            (FStar.RBSet.remove.fuel_instrumented
             @u0
             @x1
             @x2
             @x3
             (FStar.Pervasives.Native.Mktuple4_@_2 (FStar.RBSet.N_@_0 @lb5)))
            (FStar.Pervasives.Native.Mktuple4_@_3 (FStar.RBSet.N_@_0 @lb5))
            (FStar.Pervasives.Native.Mktuple4_@_4 (FStar.RBSet.N_@_0 @lb5)))
           (let
             ((@lb7
               (FStar.Class.Ord.Raw.op_Greater_Question
                U_zero
                @x1
                @x2
                @x3
                (FStar.Pervasives.Native.Mktuple4_@_3 (FStar.RBSet.N_@_0 @lb5)))))
            (ite
             (= @lb7 (BoxBool true))
             (FStar.RBSet.balance
              @x1
              (FStar.Pervasives.Native.Mktuple4_@_1 (FStar.RBSet.N_@_0 @lb5))
              (FStar.Pervasives.Native.Mktuple4_@_2 (FStar.RBSet.N_@_0 @lb5))
              (FStar.Pervasives.Native.Mktuple4_@_3 (FStar.RBSet.N_@_0 @lb5))
              (FStar.RBSet.remove.fuel_instrumented
               @u0
               @x1
               @x2
               @x3
               (FStar.Pervasives.Native.Mktuple4_@_4 (FStar.RBSet.N_@_0 @lb5))))
             (let
               ((@lb8
                 (FStar.RBSet.uu___is_L
                  @x1
                  (FStar.Pervasives.Native.Mktuple4_@_4 (FStar.RBSet.N_@_0 @lb5)))))
              (ite
               (= @lb8 (BoxBool true))
               (FStar.Pervasives.Native.Mktuple4_@_2 (FStar.RBSet.N_@_0 @lb5))
               (let
                 ((@lb9
                   (FStar.RBSet.extract_min
                    @x1
                    @x2
                    (FStar.Pervasives.Native.Mktuple4_@_4 (FStar.RBSet.N_@_0 @lb5)))))
                (FStar.RBSet.balance
                 @x1
                 (FStar.Pervasives.Native.Mktuple4_@_1 (FStar.RBSet.N_@_0 @lb5))
                 (FStar.Pervasives.Native.Mktuple4_@_2 (FStar.RBSet.N_@_0 @lb5))
                 (FStar.Pervasives.Native.Mktuple2_@_2 @lb9)
                 (FStar.Pervasives.Native.Mktuple2_@_1 @lb9)))))))))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.RBSet.remove.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.RBSet.remove.fuel_instrumented))
  :named equation_with_fuel_FStar.RBSet.remove.fuel_instrumented))
; haseq for Tm_refine_4ff4a7a9357d4adc370fb738ba163391
;;; Fact-ids: Name FStar.RBSet.extract_min; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(68,35-68,62); use=FStar.RBSet.fst(68,35-68,62)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4ff4a7a9357d4adc370fb738ba163391 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.RBSet.t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4ff4a7a9357d4adc370fb738ba163391 @x0))))
    :qid haseqTm_refine_4ff4a7a9357d4adc370fb738ba163391))
  :named haseqTm_refine_4ff4a7a9357d4adc370fb738ba163391))
; refinement_interpretation
;;; Fact-ids: Name FStar.RBSet.extract_min; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(68,35-68,62); use=FStar.RBSet.fst(68,35-68,62)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4ff4a7a9357d4adc370fb738ba163391 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBSet.t @x2))
      (not (BoxBool_proj_0 (FStar.RBSet.is_empty @x2 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4ff4a7a9357d4adc370fb738ba163391 @x2)))
    :qid refinement_interpretation_Tm_refine_4ff4a7a9357d4adc370fb738ba163391))
  :named refinement_interpretation_Tm_refine_4ff4a7a9357d4adc370fb738ba163391))
; refinement kinding
;;; Fact-ids: Name FStar.RBSet.extract_min; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(68,35-68,62); use=FStar.RBSet.fst(68,35-68,62)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_4ff4a7a9357d4adc370fb738ba163391 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4ff4a7a9357d4adc370fb738ba163391 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4ff4a7a9357d4adc370fb738ba163391))
  :named refinement_kinding_Tm_refine_4ff4a7a9357d4adc370fb738ba163391))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.RBSet.extract_min; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(68,8-68,19); use=FStar.RBSet.fst(68,8-68,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
      (HasType @x3 (Tm_refine_4ff4a7a9357d4adc370fb738ba163391 @x1)))
     (HasType
      (FStar.RBSet.extract_min.fuel_instrumented @u0 @x1 @x2 @x3)
      (FStar.Pervasives.Native.tuple2 U_zero U_zero (FStar.RBSet.t @x1) @x1)))
    :pattern ((FStar.RBSet.extract_min.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.RBSet.extract_min.fuel_instrumented))
  :named token_correspondence_FStar.RBSet.extract_min.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.RBSet.remove; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(78,8-78,14); use=FStar.RBSet.fst(78,8-78,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type U_zero))
      (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
      (HasType @x3 @x1)
      (HasType @x4 (FStar.RBSet.t @x1)))
     (HasType (FStar.RBSet.remove.fuel_instrumented @u0 @x1 @x2 @x3 @x4) (FStar.RBSet.t @x1)))
    :pattern ((FStar.RBSet.remove.fuel_instrumented @u0 @x1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.RBSet.remove.fuel_instrumented))
  :named token_correspondence_FStar.RBSet.remove.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.RBSet.extract_min; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(68,8-68,19); use=FStar.RBSet.fst(68,8-68,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x2 (Tm_refine_4ff4a7a9357d4adc370fb738ba163391 @x0)))
     (HasType
      (FStar.RBSet.extract_min @x0 @x1 @x2)
      (FStar.Pervasives.Native.tuple2 U_zero U_zero (FStar.RBSet.t @x0) @x0)))
    :pattern ((FStar.RBSet.extract_min @x0 @x1 @x2))
    :qid typing_FStar.RBSet.extract_min))
  :named typing_FStar.RBSet.extract_min))
; free var typing
;;; Fact-ids: Name FStar.RBSet.remove; Namespace FStar.RBSet
(assert
 (! ;; def=FStar.RBSet.fst(78,8-78,14); use=FStar.RBSet.fst(78,8-78,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x2 @x0)
      (HasType @x3 (FStar.RBSet.t @x0)))
     (HasType (FStar.RBSet.remove @x0 @x1 @x2 @x3) (FStar.RBSet.t @x0)))
    :pattern ((FStar.RBSet.remove @x0 @x1 @x2 @x3))
    :qid typing_FStar.RBSet.remove))
  :named typing_FStar.RBSet.remove))
(push) ;; push{1
; 'a : Type0 (Type0)
(declare-fun x_f9b4393cc603a1faf096d292b75c2298_0 () Term)
; binder_x_f9b4393cc603a1faf096d292b75c2298_0
;;; Fact-ids: 
(assert
 (! (HasType x_f9b4393cc603a1faf096d292b75c2298_0 (Tm_type U_zero))
  :named binder_x_f9b4393cc603a1faf096d292b75c2298_0))
; uu___8 : FStar.Class.Ord.Raw.ord 'a (FStar.Class.Ord.Raw.ord 'a)
(declare-fun x_d9583e64aa7f9ce262d15ee355506c4e_1 () Term)
; binder_x_d9583e64aa7f9ce262d15ee355506c4e_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_d9583e64aa7f9ce262d15ee355506c4e_1
   (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_d9583e64aa7f9ce262d15ee355506c4e_1))
; s1 : FStar.RBSet.t 'a (FStar.RBSet.t 'a)
(declare-fun x_a643ace5f22500d63a37988e44d953c7_2 () Term)
; binder_x_a643ace5f22500d63a37988e44d953c7_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_a643ace5f22500d63a37988e44d953c7_2
   (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_a643ace5f22500d63a37988e44d953c7_2))
; s2 : FStar.RBSet.t 'a (FStar.RBSet.t 'a)
(declare-fun x_a643ace5f22500d63a37988e44d953c7_3 () Term)
; binder_x_a643ace5f22500d63a37988e44d953c7_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_a643ace5f22500d63a37988e44d953c7_3
   (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_a643ace5f22500d63a37988e44d953c7_3))
(declare-fun Tm_refine_1f39d2651de670a18f2533caf1dba3d4 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(126,2-128,51)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_1f39d2651de670a18f2533caf1dba3d4 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1f39d2651de670a18f2533caf1dba3d4 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1f39d2651de670a18f2533caf1dba3d4))
  :named refinement_kinding_Tm_refine_1f39d2651de670a18f2533caf1dba3d4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(126,2-128,51)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1f39d2651de670a18f2533caf1dba3d4 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBSet.t @x2))
      ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(126,2-128,51)
      ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(126,2-128,51)
      (Valid
       ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(126,2-128,51)
       (Prims.precedes
        U_zero
        U_zero
        (FStar.RBSet.t @x2)
        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
        @x1
        x_a643ace5f22500d63a37988e44d953c7_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1f39d2651de670a18f2533caf1dba3d4 @x2)))
    :qid refinement_interpretation_Tm_refine_1f39d2651de670a18f2533caf1dba3d4))
  :named refinement_interpretation_Tm_refine_1f39d2651de670a18f2533caf1dba3d4))
; haseq for Tm_refine_1f39d2651de670a18f2533caf1dba3d4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(126,2-128,51)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1f39d2651de670a18f2533caf1dba3d4 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.RBSet.t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1f39d2651de670a18f2533caf1dba3d4 @x0))))
    :qid haseqTm_refine_1f39d2651de670a18f2533caf1dba3d4))
  :named haseqTm_refine_1f39d2651de670a18f2533caf1dba3d4))
(declare-fun FStar.RBSet.diff (Term Term Term Term) Term)

; {| _: ord 'a |} -> s1: t 'a -> s2: t 'a {s2 << s2} -> Tot (t 'a)
(declare-fun Tm_arrow_da02957557c700add6f4a92abf277d27 () Term)
; kinding_Tm_arrow_da02957557c700add6f4a92abf277d27
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_da02957557c700add6f4a92abf277d27 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_da02957557c700add6f4a92abf277d27))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(125,8-128,51)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_da02957557c700add6f4a92abf277d27)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_da02957557c700add6f4a92abf277d27))
    :qid FStar.RBSet_pre_typing_Tm_arrow_da02957557c700add6f4a92abf277d27))
  :named FStar.RBSet_pre_typing_Tm_arrow_da02957557c700add6f4a92abf277d27))
; interpretation_Tm_arrow_da02957557c700add6f4a92abf277d27
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(125,8-128,51)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_da02957557c700add6f4a92abf277d27)
     (and
      ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(125,8-128,51)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x3 (FStar.RBSet.t @x1))
          (HasType @x4 (Tm_refine_1f39d2651de670a18f2533caf1dba3d4 @x1)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) (FStar.RBSet.t @x1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid FStar.RBSet_interpretation_Tm_arrow_da02957557c700add6f4a92abf277d27.1))
      (IsTotFun @x0)
      ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(125,8-128,51)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBSet_interpretation_Tm_arrow_da02957557c700add6f4a92abf277d27.2))
      ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(125,8-128,51)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBSet_interpretation_Tm_arrow_da02957557c700add6f4a92abf277d27.3))
      ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(125,8-128,51)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x3 (FStar.RBSet.t @x1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBSet_interpretation_Tm_arrow_da02957557c700add6f4a92abf277d27.4))))
    :pattern ((HasTypeZ @x0 Tm_arrow_da02957557c700add6f4a92abf277d27))
    :qid FStar.RBSet_interpretation_Tm_arrow_da02957557c700add6f4a92abf277d27))
  :named FStar.RBSet_interpretation_Tm_arrow_da02957557c700add6f4a92abf277d27))
(declare-fun FStar.RBSet.diff@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(125,8-125,12); use=FStar.RBSet.fst(125,8-125,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.diff@tok @x0) @x1) @x2) @x3)
     (FStar.RBSet.diff @x0 @x1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.diff@tok @x0) @x1) @x2) @x3))
    :qid token_correspondence_FStar.RBSet.diff))
  :named token_correspondence_FStar.RBSet.diff))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(125,8-125,12); use=FStar.RBSet.fst(125,8-125,12)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBSet.diff@tok Tm_arrow_da02957557c700add6f4a92abf277d27))
     ;; def=FStar.RBSet.fst(125,8-125,12); use=FStar.RBSet.fst(125,8-125,12)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.diff@tok @x1) @x2) @x3) @x4)
        (FStar.RBSet.diff @x1 @x2 @x3 @x4))
       :pattern ((FStar.RBSet.diff @x1 @x2 @x3 @x4))
       :qid function_token_typing_FStar.RBSet.diff.1)))
    :pattern ((ApplyTT @x0 FStar.RBSet.diff@tok))
    :qid function_token_typing_FStar.RBSet.diff))
  :named function_token_typing_FStar.RBSet.diff))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(125,8-125,12); use=FStar.RBSet.fst(125,8-125,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x2 (FStar.RBSet.t @x0))
      (HasType @x3 (Tm_refine_1f39d2651de670a18f2533caf1dba3d4 @x0)))
     (HasType (FStar.RBSet.diff @x0 @x1 @x2 @x3) (FStar.RBSet.t @x0)))
    :pattern ((FStar.RBSet.diff @x0 @x1 @x2 @x3))
    :qid typing_FStar.RBSet.diff))
  :named typing_FStar.RBSet.diff))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.RBSet.t 'a)).
;   (forall (x: FStar.RBSet.t 'a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(L? s2) /\ ~(N? s2) ==> Prims.l_False) /\
;   (~(L? s2) ==>
;     (forall (b: FStar.RBSet.color) (b: FStar.RBSet.t 'a) (b: 'a) (b: FStar.RBSet.t 'a).
;         s2 == FStar.RBSet.N (b, b, b, b) ==>
;         b << s2 /\
;         (forall (any_result: FStar.RBSet.t 'a).
;             b == any_result ==>
;             (forall (any_result: FStar.RBSet.t 'a).
;                 FStar.RBSet.diff (FStar.RBSet.remove b s1) b == any_result ==> b << s2))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec diff’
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
       (HasType @x0 (Prims.pure_post U_zero (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(126,2-128,51)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(126,2-128,51)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(126,2-128,51)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(126,2-128,51)
      (and
       (implies
        ;; def=FStar.RBSet.fst(125,30-125,32); use=FStar.RBSet.fst(126,8-126,10)
        (and
         ;; def=FStar.RBSet.fst(125,30-125,32); use=FStar.RBSet.fst(126,8-126,10)
         (not
          ;; def=FStar.RBSet.fst(125,30-125,32); use=FStar.RBSet.fst(126,8-126,10)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_3)))
         ;; def=FStar.RBSet.fst(125,30-125,32); use=FStar.RBSet.fst(126,8-126,10)
         (not
          ;; def=FStar.RBSet.fst(125,30-125,32); use=FStar.RBSet.fst(126,8-126,10)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(126,2-128,51)
        (not
         ;; def=FStar.RBSet.fst(125,30-125,32); use=FStar.RBSet.fst(126,8-126,10)
         (BoxBool_proj_0
          (FStar.RBSet.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_a643ace5f22500d63a37988e44d953c7_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(126,2-128,51)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(126,2-128,51)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(126,2-128,51)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(126,2-128,51)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(125,30-128,18); use=FStar.RBSet.fst(126,8-128,18)
                     (=
                      x_a643ace5f22500d63a37988e44d953c7_3
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(126,2-128,51)
                    (and
                     ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(128,47-128,48)
                     (or
                      label_2
                      ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(128,47-128,48)
                      (Valid
                       ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(128,47-128,48)
                       (Prims.precedes
                        U_zero
                        U_zero
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x2
                        x_a643ace5f22500d63a37988e44d953c7_3)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(126,2-128,51)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                         ;; def=FStar.RBSet.fsti(53,26-53,28); use=FStar.RBSet.fst(126,2-128,51)
                         (= @x2 @x5))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(126,2-128,51)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                            ;; def=FStar.RBSet.fsti(53,23-53,25); use=FStar.RBSet.fst(126,2-128,51)
                            (=
                             (FStar.RBSet.diff
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_d9583e64aa7f9ce262d15ee355506c4e_1
                              (FStar.RBSet.remove
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d9583e64aa7f9ce262d15ee355506c4e_1
                               @x3
                               x_a643ace5f22500d63a37988e44d953c7_2)
                              @x2)
                             @x6))
                           ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(128,50-128,51)
                           (or
                            label_3
                            ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(128,50-128,51)
                            (Valid
                             ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(128,50-128,51)
                             (Prims.precedes
                              U_zero
                              U_zero
                              (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                              (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                              @x4
                              x_a643ace5f22500d63a37988e44d953c7_3))))
                          :qid @query.7)))
                       :qid @query.6))))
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

; QUERY ID: (FStar.RBSet.diff, 1)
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
       (HasType @x0 (Prims.pure_post U_zero (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(126,2-128,51)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(126,2-128,51)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(126,2-128,51)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(126,2-128,51)
      (and
       (implies
        ;; def=FStar.RBSet.fst(125,30-125,32); use=FStar.RBSet.fst(126,8-126,10)
        (and
         ;; def=FStar.RBSet.fst(125,30-125,32); use=FStar.RBSet.fst(126,8-126,10)
         (not
          ;; def=FStar.RBSet.fst(125,30-125,32); use=FStar.RBSet.fst(126,8-126,10)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_3)))
         ;; def=FStar.RBSet.fst(125,30-125,32); use=FStar.RBSet.fst(126,8-126,10)
         (not
          ;; def=FStar.RBSet.fst(125,30-125,32); use=FStar.RBSet.fst(126,8-126,10)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(126,2-128,51)
        (not
         ;; def=FStar.RBSet.fst(125,30-125,32); use=FStar.RBSet.fst(126,8-126,10)
         (BoxBool_proj_0
          (FStar.RBSet.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_a643ace5f22500d63a37988e44d953c7_3)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(126,2-128,51)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(126,2-128,51)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(126,2-128,51)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(126,2-128,51)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(125,30-128,18); use=FStar.RBSet.fst(126,8-128,18)
                     (=
                      x_a643ace5f22500d63a37988e44d953c7_3
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(126,2-128,51)
                    (and
                     ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(128,47-128,48)
                     (or
                      label_2
                      ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(128,47-128,48)
                      (Valid
                       ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(128,47-128,48)
                       (Prims.precedes
                        U_zero
                        U_zero
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x2
                        x_a643ace5f22500d63a37988e44d953c7_3)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(126,2-128,51)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                         ;; def=FStar.RBSet.fsti(53,26-53,28); use=FStar.RBSet.fst(126,2-128,51)
                         (= @x2 @x5))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.RBSet.fst(126,2-128,51)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                            ;; def=FStar.RBSet.fsti(53,23-53,25); use=FStar.RBSet.fst(126,2-128,51)
                            (=
                             (FStar.RBSet.diff
                              x_f9b4393cc603a1faf096d292b75c2298_0
                              x_d9583e64aa7f9ce262d15ee355506c4e_1
                              (FStar.RBSet.remove
                               x_f9b4393cc603a1faf096d292b75c2298_0
                               x_d9583e64aa7f9ce262d15ee355506c4e_1
                               @x3
                               x_a643ace5f22500d63a37988e44d953c7_2)
                              @x2)
                             @x6))
                           ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(128,50-128,51)
                           (or
                            label_3
                            ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(128,50-128,51)
                            (Valid
                             ;; def=FStar.RBSet.fst(126,2-128,51); use=FStar.RBSet.fst(128,50-128,51)
                             (Prims.precedes
                              U_zero
                              U_zero
                              (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                              (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                              @x4
                              x_a643ace5f22500d63a37988e44d953c7_3))))
                          :qid @query.7)))
                       :qid @query.6))))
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

; QUERY ID: (FStar.RBSet.diff, 1)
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
; uu___9 : FStar.Class.Ord.Raw.ord 'a (FStar.Class.Ord.Raw.ord 'a)
(declare-fun x_d9583e64aa7f9ce262d15ee355506c4e_1 () Term)
; binder_x_d9583e64aa7f9ce262d15ee355506c4e_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_d9583e64aa7f9ce262d15ee355506c4e_1
   (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_d9583e64aa7f9ce262d15ee355506c4e_1))
; s1 : FStar.RBSet.t 'a (FStar.RBSet.t 'a)
(declare-fun x_a643ace5f22500d63a37988e44d953c7_2 () Term)
; binder_x_a643ace5f22500d63a37988e44d953c7_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_a643ace5f22500d63a37988e44d953c7_2
   (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_a643ace5f22500d63a37988e44d953c7_2))
; s2 : FStar.RBSet.t 'a (FStar.RBSet.t 'a)
(declare-fun x_a643ace5f22500d63a37988e44d953c7_3 () Term)
; binder_x_a643ace5f22500d63a37988e44d953c7_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_a643ace5f22500d63a37988e44d953c7_3
   (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_a643ace5f22500d63a37988e44d953c7_3))
(declare-fun Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(130,17-133,60); use=FStar.RBSet.fst(130,17-133,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a))
  :named refinement_kinding_Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(130,17-133,60); use=FStar.RBSet.fst(130,17-133,60)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBSet.t @x2))
      ;; def=FStar.RBSet.fst(130,17-133,60); use=FStar.RBSet.fst(130,17-133,60)
      ;; def=FStar.RBSet.fst(130,17-133,60); use=FStar.RBSet.fst(130,17-133,60)
      (or
       ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(131,2-133,60)
       (Valid
        ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(131,2-133,60)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.Class.Ord.Raw.ord U_zero @x2)
         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
         @x3
         x_d9583e64aa7f9ce262d15ee355506c4e_1))
       ;; def=FStar.RBSet.fst(130,17-133,60); use=FStar.RBSet.fst(130,17-133,60)
       (and
        ;; def=FStar.RBSet.fst(130,17-130,24); use=FStar.RBSet.fst(130,17-130,24)
        (Valid
         ;; def=FStar.RBSet.fst(130,17-130,24); use=FStar.RBSet.fst(130,17-130,24)
         (Prims.op_Equals_Equals_Equals
          U_zero
          (FStar.Class.Ord.Raw.ord U_zero @x2)
          (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
          @x3
          x_d9583e64aa7f9ce262d15ee355506c4e_1))
        ;; def=FStar.RBSet.fst(130,29-133,60); use=FStar.RBSet.fst(130,29-133,60)
        (or
         ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(131,2-133,60)
         (Valid
          ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(131,2-133,60)
          (Prims.precedes
           U_zero
           U_zero
           (FStar.RBSet.t @x2)
           (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
           @x4
           x_a643ace5f22500d63a37988e44d953c7_2))
         ;; def=FStar.RBSet.fst(130,29-133,60); use=FStar.RBSet.fst(130,29-133,60)
         (and
          ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(130,29-130,31)
          (Valid
           ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(130,29-130,31)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (FStar.RBSet.t @x2)
            (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
            @x4
            x_a643ace5f22500d63a37988e44d953c7_2))
          ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(131,2-133,60)
          (Valid
           ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(131,2-133,60)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.RBSet.t @x2)
            (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
            @x1
            x_a643ace5f22500d63a37988e44d953c7_3))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a))
  :named refinement_interpretation_Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a))
; haseq for Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(130,17-133,60); use=FStar.RBSet.fst(130,17-133,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.RBSet.t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a @x0 @x1 @x2))))
    :qid haseqTm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a))
  :named haseqTm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a))
(declare-fun FStar.RBSet.subset (Term Term Term Term) Term)

; {| _: ord 'a |} -> s1: t 'a -> s2: t 'a {_ << _ \/ _ === _ /\ (s1 << s1 \/ s1 === s1 /\ s2 << s2)}   -> bool
(declare-fun Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3 () Term)
; kinding_Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(130,17-133,60); use=FStar.RBSet.fst(130,8-133,60)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3))
    :qid FStar.RBSet_pre_typing_Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3))
  :named FStar.RBSet_pre_typing_Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3))
; interpretation_Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(130,17-133,60); use=FStar.RBSet.fst(130,8-133,60)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3)
     (and
      ;; def=FStar.RBSet.fst(130,17-133,60); use=FStar.RBSet.fst(130,8-133,60)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x3 (FStar.RBSet.t @x1))
          (HasType @x4 (Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a @x1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid FStar.RBSet_interpretation_Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3.1))
      (IsTotFun @x0)
      ;; def=FStar.RBSet.fst(130,17-133,60); use=FStar.RBSet.fst(130,8-133,60)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBSet_interpretation_Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3.2))
      ;; def=FStar.RBSet.fst(130,17-133,60); use=FStar.RBSet.fst(130,8-133,60)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 (Tm_type U_zero)) (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBSet_interpretation_Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3.3))
      ;; def=FStar.RBSet.fst(130,17-133,60); use=FStar.RBSet.fst(130,8-133,60)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (FStar.Class.Ord.Raw.ord U_zero @x1))
          (HasType @x3 (FStar.RBSet.t @x1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBSet_interpretation_Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3.4))))
    :pattern ((HasTypeZ @x0 Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3))
    :qid FStar.RBSet_interpretation_Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3))
  :named FStar.RBSet_interpretation_Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3))
(declare-fun FStar.RBSet.subset@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(130,8-130,14); use=FStar.RBSet.fst(130,8-130,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.subset@tok @x0) @x1) @x2) @x3)
     (FStar.RBSet.subset @x0 @x1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.subset@tok @x0) @x1) @x2) @x3))
    :qid token_correspondence_FStar.RBSet.subset))
  :named token_correspondence_FStar.RBSet.subset))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(130,8-130,14); use=FStar.RBSet.fst(130,8-130,14)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBSet.subset@tok Tm_arrow_00a0c12e9f4406b35ca4ae40f0ac84b3))
     ;; def=FStar.RBSet.fst(130,8-130,14); use=FStar.RBSet.fst(130,8-130,14)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.subset@tok @x1) @x2) @x3) @x4)
        (FStar.RBSet.subset @x1 @x2 @x3 @x4))
       :pattern ((FStar.RBSet.subset @x1 @x2 @x3 @x4))
       :qid function_token_typing_FStar.RBSet.subset.1)))
    :pattern ((ApplyTT @x0 FStar.RBSet.subset@tok))
    :qid function_token_typing_FStar.RBSet.subset))
  :named function_token_typing_FStar.RBSet.subset))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(130,8-130,14); use=FStar.RBSet.fst(130,8-130,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Class.Ord.Raw.ord U_zero @x0))
      (HasType @x2 (FStar.RBSet.t @x0))
      (HasType @x3 (Tm_refine_487ac5f2eb2bf192365b0c3b5e1a7d8a @x0 @x1 @x2)))
     (HasType (FStar.RBSet.subset @x0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.RBSet.subset @x0 @x1 @x2 @x3))
    :qid typing_FStar.RBSet.subset))
  :named typing_FStar.RBSet.subset))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(L? s1) /\ ~(N? s1) ==> Prims.l_False) /\
;   (~(L? s1) ==>
;     (forall (b: FStar.RBSet.color) (b: FStar.RBSet.t 'a) (b: 'a) (b: FStar.RBSet.t 'a).
;         s1 == FStar.RBSet.N (b, b, b, b) ==>
;         (FStar.RBSet.mem b s2 ==> _ << _ \/ (b << s1 \/ b === s1 /\ s2 << s2)) /\
;         (FStar.RBSet.mem b s2 && FStar.RBSet.subset b s2 ==>
;           _ << _ \/ (b << s1 \/ b === s1 /\ s2 << s2))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec subset’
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
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(131,2-133,60)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(131,2-133,60)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(131,2-133,60)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(131,2-133,60)
      (and
       (implies
        ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(131,8-131,10)
        (and
         ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(131,8-131,10)
         (not
          ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(131,8-131,10)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_2)))
         ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(131,8-131,10)
         (not
          ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(131,8-131,10)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(131,2-133,60)
        (not
         ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(131,8-131,10)
         (BoxBool_proj_0
          (FStar.RBSet.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_a643ace5f22500d63a37988e44d953c7_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(131,2-133,60)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(131,2-133,60)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(131,2-133,60)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(131,2-133,60)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(130,29-133,18); use=FStar.RBSet.fst(131,8-133,18)
                     (=
                      x_a643ace5f22500d63a37988e44d953c7_2
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    ;; def=FStar.RBSet.fst(130,39-133,45); use=FStar.RBSet.fst(133,22-133,60)
                    (and
                     (implies
                      ;; def=FStar.RBSet.fst(133,22-133,30); use=FStar.RBSet.fst(133,22-133,30)
                      (BoxBool_proj_0
                       (FStar.RBSet.mem
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        x_d9583e64aa7f9ce262d15ee355506c4e_1
                        @x3
                        x_a643ace5f22500d63a37988e44d953c7_3))
                      ;; def=FStar.RBSet.fst(130,17-133,60); use=FStar.RBSet.fst(133,43-133,45)
                      (or
                       label_2
                       ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,43-133,45)
                       (Valid
                        ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,43-133,45)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                         x_d9583e64aa7f9ce262d15ee355506c4e_1
                         x_d9583e64aa7f9ce262d15ee355506c4e_1))
                       ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,43-133,45)
                       (Valid
                        ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,43-133,45)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         @x2
                         x_a643ace5f22500d63a37988e44d953c7_2))
                       ;; def=FStar.RBSet.fst(130,29-133,60); use=FStar.RBSet.fst(133,43-133,45)
                       (and
                        ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(133,43-133,45)
                        (Valid
                         ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(133,43-133,45)
                         (Prims.op_Equals_Equals_Equals
                          U_zero
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                          @x2
                          x_a643ace5f22500d63a37988e44d953c7_2))
                        ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,43-133,45)
                        (Valid
                         ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,43-133,45)
                         (Prims.precedes
                          U_zero
                          U_zero
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                          x_a643ace5f22500d63a37988e44d953c7_3
                          x_a643ace5f22500d63a37988e44d953c7_3)))))
                     (implies
                      ;; def=FStar.RBSet.fst(133,22-133,45); use=FStar.RBSet.fst(133,22-133,45)
                      (and
                       (BoxBool_proj_0
                        (FStar.RBSet.mem
                         x_f9b4393cc603a1faf096d292b75c2298_0
                         x_d9583e64aa7f9ce262d15ee355506c4e_1
                         @x3
                         x_a643ace5f22500d63a37988e44d953c7_3))
                       (BoxBool_proj_0
                        (FStar.RBSet.subset
                         x_f9b4393cc603a1faf096d292b75c2298_0
                         x_d9583e64aa7f9ce262d15ee355506c4e_1
                         @x2
                         x_a643ace5f22500d63a37988e44d953c7_3)))
                      ;; def=FStar.RBSet.fst(130,17-133,60); use=FStar.RBSet.fst(133,58-133,60)
                      (or
                       label_3
                       ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,58-133,60)
                       (Valid
                        ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,58-133,60)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                         x_d9583e64aa7f9ce262d15ee355506c4e_1
                         x_d9583e64aa7f9ce262d15ee355506c4e_1))
                       ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,58-133,60)
                       (Valid
                        ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,58-133,60)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         @x4
                         x_a643ace5f22500d63a37988e44d953c7_2))
                       ;; def=FStar.RBSet.fst(130,29-133,60); use=FStar.RBSet.fst(133,58-133,60)
                       (and
                        ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(133,58-133,60)
                        (Valid
                         ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(133,58-133,60)
                         (Prims.op_Equals_Equals_Equals
                          U_zero
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                          @x4
                          x_a643ace5f22500d63a37988e44d953c7_2))
                        ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,58-133,60)
                        (Valid
                         ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,58-133,60)
                         (Prims.precedes
                          U_zero
                          U_zero
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                          x_a643ace5f22500d63a37988e44d953c7_3
                          x_a643ace5f22500d63a37988e44d953c7_3)))))))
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

; QUERY ID: (FStar.RBSet.subset, 1)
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
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(131,2-133,60)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(131,2-133,60)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(131,2-133,60)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(131,2-133,60)
      (and
       (implies
        ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(131,8-131,10)
        (and
         ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(131,8-131,10)
         (not
          ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(131,8-131,10)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_2)))
         ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(131,8-131,10)
         (not
          ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(131,8-131,10)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(131,2-133,60)
        (not
         ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(131,8-131,10)
         (BoxBool_proj_0
          (FStar.RBSet.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_a643ace5f22500d63a37988e44d953c7_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(131,2-133,60)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(131,2-133,60)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(131,2-133,60)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(131,2-133,60)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(130,29-133,18); use=FStar.RBSet.fst(131,8-133,18)
                     (=
                      x_a643ace5f22500d63a37988e44d953c7_2
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    ;; def=FStar.RBSet.fst(130,39-133,45); use=FStar.RBSet.fst(133,22-133,60)
                    (and
                     (implies
                      ;; def=FStar.RBSet.fst(133,22-133,30); use=FStar.RBSet.fst(133,22-133,30)
                      (BoxBool_proj_0
                       (FStar.RBSet.mem
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        x_d9583e64aa7f9ce262d15ee355506c4e_1
                        @x3
                        x_a643ace5f22500d63a37988e44d953c7_3))
                      ;; def=FStar.RBSet.fst(130,17-133,60); use=FStar.RBSet.fst(133,43-133,45)
                      (or
                       label_2
                       ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,43-133,45)
                       (Valid
                        ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,43-133,45)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                         x_d9583e64aa7f9ce262d15ee355506c4e_1
                         x_d9583e64aa7f9ce262d15ee355506c4e_1))
                       ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,43-133,45)
                       (Valid
                        ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,43-133,45)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         @x2
                         x_a643ace5f22500d63a37988e44d953c7_2))
                       ;; def=FStar.RBSet.fst(130,29-133,60); use=FStar.RBSet.fst(133,43-133,45)
                       (and
                        ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(133,43-133,45)
                        (Valid
                         ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(133,43-133,45)
                         (Prims.op_Equals_Equals_Equals
                          U_zero
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                          @x2
                          x_a643ace5f22500d63a37988e44d953c7_2))
                        ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,43-133,45)
                        (Valid
                         ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,43-133,45)
                         (Prims.precedes
                          U_zero
                          U_zero
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                          x_a643ace5f22500d63a37988e44d953c7_3
                          x_a643ace5f22500d63a37988e44d953c7_3)))))
                     (implies
                      ;; def=FStar.RBSet.fst(133,22-133,45); use=FStar.RBSet.fst(133,22-133,45)
                      (and
                       (BoxBool_proj_0
                        (FStar.RBSet.mem
                         x_f9b4393cc603a1faf096d292b75c2298_0
                         x_d9583e64aa7f9ce262d15ee355506c4e_1
                         @x3
                         x_a643ace5f22500d63a37988e44d953c7_3))
                       (BoxBool_proj_0
                        (FStar.RBSet.subset
                         x_f9b4393cc603a1faf096d292b75c2298_0
                         x_d9583e64aa7f9ce262d15ee355506c4e_1
                         @x2
                         x_a643ace5f22500d63a37988e44d953c7_3)))
                      ;; def=FStar.RBSet.fst(130,17-133,60); use=FStar.RBSet.fst(133,58-133,60)
                      (or
                       label_3
                       ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,58-133,60)
                       (Valid
                        ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,58-133,60)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.Class.Ord.Raw.ord U_zero x_f9b4393cc603a1faf096d292b75c2298_0)
                         x_d9583e64aa7f9ce262d15ee355506c4e_1
                         x_d9583e64aa7f9ce262d15ee355506c4e_1))
                       ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,58-133,60)
                       (Valid
                        ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,58-133,60)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         @x4
                         x_a643ace5f22500d63a37988e44d953c7_2))
                       ;; def=FStar.RBSet.fst(130,29-133,60); use=FStar.RBSet.fst(133,58-133,60)
                       (and
                        ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(133,58-133,60)
                        (Valid
                         ;; def=FStar.RBSet.fst(130,29-130,31); use=FStar.RBSet.fst(133,58-133,60)
                         (Prims.op_Equals_Equals_Equals
                          U_zero
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                          @x4
                          x_a643ace5f22500d63a37988e44d953c7_2))
                        ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,58-133,60)
                        (Valid
                         ;; def=FStar.RBSet.fst(131,2-133,60); use=FStar.RBSet.fst(133,58-133,60)
                         (Prims.precedes
                          U_zero
                          U_zero
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                          (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                          x_a643ace5f22500d63a37988e44d953c7_3
                          x_a643ace5f22500d63a37988e44d953c7_3)))))))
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

; QUERY ID: (FStar.RBSet.subset, 1)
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
; p : _: 'a -> Prims.bool (_: 'a -> Prims.bool)
(declare-fun x_f748907d615705c045607ba224ccbe6c_1 () Term)
; _: 'a -> bool
(declare-fun Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc () Term)
; kinding_Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc (Tm_type U_zero))
  :named kinding_Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(135,19-135,29); use=FStar.RBSet.fst(135,19-135,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc))
    :qid FStar.RBSet_pre_typing_Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc))
  :named FStar.RBSet_pre_typing_Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc))
; interpretation_Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(135,19-135,29); use=FStar.RBSet.fst(135,19-135,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc)
     (and
      ;; def=FStar.RBSet.fst(135,19-135,29); use=FStar.RBSet.fst(135,19-135,29)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 x_f9b4393cc603a1faf096d292b75c2298_0)
         (HasType (ApplyTT @x0 @x1) Prims.bool))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBSet_interpretation_Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc))
    :qid FStar.RBSet_interpretation_Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc))
  :named FStar.RBSet_interpretation_Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc))
; binder_x_f748907d615705c045607ba224ccbe6c_1
;;; Fact-ids: 
(assert
 (! (HasType x_f748907d615705c045607ba224ccbe6c_1 Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc)
  :named binder_x_f748907d615705c045607ba224ccbe6c_1))
; s : FStar.RBSet.t 'a (FStar.RBSet.t 'a)
(declare-fun x_a643ace5f22500d63a37988e44d953c7_2 () Term)
; binder_x_a643ace5f22500d63a37988e44d953c7_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_a643ace5f22500d63a37988e44d953c7_2
   (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_a643ace5f22500d63a37988e44d953c7_2))

(declare-fun Tm_refine_1082fce4c0b163c642f3b4c16fb62954 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(136,2-138,55)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_1082fce4c0b163c642f3b4c16fb62954 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1082fce4c0b163c642f3b4c16fb62954 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1082fce4c0b163c642f3b4c16fb62954))
  :named refinement_kinding_Tm_refine_1082fce4c0b163c642f3b4c16fb62954))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(136,2-138,55)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1082fce4c0b163c642f3b4c16fb62954 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBSet.t @x2))
      ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(136,2-138,55)
      ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(136,2-138,55)
      (Valid
       ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(136,2-138,55)
       (Prims.precedes
        U_zero
        U_zero
        (FStar.RBSet.t @x2)
        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
        @x1
        x_a643ace5f22500d63a37988e44d953c7_2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1082fce4c0b163c642f3b4c16fb62954 @x2)))
    :qid refinement_interpretation_Tm_refine_1082fce4c0b163c642f3b4c16fb62954))
  :named refinement_interpretation_Tm_refine_1082fce4c0b163c642f3b4c16fb62954))
; haseq for Tm_refine_1082fce4c0b163c642f3b4c16fb62954
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(136,2-138,55)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1082fce4c0b163c642f3b4c16fb62954 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.RBSet.t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1082fce4c0b163c642f3b4c16fb62954 @x0))))
    :qid haseqTm_refine_1082fce4c0b163c642f3b4c16fb62954))
  :named haseqTm_refine_1082fce4c0b163c642f3b4c16fb62954))
(declare-fun FStar.RBSet.for_all (Term Term Term) Term)


; p: (_: 'a -> bool) -> s: t 'a {s << s} -> bool
(declare-fun Tm_arrow_107c5b11b790642097f06c5c5619717c () Term)
; kinding_Tm_arrow_107c5b11b790642097f06c5c5619717c
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_107c5b11b790642097f06c5c5619717c (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_107c5b11b790642097f06c5c5619717c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(136,2-138,55)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_107c5b11b790642097f06c5c5619717c)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_107c5b11b790642097f06c5c5619717c))
    :qid FStar.RBSet_pre_typing_Tm_arrow_107c5b11b790642097f06c5c5619717c))
  :named FStar.RBSet_pre_typing_Tm_arrow_107c5b11b790642097f06c5c5619717c))
; interpretation_Tm_arrow_107c5b11b790642097f06c5c5619717c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(136,2-138,55)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_107c5b11b790642097f06c5c5619717c)
     (and
      ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(136,2-138,55)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1))
          (HasType @x3 (Tm_refine_1082fce4c0b163c642f3b4c16fb62954 @x1)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBSet_interpretation_Tm_arrow_107c5b11b790642097f06c5c5619717c.1))
      (IsTotFun @x0)
      ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(136,2-138,55)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBSet_interpretation_Tm_arrow_107c5b11b790642097f06c5c5619717c.2))
      ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(136,2-138,55)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBSet_interpretation_Tm_arrow_107c5b11b790642097f06c5c5619717c.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_107c5b11b790642097f06c5c5619717c))
    :qid FStar.RBSet_interpretation_Tm_arrow_107c5b11b790642097f06c5c5619717c))
  :named FStar.RBSet_interpretation_Tm_arrow_107c5b11b790642097f06c5c5619717c))
(declare-fun FStar.RBSet.for_all@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(135,8-135,15); use=FStar.RBSet.fst(135,8-135,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.for_all@tok @x0) @x1) @x2)
     (FStar.RBSet.for_all @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.RBSet.for_all@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.RBSet.for_all))
  :named token_correspondence_FStar.RBSet.for_all))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(135,8-135,15); use=FStar.RBSet.fst(135,8-135,15)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBSet.for_all@tok Tm_arrow_107c5b11b790642097f06c5c5619717c))
     ;; def=FStar.RBSet.fst(135,8-135,15); use=FStar.RBSet.fst(135,8-135,15)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.for_all@tok @x1) @x2) @x3)
        (FStar.RBSet.for_all @x1 @x2 @x3))
       :pattern ((FStar.RBSet.for_all @x1 @x2 @x3))
       :qid function_token_typing_FStar.RBSet.for_all.1)))
    :pattern ((ApplyTT @x0 FStar.RBSet.for_all@tok))
    :qid function_token_typing_FStar.RBSet.for_all))
  :named function_token_typing_FStar.RBSet.for_all))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(135,8-135,15); use=FStar.RBSet.fst(135,8-135,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
      (HasType @x2 (Tm_refine_1082fce4c0b163c642f3b4c16fb62954 @x0)))
     (HasType (FStar.RBSet.for_all @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.RBSet.for_all @x0 @x1 @x2))
    :qid typing_FStar.RBSet.for_all))
  :named typing_FStar.RBSet.for_all))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(L? s) /\ ~(N? s) ==> Prims.l_False) /\
;   (~(L? s) ==>
;     (forall (b: FStar.RBSet.color) (b: FStar.RBSet.t 'a) (b: 'a) (b: FStar.RBSet.t 'a).
;         s == FStar.RBSet.N (b, b, b, b) ==>
;         (p b ==> b << s) /\ (p b && FStar.RBSet.for_all p b ==> b << s)))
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
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(136,2-138,55)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(136,2-138,55)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(136,2-138,55)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(136,2-138,55)
      (and
       (implies
        ;; def=FStar.RBSet.fst(135,32-135,33); use=FStar.RBSet.fst(136,8-136,9)
        (and
         ;; def=FStar.RBSet.fst(135,32-135,33); use=FStar.RBSet.fst(136,8-136,9)
         (not
          ;; def=FStar.RBSet.fst(135,32-135,33); use=FStar.RBSet.fst(136,8-136,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_2)))
         ;; def=FStar.RBSet.fst(135,32-135,33); use=FStar.RBSet.fst(136,8-136,9)
         (not
          ;; def=FStar.RBSet.fst(135,32-135,33); use=FStar.RBSet.fst(136,8-136,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(136,2-138,55)
        (not
         ;; def=FStar.RBSet.fst(135,32-135,33); use=FStar.RBSet.fst(136,8-136,9)
         (BoxBool_proj_0
          (FStar.RBSet.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_a643ace5f22500d63a37988e44d953c7_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(136,2-138,55)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(136,2-138,55)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(136,2-138,55)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(136,2-138,55)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(135,32-138,18); use=FStar.RBSet.fst(136,8-138,18)
                     (=
                      x_a643ace5f22500d63a37988e44d953c7_2
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    ;; def=FStar.RBSet.fst(138,10-138,40); use=FStar.RBSet.fst(138,22-138,55)
                    (and
                     (implies
                      ;; def=FStar.RBSet.fst(138,22-138,25); use=FStar.RBSet.fst(138,22-138,25)
                      (BoxBool_proj_0 (ApplyTT x_f748907d615705c045607ba224ccbe6c_1 @x3))
                      ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(138,39-138,40)
                      (or
                       label_2
                       ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(138,39-138,40)
                       (Valid
                        ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(138,39-138,40)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         @x2
                         x_a643ace5f22500d63a37988e44d953c7_2))))
                     (implies
                      ;; def=FStar.RBSet.fst(138,22-138,40); use=FStar.RBSet.fst(138,22-138,40)
                      (and
                       (BoxBool_proj_0 (ApplyTT x_f748907d615705c045607ba224ccbe6c_1 @x3))
                       (BoxBool_proj_0
                        (FStar.RBSet.for_all
                         x_f9b4393cc603a1faf096d292b75c2298_0
                         x_f748907d615705c045607ba224ccbe6c_1
                         @x2)))
                      ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(138,54-138,55)
                      (or
                       label_3
                       ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(138,54-138,55)
                       (Valid
                        ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(138,54-138,55)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         @x4
                         x_a643ace5f22500d63a37988e44d953c7_2))))))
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

; QUERY ID: (FStar.RBSet.for_all, 1)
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
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(136,2-138,55)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(136,2-138,55)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(136,2-138,55)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(136,2-138,55)
      (and
       (implies
        ;; def=FStar.RBSet.fst(135,32-135,33); use=FStar.RBSet.fst(136,8-136,9)
        (and
         ;; def=FStar.RBSet.fst(135,32-135,33); use=FStar.RBSet.fst(136,8-136,9)
         (not
          ;; def=FStar.RBSet.fst(135,32-135,33); use=FStar.RBSet.fst(136,8-136,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_2)))
         ;; def=FStar.RBSet.fst(135,32-135,33); use=FStar.RBSet.fst(136,8-136,9)
         (not
          ;; def=FStar.RBSet.fst(135,32-135,33); use=FStar.RBSet.fst(136,8-136,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(136,2-138,55)
        (not
         ;; def=FStar.RBSet.fst(135,32-135,33); use=FStar.RBSet.fst(136,8-136,9)
         (BoxBool_proj_0
          (FStar.RBSet.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_a643ace5f22500d63a37988e44d953c7_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(136,2-138,55)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(136,2-138,55)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(136,2-138,55)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(136,2-138,55)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(135,32-138,18); use=FStar.RBSet.fst(136,8-138,18)
                     (=
                      x_a643ace5f22500d63a37988e44d953c7_2
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    ;; def=FStar.RBSet.fst(138,10-138,40); use=FStar.RBSet.fst(138,22-138,55)
                    (and
                     (implies
                      ;; def=FStar.RBSet.fst(138,22-138,25); use=FStar.RBSet.fst(138,22-138,25)
                      (BoxBool_proj_0 (ApplyTT x_f748907d615705c045607ba224ccbe6c_1 @x3))
                      ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(138,39-138,40)
                      (or
                       label_2
                       ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(138,39-138,40)
                       (Valid
                        ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(138,39-138,40)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         @x2
                         x_a643ace5f22500d63a37988e44d953c7_2))))
                     (implies
                      ;; def=FStar.RBSet.fst(138,22-138,40); use=FStar.RBSet.fst(138,22-138,40)
                      (and
                       (BoxBool_proj_0 (ApplyTT x_f748907d615705c045607ba224ccbe6c_1 @x3))
                       (BoxBool_proj_0
                        (FStar.RBSet.for_all
                         x_f9b4393cc603a1faf096d292b75c2298_0
                         x_f748907d615705c045607ba224ccbe6c_1
                         @x2)))
                      ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(138,54-138,55)
                      (or
                       label_3
                       ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(138,54-138,55)
                       (Valid
                        ;; def=FStar.RBSet.fst(136,2-138,55); use=FStar.RBSet.fst(138,54-138,55)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         @x4
                         x_a643ace5f22500d63a37988e44d953c7_2))))))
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

; QUERY ID: (FStar.RBSet.for_all, 1)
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
; p : _: 'a -> Prims.bool (_: 'a -> Prims.bool)
(declare-fun x_f748907d615705c045607ba224ccbe6c_1 () Term)
; _: 'a -> bool
(declare-fun Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc () Term)
; kinding_Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc (Tm_type U_zero))
  :named kinding_Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(140,19-140,29); use=FStar.RBSet.fst(140,19-140,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc))
    :qid FStar.RBSet_pre_typing_Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc))
  :named FStar.RBSet_pre_typing_Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc))
; interpretation_Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(140,19-140,29); use=FStar.RBSet.fst(140,19-140,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc)
     (and
      ;; def=FStar.RBSet.fst(140,19-140,29); use=FStar.RBSet.fst(140,19-140,29)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 x_f9b4393cc603a1faf096d292b75c2298_0)
         (HasType (ApplyTT @x0 @x1) Prims.bool))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBSet_interpretation_Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc))
    :qid FStar.RBSet_interpretation_Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc))
  :named FStar.RBSet_interpretation_Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc))
; binder_x_f748907d615705c045607ba224ccbe6c_1
;;; Fact-ids: 
(assert
 (! (HasType x_f748907d615705c045607ba224ccbe6c_1 Tm_arrow_0eb3d973218f1ebf5aa4ac110820bebc)
  :named binder_x_f748907d615705c045607ba224ccbe6c_1))
; s : FStar.RBSet.t 'a (FStar.RBSet.t 'a)
(declare-fun x_a643ace5f22500d63a37988e44d953c7_2 () Term)
; binder_x_a643ace5f22500d63a37988e44d953c7_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_a643ace5f22500d63a37988e44d953c7_2
   (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
  :named binder_x_a643ace5f22500d63a37988e44d953c7_2))

(declare-fun Tm_refine_1082fce4c0b163c642f3b4c16fb62954 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(141,2-143,55)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_1082fce4c0b163c642f3b4c16fb62954 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1082fce4c0b163c642f3b4c16fb62954 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1082fce4c0b163c642f3b4c16fb62954))
  :named refinement_kinding_Tm_refine_1082fce4c0b163c642f3b4c16fb62954))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(141,2-143,55)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1082fce4c0b163c642f3b4c16fb62954 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.RBSet.t @x2))
      ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(141,2-143,55)
      ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(141,2-143,55)
      (Valid
       ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(141,2-143,55)
       (Prims.precedes
        U_zero
        U_zero
        (FStar.RBSet.t @x2)
        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
        @x1
        x_a643ace5f22500d63a37988e44d953c7_2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1082fce4c0b163c642f3b4c16fb62954 @x2)))
    :qid refinement_interpretation_Tm_refine_1082fce4c0b163c642f3b4c16fb62954))
  :named refinement_interpretation_Tm_refine_1082fce4c0b163c642f3b4c16fb62954))
; haseq for Tm_refine_1082fce4c0b163c642f3b4c16fb62954
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(141,2-143,55)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1082fce4c0b163c642f3b4c16fb62954 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.RBSet.t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1082fce4c0b163c642f3b4c16fb62954 @x0))))
    :qid haseqTm_refine_1082fce4c0b163c642f3b4c16fb62954))
  :named haseqTm_refine_1082fce4c0b163c642f3b4c16fb62954))
(declare-fun FStar.RBSet.for_any (Term Term Term) Term)


; p: (_: 'a -> bool) -> s: t 'a {s << s} -> bool
(declare-fun Tm_arrow_107c5b11b790642097f06c5c5619717c () Term)
; kinding_Tm_arrow_107c5b11b790642097f06c5c5619717c
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_107c5b11b790642097f06c5c5619717c (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_107c5b11b790642097f06c5c5619717c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(141,2-143,55)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_107c5b11b790642097f06c5c5619717c)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_107c5b11b790642097f06c5c5619717c))
    :qid FStar.RBSet_pre_typing_Tm_arrow_107c5b11b790642097f06c5c5619717c))
  :named FStar.RBSet_pre_typing_Tm_arrow_107c5b11b790642097f06c5c5619717c))
; interpretation_Tm_arrow_107c5b11b790642097f06c5c5619717c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(141,2-143,55)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_107c5b11b790642097f06c5c5619717c)
     (and
      ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(141,2-143,55)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1))
          (HasType @x3 (Tm_refine_1082fce4c0b163c642f3b4c16fb62954 @x1)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.RBSet_interpretation_Tm_arrow_107c5b11b790642097f06c5c5619717c.1))
      (IsTotFun @x0)
      ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(141,2-143,55)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 (Tm_type U_zero)) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.RBSet_interpretation_Tm_arrow_107c5b11b790642097f06c5c5619717c.2))
      ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(141,2-143,55)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type U_zero))
          (HasType @x2 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.RBSet_interpretation_Tm_arrow_107c5b11b790642097f06c5c5619717c.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_107c5b11b790642097f06c5c5619717c))
    :qid FStar.RBSet_interpretation_Tm_arrow_107c5b11b790642097f06c5c5619717c))
  :named FStar.RBSet_interpretation_Tm_arrow_107c5b11b790642097f06c5c5619717c))
(declare-fun FStar.RBSet.for_any@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(140,8-140,15); use=FStar.RBSet.fst(140,8-140,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.for_any@tok @x0) @x1) @x2)
     (FStar.RBSet.for_any @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.RBSet.for_any@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.RBSet.for_any))
  :named token_correspondence_FStar.RBSet.for_any))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(140,8-140,15); use=FStar.RBSet.fst(140,8-140,15)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.RBSet.for_any@tok Tm_arrow_107c5b11b790642097f06c5c5619717c))
     ;; def=FStar.RBSet.fst(140,8-140,15); use=FStar.RBSet.fst(140,8-140,15)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.RBSet.for_any@tok @x1) @x2) @x3)
        (FStar.RBSet.for_any @x1 @x2 @x3))
       :pattern ((FStar.RBSet.for_any @x1 @x2 @x3))
       :qid function_token_typing_FStar.RBSet.for_any.1)))
    :pattern ((ApplyTT @x0 FStar.RBSet.for_any@tok))
    :qid function_token_typing_FStar.RBSet.for_any))
  :named function_token_typing_FStar.RBSet.for_any))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RBSet.fst(140,8-140,15); use=FStar.RBSet.fst(140,8-140,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
      (HasType @x2 (Tm_refine_1082fce4c0b163c642f3b4c16fb62954 @x0)))
     (HasType (FStar.RBSet.for_any @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.RBSet.for_any @x0 @x1 @x2))
    :qid typing_FStar.RBSet.for_any))
  :named typing_FStar.RBSet.for_any))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(L? s) /\ ~(N? s) ==> Prims.l_False) /\
;   (~(L? s) ==>
;     (forall (b: FStar.RBSet.color) (b: FStar.RBSet.t 'a) (b: 'a) (b: FStar.RBSet.t 'a).
;         s == FStar.RBSet.N (b, b, b, b) ==>
;         (~(p b) ==> b << s) /\ (~(p b || FStar.RBSet.for_any p b) ==> b << s)))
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
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(141,2-143,55)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(141,2-143,55)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(141,2-143,55)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(141,2-143,55)
      (and
       (implies
        ;; def=FStar.RBSet.fst(140,32-140,33); use=FStar.RBSet.fst(141,8-141,9)
        (and
         ;; def=FStar.RBSet.fst(140,32-140,33); use=FStar.RBSet.fst(141,8-141,9)
         (not
          ;; def=FStar.RBSet.fst(140,32-140,33); use=FStar.RBSet.fst(141,8-141,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_2)))
         ;; def=FStar.RBSet.fst(140,32-140,33); use=FStar.RBSet.fst(141,8-141,9)
         (not
          ;; def=FStar.RBSet.fst(140,32-140,33); use=FStar.RBSet.fst(141,8-141,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(141,2-143,55)
        (not
         ;; def=FStar.RBSet.fst(140,32-140,33); use=FStar.RBSet.fst(141,8-141,9)
         (BoxBool_proj_0
          (FStar.RBSet.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_a643ace5f22500d63a37988e44d953c7_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(141,2-143,55)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(141,2-143,55)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(141,2-143,55)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(141,2-143,55)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(140,32-143,18); use=FStar.RBSet.fst(141,8-143,18)
                     (=
                      x_a643ace5f22500d63a37988e44d953c7_2
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    ;; def=FStar.RBSet.fst(143,10-143,40); use=FStar.RBSet.fst(143,22-143,55)
                    (and
                     (implies
                      ;; def=FStar.RBSet.fst(143,22-143,25); use=FStar.RBSet.fst(143,22-143,25)
                      (not
                       ;; def=FStar.RBSet.fst(143,22-143,25); use=FStar.RBSet.fst(143,22-143,25)
                       (BoxBool_proj_0 (ApplyTT x_f748907d615705c045607ba224ccbe6c_1 @x3)))
                      ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(143,39-143,40)
                      (or
                       label_2
                       ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(143,39-143,40)
                       (Valid
                        ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(143,39-143,40)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         @x2
                         x_a643ace5f22500d63a37988e44d953c7_2))))
                     (implies
                      ;; def=FStar.RBSet.fst(143,22-143,40); use=FStar.RBSet.fst(143,22-143,40)
                      (not
                       ;; def=FStar.RBSet.fst(143,22-143,40); use=FStar.RBSet.fst(143,22-143,40)
                       (or
                        (BoxBool_proj_0 (ApplyTT x_f748907d615705c045607ba224ccbe6c_1 @x3))
                        (BoxBool_proj_0
                         (FStar.RBSet.for_any
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f748907d615705c045607ba224ccbe6c_1
                          @x2))))
                      ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(143,54-143,55)
                      (or
                       label_3
                       ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(143,54-143,55)
                       (Valid
                        ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(143,54-143,55)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         @x4
                         x_a643ace5f22500d63a37988e44d953c7_2))))))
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

; QUERY ID: (FStar.RBSet.for_any, 1)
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
       ;; def=Prims.fst(368,29-368,90); use=FStar.RBSet.fst(141,2-143,55)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(141,2-143,55)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.RBSet.fst(141,2-143,55)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.RBSet.fst(141,2-143,55)
      (and
       (implies
        ;; def=FStar.RBSet.fst(140,32-140,33); use=FStar.RBSet.fst(141,8-141,9)
        (and
         ;; def=FStar.RBSet.fst(140,32-140,33); use=FStar.RBSet.fst(141,8-141,9)
         (not
          ;; def=FStar.RBSet.fst(140,32-140,33); use=FStar.RBSet.fst(141,8-141,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_L
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_2)))
         ;; def=FStar.RBSet.fst(140,32-140,33); use=FStar.RBSet.fst(141,8-141,9)
         (not
          ;; def=FStar.RBSet.fst(140,32-140,33); use=FStar.RBSet.fst(141,8-141,9)
          (BoxBool_proj_0
           (FStar.RBSet.uu___is_N
            x_f9b4393cc603a1faf096d292b75c2298_0
            x_a643ace5f22500d63a37988e44d953c7_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.RBSet.fst(141,2-143,55)
        (not
         ;; def=FStar.RBSet.fst(140,32-140,33); use=FStar.RBSet.fst(141,8-141,9)
         (BoxBool_proj_0
          (FStar.RBSet.uu___is_L
           x_f9b4393cc603a1faf096d292b75c2298_0
           x_a643ace5f22500d63a37988e44d953c7_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(141,2-143,55)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 FStar.RBSet.color)
           ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(141,2-143,55)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
              ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(141,2-143,55)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_f9b4393cc603a1faf096d292b75c2298_0)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.RBSet.fst(141,2-143,55)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0))
                     ;; def=FStar.RBSet.fst(140,32-143,18); use=FStar.RBSet.fst(141,8-143,18)
                     (=
                      x_a643ace5f22500d63a37988e44d953c7_2
                      (FStar.RBSet.N
                       x_f9b4393cc603a1faf096d292b75c2298_0
                       (FStar.Pervasives.Native.Mktuple4
                        U_zero
                        U_zero
                        U_zero
                        U_zero
                        FStar.RBSet.color
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        x_f9b4393cc603a1faf096d292b75c2298_0
                        (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                        @x1
                        @x2
                        @x3
                        @x4))))
                    ;; def=FStar.RBSet.fst(143,10-143,40); use=FStar.RBSet.fst(143,22-143,55)
                    (and
                     (implies
                      ;; def=FStar.RBSet.fst(143,22-143,25); use=FStar.RBSet.fst(143,22-143,25)
                      (not
                       ;; def=FStar.RBSet.fst(143,22-143,25); use=FStar.RBSet.fst(143,22-143,25)
                       (BoxBool_proj_0 (ApplyTT x_f748907d615705c045607ba224ccbe6c_1 @x3)))
                      ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(143,39-143,40)
                      (or
                       label_2
                       ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(143,39-143,40)
                       (Valid
                        ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(143,39-143,40)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         @x2
                         x_a643ace5f22500d63a37988e44d953c7_2))))
                     (implies
                      ;; def=FStar.RBSet.fst(143,22-143,40); use=FStar.RBSet.fst(143,22-143,40)
                      (not
                       ;; def=FStar.RBSet.fst(143,22-143,40); use=FStar.RBSet.fst(143,22-143,40)
                       (or
                        (BoxBool_proj_0 (ApplyTT x_f748907d615705c045607ba224ccbe6c_1 @x3))
                        (BoxBool_proj_0
                         (FStar.RBSet.for_any
                          x_f9b4393cc603a1faf096d292b75c2298_0
                          x_f748907d615705c045607ba224ccbe6c_1
                          @x2))))
                      ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(143,54-143,55)
                      (or
                       label_3
                       ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(143,54-143,55)
                       (Valid
                        ;; def=FStar.RBSet.fst(141,2-143,55); use=FStar.RBSet.fst(143,54-143,55)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         (FStar.RBSet.t x_f9b4393cc603a1faf096d292b75c2298_0)
                         @x4
                         x_a643ace5f22500d63a37988e44d953c7_2))))))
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

; QUERY ID: (FStar.RBSet.for_any, 1)
; STATUS: unsat
