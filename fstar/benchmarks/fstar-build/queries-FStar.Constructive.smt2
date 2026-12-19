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
(declare-fun FStar.Constructive.Conj (Universe Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.Constructive.Conj_@0 (Term) Universe)
; Projector
(declare-fun FStar.Constructive.Conj_@1 (Term) Universe)
; Projector
(declare-fun FStar.Constructive.Conj_@h1 (Term) Term)
; Projector
(declare-fun FStar.Constructive.Conj_@h2 (Term) Term)
; Projector
(declare-fun FStar.Constructive.Conj_@p1 (Term) Term)
; Projector
(declare-fun FStar.Constructive.Conj_@p2 (Term) Term)
; Constructor
(declare-fun FStar.Constructive.cand (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Constructive.cand@tok (Universe Universe) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
; Discriminator definition
(define-fun is-FStar.Constructive.Conj ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 122)
  (=
   __@x0
   (FStar.Constructive.Conj
    (FStar.Constructive.Conj_@0 __@x0)
    (FStar.Constructive.Conj_@1 __@x0)
    (FStar.Constructive.Conj_@p1 __@x0)
    (FStar.Constructive.Conj_@p2 __@x0)
    (FStar.Constructive.Conj_@h1 __@x0)
    (FStar.Constructive.Conj_@h2 __@x0)))))
; Constructor distinct
;;; Fact-ids: Name FStar.Constructive.cand; Namespace FStar.Constructive; Name FStar.Constructive.Conj; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(18,4-18,8); use=FStar.Constructive.fst(18,4-18,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 122 (Term_constr_id (FStar.Constructive.Conj @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Constructive.Conj @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Constructive.Conj))
  :named constructor_distinct_FStar.Constructive.Conj))
; Constructor distinct
;;; Fact-ids: Name FStar.Constructive.cand; Namespace FStar.Constructive; Name FStar.Constructive.Conj; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(17,5-17,9); use=FStar.Constructive.fst(17,5-17,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 115 (Term_constr_id (FStar.Constructive.cand @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Constructive.cand @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Constructive.cand))
  :named constructor_distinct_FStar.Constructive.cand))
; data constructor typing elim
;;; Fact-ids: Name FStar.Constructive.cand; Namespace FStar.Constructive; Name FStar.Constructive.Conj; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(18,4-18,8); use=FStar.Constructive.fst(18,4-18,8)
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
      (FStar.Constructive.Conj @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Constructive.cand @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x7)
      (HasTypeFuel @u0 @x6 @x8)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Constructive.Conj @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Constructive.cand @u1 @u2 @x7 @x8)))
    :qid data_elim_FStar.Constructive.Conj))
  :named data_elim_FStar.Constructive.Conj))
; data constructor typing intro
;;; Fact-ids: Name FStar.Constructive.cand; Namespace FStar.Constructive; Name FStar.Constructive.Conj; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(18,4-18,8); use=FStar.Constructive.fst(18,4-18,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x3)
      (HasTypeFuel @u0 @x6 @x4))
     (HasTypeFuel
      @u0
      (FStar.Constructive.Conj @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Constructive.cand @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Constructive.Conj @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Constructive.cand @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Constructive.Conj@tok))
  :named data_typing_intro_FStar.Constructive.Conj@tok))
; fresh token
;;; Fact-ids: Name FStar.Constructive.cand; Namespace FStar.Constructive; Name FStar.Constructive.Conj; Namespace FStar.Constructive
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 116 (Term_constr_id (FStar.Constructive.cand@tok @u0 @u1)))
    :pattern ((FStar.Constructive.cand@tok @u0 @u1))
    :qid fresh_token_FStar.Constructive.cand@tok))
  :named fresh_token_FStar.Constructive.cand@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Constructive.cand; Namespace FStar.Constructive; Name FStar.Constructive.Conj; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(17,5-17,9); use=FStar.Constructive.fst(17,5-17,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Constructive.cand @u2 @u3 @x4 @x5))
     (and
      (is-FStar.Constructive.Conj @x1)
      (= @u2 (FStar.Constructive.Conj_@0 @x1))
      (= @u3 (FStar.Constructive.Conj_@1 @x1))
      (= @x4 (FStar.Constructive.Conj_@p1 @x1))
      (= @x5 (FStar.Constructive.Conj_@p2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Constructive.cand @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Constructive.cand))
  :named fuel_guarded_inversion_FStar.Constructive.cand))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
;;; Fact-ids: Name FStar.Constructive.cand; Namespace FStar.Constructive; Name FStar.Constructive.Conj; Namespace FStar.Constructive
(assert
 (! (and
   ;; def=FStar.Constructive.fst(17,5-17,9); use=FStar.Constructive.fst(17,5-17,9)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Constructive.cand@tok @u0 @u1))
     :pattern ((FStar.Constructive.cand@tok @u0 @u1))
     :qid kinding_FStar.Constructive.cand@tok))
   ;; def=FStar.Constructive.fst(17,5-17,9); use=FStar.Constructive.fst(17,5-17,9)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Constructive.cand@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Constructive.cand@tok @u0 @u1) @x2))
     :qid kinding_FStar.Constructive.cand@tok.1))
   ;; def=FStar.Constructive.fst(17,5-17,9); use=FStar.Constructive.fst(17,5-17,9)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Constructive.cand @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Constructive.cand @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Constructive.cand@tok.2)))
  :named kinding_FStar.Constructive.cand@tok))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cand; Namespace FStar.Constructive; Name FStar.Constructive.Conj; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(18,4-18,8); use=FStar.Constructive.fst(18,4-18,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Constructive.Conj_@0 (FStar.Constructive.Conj @u0 @u1 @x2 @x3 @x4 @x5)) @u0)
    :pattern ((FStar.Constructive.Conj @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Constructive.Conj_@0))
  :named projection_inverse_FStar.Constructive.Conj_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cand; Namespace FStar.Constructive; Name FStar.Constructive.Conj; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(18,4-18,8); use=FStar.Constructive.fst(18,4-18,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Constructive.Conj_@1 (FStar.Constructive.Conj @u0 @u1 @x2 @x3 @x4 @x5)) @u1)
    :pattern ((FStar.Constructive.Conj @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Constructive.Conj_@1))
  :named projection_inverse_FStar.Constructive.Conj_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cand; Namespace FStar.Constructive; Name FStar.Constructive.Conj; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(18,4-18,8); use=FStar.Constructive.fst(18,4-18,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Constructive.Conj_@h1 (FStar.Constructive.Conj @u0 @u1 @x2 @x3 @x4 @x5)) @x4)
    :pattern ((FStar.Constructive.Conj @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Constructive.Conj_@h1))
  :named projection_inverse_FStar.Constructive.Conj_@h1))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cand; Namespace FStar.Constructive; Name FStar.Constructive.Conj; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(18,4-18,8); use=FStar.Constructive.fst(18,4-18,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Constructive.Conj_@h2 (FStar.Constructive.Conj @u0 @u1 @x2 @x3 @x4 @x5)) @x5)
    :pattern ((FStar.Constructive.Conj @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Constructive.Conj_@h2))
  :named projection_inverse_FStar.Constructive.Conj_@h2))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cand; Namespace FStar.Constructive; Name FStar.Constructive.Conj; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(18,4-18,8); use=FStar.Constructive.fst(18,4-18,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Constructive.Conj_@p1 (FStar.Constructive.Conj @u0 @u1 @x2 @x3 @x4 @x5)) @x2)
    :pattern ((FStar.Constructive.Conj @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Constructive.Conj_@p1))
  :named projection_inverse_FStar.Constructive.Conj_@p1))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cand; Namespace FStar.Constructive; Name FStar.Constructive.Conj; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(18,4-18,8); use=FStar.Constructive.fst(18,4-18,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Constructive.Conj_@p2 (FStar.Constructive.Conj @u0 @u1 @x2 @x3 @x4 @x5)) @x3)
    :pattern ((FStar.Constructive.Conj @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Constructive.Conj_@p2))
  :named projection_inverse_FStar.Constructive.Conj_@p2))
; subterm ordering
;;; Fact-ids: Name FStar.Constructive.cand; Namespace FStar.Constructive; Name FStar.Constructive.Conj; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(18,4-18,8); use=FStar.Constructive.fst(18,4-18,8)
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
      (FStar.Constructive.Conj @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Constructive.cand @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Constructive.Conj @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Constructive.Conj @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Constructive.Conj @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Constructive.cand @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_FStar.Constructive.Conj))
  :named subterm_ordering_FStar.Constructive.Conj))
; name-token correspondence
;;; Fact-ids: Name FStar.Constructive.cand; Namespace FStar.Constructive; Name FStar.Constructive.Conj; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(17,5-17,9); use=FStar.Constructive.fst(17,5-17,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Constructive.cand@tok @u0 @u1) @x2) @x3)
     (FStar.Constructive.cand @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Constructive.cand@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Constructive.cand @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Constructive.cand@tok))
  :named token_correspondence_FStar.Constructive.cand@tok))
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
(push) ;; push{3
; universe local constant
(declare-fun uu___25 () Universe)
; universe local constant
(declare-fun uu___26 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p1: Type) (p2: Type).
;   Prims.hasEq p1 /\ Prims.hasEq p2 /\
;   (forall (p1: Type) (p2: Type). {:pattern Prims.hasEq (FStar.Constructive.cand p1 p2)}
;       Prims.hasEq p1 /\ Prims.hasEq p2 ==> Prims.hasEq (FStar.Constructive.cand p1 p2)) ==>
;   (forall (h1: p1) (h2: p2). Prims.hasEq p1 /\ Prims.hasEq p2)
; Context: While encoding a query
; While typechecking the top-level declaration ‘type FStar.Constructive.cand’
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
       (HasType @x0 (Tm_type uu___25))
       (HasType @x1 (Tm_type uu___26))
       ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
       (Valid
        ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
        (Prims.hasEq uu___25 @x0))
       ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
       (Valid
        ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
        (Prims.hasEq uu___26 @x1))
       ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
       (forall ((@x2 Term) (@x3 Term))
        (! (implies
          (and
           (HasType @x2 (Tm_type uu___25))
           (HasType @x3 (Tm_type uu___26))
           ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
           (Valid
            ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
            (Prims.hasEq uu___25 @x2))
           ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
           (Valid
            ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
            (Prims.hasEq uu___26 @x3)))
          ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
          (Valid
           ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
           (Prims.hasEq (U_max uu___25 uu___26) (FStar.Constructive.cand uu___25 uu___26 @x2 @x3))))
         :pattern
          ((Prims.hasEq (U_max uu___25 uu___26) (FStar.Constructive.cand uu___25 uu___26 @x2 @x3)))
         :qid @query.1)))
      ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 @x0) (HasType @x3 @x1))
         ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
         (and
          ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(18,14-18,16)
          (or
           label_1
           ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
           (Valid
            ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
            (Prims.hasEq uu___25 @x0)))
          ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(18,23-18,25)
          (or
           label_2
           ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
           (Valid
            ;; def=FStar.Constructive.fst(17,0-18,39); use=FStar.Constructive.fst(17,0-18,39)
            (Prims.hasEq uu___26 @x1)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Constructive.cand, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 3}pop
(pop) ;; 2}pop
(pop) ;; 1}pop
(push) ;; push{1
(push) ;; push{2
; Constructor
(declare-fun FStar.Constructive.IntroL (Universe Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Constructive.IntroL_@0 (Term) Universe)
; Projector
(declare-fun FStar.Constructive.IntroL_@1 (Term) Universe)
; Projector
(declare-fun FStar.Constructive.IntroL_@h (Term) Term)
; Projector
(declare-fun FStar.Constructive.IntroL_@p1 (Term) Term)
; Projector
(declare-fun FStar.Constructive.IntroL_@p2 (Term) Term)
; Constructor
(declare-fun FStar.Constructive.IntroR (Universe Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Constructive.IntroR_@0 (Term) Universe)
; Projector
(declare-fun FStar.Constructive.IntroR_@1 (Term) Universe)
; Projector
(declare-fun FStar.Constructive.IntroR_@h (Term) Term)
; Projector
(declare-fun FStar.Constructive.IntroR_@p1 (Term) Term)
; Projector
(declare-fun FStar.Constructive.IntroR_@p2 (Term) Term)
; Constructor
(declare-fun FStar.Constructive.cor (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Constructive.cor@tok (Universe Universe) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
; Discriminator definition
(define-fun is-FStar.Constructive.IntroL ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 166)
  (=
   __@x0
   (FStar.Constructive.IntroL
    (FStar.Constructive.IntroL_@0 __@x0)
    (FStar.Constructive.IntroL_@1 __@x0)
    (FStar.Constructive.IntroL_@p1 __@x0)
    (FStar.Constructive.IntroL_@p2 __@x0)
    (FStar.Constructive.IntroL_@h __@x0)))))
; Discriminator definition
(define-fun is-FStar.Constructive.IntroR ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 171)
  (=
   __@x0
   (FStar.Constructive.IntroR
    (FStar.Constructive.IntroR_@0 __@x0)
    (FStar.Constructive.IntroR_@1 __@x0)
    (FStar.Constructive.IntroR_@p1 __@x0)
    (FStar.Constructive.IntroR_@p2 __@x0)
    (FStar.Constructive.IntroR_@h __@x0)))))
; Constructor distinct
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 166 (Term_constr_id (FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Constructive.IntroL))
  :named constructor_distinct_FStar.Constructive.IntroL))
; Constructor distinct
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 171 (Term_constr_id (FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Constructive.IntroR))
  :named constructor_distinct_FStar.Constructive.IntroR))
; Constructor distinct
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(20,5-20,8); use=FStar.Constructive.fst(20,5-20,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 159 (Term_constr_id (FStar.Constructive.cor @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Constructive.cor @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Constructive.cor))
  :named constructor_distinct_FStar.Constructive.cor))
; data constructor typing elim
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Constructive.IntroL @u1 @u2 @x3 @x4 @x5)
      (FStar.Constructive.cor @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x6)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Constructive.IntroL @u1 @u2 @x3 @x4 @x5)
       (FStar.Constructive.cor @u1 @u2 @x6 @x7)))
    :qid data_elim_FStar.Constructive.IntroL))
  :named data_elim_FStar.Constructive.IntroL))
; data constructor typing elim
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Constructive.IntroR @u1 @u2 @x3 @x4 @x5)
      (FStar.Constructive.cor @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x7)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Constructive.IntroR @u1 @u2 @x3 @x4 @x5)
       (FStar.Constructive.cor @u1 @u2 @x6 @x7)))
    :qid data_elim_FStar.Constructive.IntroR))
  :named data_elim_FStar.Constructive.IntroR))
; data constructor typing intro
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x3))
     (HasTypeFuel
      @u0
      (FStar.Constructive.IntroL @u1 @u2 @x3 @x4 @x5)
      (FStar.Constructive.cor @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Constructive.IntroL @u1 @u2 @x3 @x4 @x5)
       (FStar.Constructive.cor @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Constructive.IntroL@tok))
  :named data_typing_intro_FStar.Constructive.IntroL@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x4))
     (HasTypeFuel
      @u0
      (FStar.Constructive.IntroR @u1 @u2 @x3 @x4 @x5)
      (FStar.Constructive.cor @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Constructive.IntroR @u1 @u2 @x3 @x4 @x5)
       (FStar.Constructive.cor @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Constructive.IntroR@tok))
  :named data_typing_intro_FStar.Constructive.IntroR@tok))
; fresh token
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 160 (Term_constr_id (FStar.Constructive.cor@tok @u0 @u1)))
    :pattern ((FStar.Constructive.cor@tok @u0 @u1))
    :qid fresh_token_FStar.Constructive.cor@tok))
  :named fresh_token_FStar.Constructive.cor@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(20,5-20,8); use=FStar.Constructive.fst(20,5-20,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Constructive.cor @u2 @u3 @x4 @x5))
     (or
      (and
       (is-FStar.Constructive.IntroL @x1)
       (= @u2 (FStar.Constructive.IntroL_@0 @x1))
       (= @u3 (FStar.Constructive.IntroL_@1 @x1))
       (= @x4 (FStar.Constructive.IntroL_@p1 @x1))
       (= @x5 (FStar.Constructive.IntroL_@p2 @x1)))
      (and
       (is-FStar.Constructive.IntroR @x1)
       (= @u2 (FStar.Constructive.IntroR_@0 @x1))
       (= @u3 (FStar.Constructive.IntroR_@1 @x1))
       (= @x4 (FStar.Constructive.IntroR_@p1 @x1))
       (= @x5 (FStar.Constructive.IntroR_@p2 @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Constructive.cor @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Constructive.cor))
  :named fuel_guarded_inversion_FStar.Constructive.cor))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! (and
   ;; def=FStar.Constructive.fst(20,5-20,8); use=FStar.Constructive.fst(20,5-20,8)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Constructive.cor@tok @u0 @u1))
     :pattern ((FStar.Constructive.cor@tok @u0 @u1))
     :qid kinding_FStar.Constructive.cor@tok))
   ;; def=FStar.Constructive.fst(20,5-20,8); use=FStar.Constructive.fst(20,5-20,8)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Constructive.cor@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Constructive.cor@tok @u0 @u1) @x2))
     :qid kinding_FStar.Constructive.cor@tok.1))
   ;; def=FStar.Constructive.fst(20,5-20,8); use=FStar.Constructive.fst(20,5-20,8)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Constructive.cor @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Constructive.cor @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Constructive.cor@tok.2)))
  :named kinding_FStar.Constructive.cor@tok))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroL_@0 (FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroL_@0))
  :named projection_inverse_FStar.Constructive.IntroL_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroL_@1 (FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4)) @u1)
    :pattern ((FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroL_@1))
  :named projection_inverse_FStar.Constructive.IntroL_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroL_@h (FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroL_@h))
  :named projection_inverse_FStar.Constructive.IntroL_@h))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroL_@p1 (FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroL_@p1))
  :named projection_inverse_FStar.Constructive.IntroL_@p1))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroL_@p2 (FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroL_@p2))
  :named projection_inverse_FStar.Constructive.IntroL_@p2))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroR_@0 (FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroR_@0))
  :named projection_inverse_FStar.Constructive.IntroR_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroR_@1 (FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4)) @u1)
    :pattern ((FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroR_@1))
  :named projection_inverse_FStar.Constructive.IntroR_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroR_@h (FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroR_@h))
  :named projection_inverse_FStar.Constructive.IntroR_@h))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroR_@p1 (FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroR_@p1))
  :named projection_inverse_FStar.Constructive.IntroR_@p1))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroR_@p2 (FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroR_@p2))
  :named projection_inverse_FStar.Constructive.IntroR_@p2))
; subterm ordering
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Constructive.IntroL @u1 @u2 @x3 @x4 @x5)
      (FStar.Constructive.cor @u1 @u2 @x6 @x7))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (FStar.Constructive.IntroL @u1 @u2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Constructive.IntroL @u1 @u2 @x3 @x4 @x5)
       (FStar.Constructive.cor @u1 @u2 @x6 @x7)))
    :qid subterm_ordering_FStar.Constructive.IntroL))
  :named subterm_ordering_FStar.Constructive.IntroL))
; subterm ordering
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Constructive.IntroR @u1 @u2 @x3 @x4 @x5)
      (FStar.Constructive.cor @u1 @u2 @x6 @x7))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (FStar.Constructive.IntroR @u1 @u2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Constructive.IntroR @u1 @u2 @x3 @x4 @x5)
       (FStar.Constructive.cor @u1 @u2 @x6 @x7)))
    :qid subterm_ordering_FStar.Constructive.IntroR))
  :named subterm_ordering_FStar.Constructive.IntroR))
; name-token correspondence
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(20,5-20,8); use=FStar.Constructive.fst(20,5-20,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Constructive.cor@tok @u0 @u1) @x2) @x3)
     (FStar.Constructive.cor @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Constructive.cor@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Constructive.cor @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Constructive.cor@tok))
  :named token_correspondence_FStar.Constructive.cor@tok))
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
(push) ;; push{3
; universe local constant
(declare-fun uu___36 () Universe)
; universe local constant
(declare-fun uu___37 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p1: Type) (p2: Type).
;   Prims.hasEq p1 /\ Prims.hasEq p2 /\
;   (forall (p1: Type) (p2: Type). {:pattern Prims.hasEq (FStar.Constructive.cor p1 p2)}
;       Prims.hasEq p1 /\ Prims.hasEq p2 ==> Prims.hasEq (FStar.Constructive.cor p1 p2)) ==>
;   (forall (h: p1).
;       (* - Failed to prove that the type\n    ‘FStar.Constructive.cor’\n    supports decidable equality because of this argument.\n  - Add either the ‘noeq’ or ‘unopteq’ qualifier *)
;       Prims.hasEq p1) /\
;   (forall (h: p2).
;       (* - Failed to prove that the type\n    ‘FStar.Constructive.cor’\n    supports decidable equality because of this argument.\n  - Add either the ‘noeq’ or ‘unopteq’ qualifier *)
;       Prims.hasEq p2)
; Context: While encoding a query
; While typechecking the top-level declaration ‘type FStar.Constructive.cor’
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
       (HasType @x0 (Tm_type uu___36))
       (HasType @x1 (Tm_type uu___37))
       ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
       (Valid
        ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
        (Prims.hasEq uu___36 @x0))
       ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
       (Valid
        ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
        (Prims.hasEq uu___37 @x1))
       ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
       (forall ((@x2 Term) (@x3 Term))
        (! (implies
          (and
           (HasType @x2 (Tm_type uu___36))
           (HasType @x3 (Tm_type uu___37))
           ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
           (Valid
            ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
            (Prims.hasEq uu___36 @x2))
           ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
           (Valid
            ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
            (Prims.hasEq uu___37 @x3)))
          ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
          (Valid
           ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
           (Prims.hasEq (U_max uu___36 uu___37) (FStar.Constructive.cor uu___36 uu___37 @x2 @x3))))
         :pattern
          ((Prims.hasEq (U_max uu___36 uu___37) (FStar.Constructive.cor uu___36 uu___37 @x2 @x3)))
         :qid @query.1)))
      ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
      (and
       ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 @x0)
          ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(21,15-21,17)
          (or
           label_1
           ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
           (Valid
            ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
            (Prims.hasEq uu___36 @x0))))
         :qid @query.2))
       ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 @x1)
          ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(22,15-22,17)
          (or
           label_2
           ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
           (Valid
            ;; def=FStar.Constructive.fst(20,0-22,30); use=FStar.Constructive.fst(20,0-22,30)
            (Prims.hasEq uu___37 @x1))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Constructive.cor, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 3}pop
(pop) ;; 2}pop
(pop) ;; 1}pop
; Constructor
(declare-fun FStar.Constructive.IntroL (Universe Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Constructive.IntroL_@0 (Term) Universe)
; Projector
(declare-fun FStar.Constructive.IntroL_@1 (Term) Universe)
; Projector
(declare-fun FStar.Constructive.IntroL_@h (Term) Term)
; Projector
(declare-fun FStar.Constructive.IntroL_@p1 (Term) Term)
; Projector
(declare-fun FStar.Constructive.IntroL_@p2 (Term) Term)
; Constructor
(declare-fun FStar.Constructive.IntroR (Universe Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Constructive.IntroR_@0 (Term) Universe)
; Projector
(declare-fun FStar.Constructive.IntroR_@1 (Term) Universe)
; Projector
(declare-fun FStar.Constructive.IntroR_@h (Term) Term)
; Projector
(declare-fun FStar.Constructive.IntroR_@p1 (Term) Term)
; Projector
(declare-fun FStar.Constructive.IntroR_@p2 (Term) Term)
; Constructor
(declare-fun FStar.Constructive.cor (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Constructive.cor@tok (Universe Universe) Term)
(declare-fun FStar.Constructive.uu___is_IntroL (Universe Universe Term Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Tm_refine_020ee4899551dc92d9ebf626b6797d44 (Universe Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; Discriminator definition
(define-fun is-FStar.Constructive.IntroL ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 182)
  (=
   __@x0
   (FStar.Constructive.IntroL
    (FStar.Constructive.IntroL_@0 __@x0)
    (FStar.Constructive.IntroL_@1 __@x0)
    (FStar.Constructive.IntroL_@p1 __@x0)
    (FStar.Constructive.IntroL_@p2 __@x0)
    (FStar.Constructive.IntroL_@h __@x0)))))
; Discriminator definition
(define-fun is-FStar.Constructive.IntroR ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 187)
  (=
   __@x0
   (FStar.Constructive.IntroR
    (FStar.Constructive.IntroR_@0 __@x0)
    (FStar.Constructive.IntroR_@1 __@x0)
    (FStar.Constructive.IntroR_@p1 __@x0)
    (FStar.Constructive.IntroR_@p2 __@x0)
    (FStar.Constructive.IntroR_@h __@x0)))))
; Assumption: FStar.Constructive.cor__uu___haseq
;;; Fact-ids: Name FStar.Constructive.cor__uu___haseq; Namespace FStar.Constructive
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_type @u1))
        (Valid (Prims.hasEq @u0 @x2))
        (Valid (Prims.hasEq @u1 @x3)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Constructive.cor @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (FStar.Constructive.cor @u0 @u1 @x2 @x3)))
      :qid assumption_FStar.Constructive.cor__uu___haseq.1))
    :qid assumption_FStar.Constructive.cor__uu___haseq))
  :named assumption_FStar.Constructive.cor__uu___haseq))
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
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 182 (Term_constr_id (FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Constructive.IntroL))
  :named constructor_distinct_FStar.Constructive.IntroL))
; Constructor distinct
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 187 (Term_constr_id (FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Constructive.IntroR))
  :named constructor_distinct_FStar.Constructive.IntroR))
; Constructor distinct
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(20,5-20,8); use=FStar.Constructive.fst(20,5-20,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 175 (Term_constr_id (FStar.Constructive.cor @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Constructive.cor @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Constructive.cor))
  :named constructor_distinct_FStar.Constructive.cor))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; data constructor typing elim
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Constructive.IntroL @u1 @u2 @x3 @x4 @x5)
      (FStar.Constructive.cor @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x6)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Constructive.IntroL @u1 @u2 @x3 @x4 @x5)
       (FStar.Constructive.cor @u1 @u2 @x6 @x7)))
    :qid data_elim_FStar.Constructive.IntroL))
  :named data_elim_FStar.Constructive.IntroL))
; data constructor typing elim
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Constructive.IntroR @u1 @u2 @x3 @x4 @x5)
      (FStar.Constructive.cor @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x7)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Constructive.IntroR @u1 @u2 @x3 @x4 @x5)
       (FStar.Constructive.cor @u1 @u2 @x6 @x7)))
    :qid data_elim_FStar.Constructive.IntroR))
  :named data_elim_FStar.Constructive.IntroR))
; data constructor typing intro
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x3))
     (HasTypeFuel
      @u0
      (FStar.Constructive.IntroL @u1 @u2 @x3 @x4 @x5)
      (FStar.Constructive.cor @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Constructive.IntroL @u1 @u2 @x3 @x4 @x5)
       (FStar.Constructive.cor @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Constructive.IntroL@tok))
  :named data_typing_intro_FStar.Constructive.IntroL@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x4))
     (HasTypeFuel
      @u0
      (FStar.Constructive.IntroR @u1 @u2 @x3 @x4 @x5)
      (FStar.Constructive.cor @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Constructive.IntroR @u1 @u2 @x3 @x4 @x5)
       (FStar.Constructive.cor @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Constructive.IntroR@tok))
  :named data_typing_intro_FStar.Constructive.IntroR@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.Constructive.uu___is_IntroL; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Constructive.uu___is_IntroL @u0 @u1 @x2 @x3 @x4)
     (BoxBool (is-FStar.Constructive.IntroL @x4)))
    :pattern ((FStar.Constructive.uu___is_IntroL @u0 @u1 @x2 @x3 @x4))
    :qid disc_equation_FStar.Constructive.IntroL))
  :named disc_equation_FStar.Constructive.IntroL))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; fresh token
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 176 (Term_constr_id (FStar.Constructive.cor@tok @u0 @u1)))
    :pattern ((FStar.Constructive.cor@tok @u0 @u1))
    :qid fresh_token_FStar.Constructive.cor@tok))
  :named fresh_token_FStar.Constructive.cor@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(20,5-20,8); use=FStar.Constructive.fst(20,5-20,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Constructive.cor @u2 @u3 @x4 @x5))
     (or
      (and
       (is-FStar.Constructive.IntroL @x1)
       (= @u2 (FStar.Constructive.IntroL_@0 @x1))
       (= @u3 (FStar.Constructive.IntroL_@1 @x1))
       (= @x4 (FStar.Constructive.IntroL_@p1 @x1))
       (= @x5 (FStar.Constructive.IntroL_@p2 @x1)))
      (and
       (is-FStar.Constructive.IntroR @x1)
       (= @u2 (FStar.Constructive.IntroR_@0 @x1))
       (= @u3 (FStar.Constructive.IntroR_@1 @x1))
       (= @x4 (FStar.Constructive.IntroR_@p1 @x1))
       (= @x5 (FStar.Constructive.IntroR_@p2 @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Constructive.cor @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Constructive.cor))
  :named fuel_guarded_inversion_FStar.Constructive.cor))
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
; haseq for Tm_refine_020ee4899551dc92d9ebf626b6797d44
;;; Fact-ids: Name FStar.Constructive.__proj__IntroL__item__h; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_020ee4899551dc92d9ebf626b6797d44 @u0 @u1 @x2 @x3)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Constructive.cor @u0 @u1 @x2 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_020ee4899551dc92d9ebf626b6797d44 @u0 @u1 @x2 @x3))))
    :qid haseqTm_refine_020ee4899551dc92d9ebf626b6797d44))
  :named haseqTm_refine_020ee4899551dc92d9ebf626b6797d44))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! (and
   ;; def=FStar.Constructive.fst(20,5-20,8); use=FStar.Constructive.fst(20,5-20,8)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Constructive.cor@tok @u0 @u1))
     :pattern ((FStar.Constructive.cor@tok @u0 @u1))
     :qid kinding_FStar.Constructive.cor@tok))
   ;; def=FStar.Constructive.fst(20,5-20,8); use=FStar.Constructive.fst(20,5-20,8)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Constructive.cor@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Constructive.cor@tok @u0 @u1) @x2))
     :qid kinding_FStar.Constructive.cor@tok.1))
   ;; def=FStar.Constructive.fst(20,5-20,8); use=FStar.Constructive.fst(20,5-20,8)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Constructive.cor @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Constructive.cor @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Constructive.cor@tok.2)))
  :named kinding_FStar.Constructive.cor@tok))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroL_@0 (FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroL_@0))
  :named projection_inverse_FStar.Constructive.IntroL_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroL_@1 (FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4)) @u1)
    :pattern ((FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroL_@1))
  :named projection_inverse_FStar.Constructive.IntroL_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroL_@h (FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroL_@h))
  :named projection_inverse_FStar.Constructive.IntroL_@h))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroL_@p1 (FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroL_@p1))
  :named projection_inverse_FStar.Constructive.IntroL_@p1))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroL_@p2 (FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Constructive.IntroL @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroL_@p2))
  :named projection_inverse_FStar.Constructive.IntroL_@p2))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroR_@0 (FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroR_@0))
  :named projection_inverse_FStar.Constructive.IntroR_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroR_@1 (FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4)) @u1)
    :pattern ((FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroR_@1))
  :named projection_inverse_FStar.Constructive.IntroR_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroR_@h (FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroR_@h))
  :named projection_inverse_FStar.Constructive.IntroR_@h))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroR_@p1 (FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroR_@p1))
  :named projection_inverse_FStar.Constructive.IntroR_@p1))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Constructive.IntroR_@p2 (FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Constructive.IntroR @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Constructive.IntroR_@p2))
  :named projection_inverse_FStar.Constructive.IntroR_@p2))
; refinement_interpretation
;;; Fact-ids: Name FStar.Constructive.__proj__IntroL__item__h; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_020ee4899551dc92d9ebf626b6797d44 @u2 @u3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Constructive.cor @u2 @u3 @x4 @x5))
      ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
      (BoxBool_proj_0 (FStar.Constructive.uu___is_IntroL @u2 @u3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_020ee4899551dc92d9ebf626b6797d44 @u2 @u3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_020ee4899551dc92d9ebf626b6797d44))
  :named refinement_interpretation_Tm_refine_020ee4899551dc92d9ebf626b6797d44))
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
;;; Fact-ids: Name FStar.Constructive.__proj__IntroL__item__h; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_020ee4899551dc92d9ebf626b6797d44 @u0 @u1 @x2 @x3)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_020ee4899551dc92d9ebf626b6797d44 @u0 @u1 @x2 @x3)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_020ee4899551dc92d9ebf626b6797d44))
  :named refinement_kinding_Tm_refine_020ee4899551dc92d9ebf626b6797d44))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; subterm ordering
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Constructive.IntroL @u1 @u2 @x3 @x4 @x5)
      (FStar.Constructive.cor @u1 @u2 @x6 @x7))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (FStar.Constructive.IntroL @u1 @u2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Constructive.IntroL @u1 @u2 @x3 @x4 @x5)
       (FStar.Constructive.cor @u1 @u2 @x6 @x7)))
    :qid subterm_ordering_FStar.Constructive.IntroL))
  :named subterm_ordering_FStar.Constructive.IntroL))
; subterm ordering
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Constructive.IntroR @u1 @u2 @x3 @x4 @x5)
      (FStar.Constructive.cor @u1 @u2 @x6 @x7))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (FStar.Constructive.IntroR @u1 @u2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Constructive.IntroR @u1 @u2 @x3 @x4 @x5)
       (FStar.Constructive.cor @u1 @u2 @x6 @x7)))
    :qid subterm_ordering_FStar.Constructive.IntroR))
  :named subterm_ordering_FStar.Constructive.IntroR))
; name-token correspondence
;;; Fact-ids: Name FStar.Constructive.cor; Namespace FStar.Constructive; Name FStar.Constructive.IntroL; Namespace FStar.Constructive; Name FStar.Constructive.IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(20,5-20,8); use=FStar.Constructive.fst(20,5-20,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Constructive.cor@tok @u0 @u1) @x2) @x3)
     (FStar.Constructive.cor @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Constructive.cor@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Constructive.cor @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Constructive.cor@tok))
  :named token_correspondence_FStar.Constructive.cor@tok))
; free var typing
;;; Fact-ids: Name FStar.Constructive.uu___is_IntroL; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,4-21,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Constructive.cor @u0 @u1 @x2 @x3)))
     (HasType (FStar.Constructive.uu___is_IntroL @u0 @u1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.Constructive.uu___is_IntroL @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Constructive.uu___is_IntroL))
  :named typing_FStar.Constructive.uu___is_IntroL))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___36 () Universe)
; universe local constant
(declare-fun uu___37 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p1: Type) (p2: Type) (projectee: _: FStar.Constructive.cor p1 p2 {IntroL? _}).
;   (* - Could not prove post-condition *) ~(IntroL? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__IntroL__item__h’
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
       (HasType @x0 (Tm_type uu___36))
       (HasType @x1 (Tm_type uu___37))
       (HasType @x2 (Tm_refine_020ee4899551dc92d9ebf626b6797d44 uu___36 uu___37 @x0 @x1))
       ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,13-21,14)
       (not
        ;; def=FStar.Constructive.fst(21,4-21,10); use=FStar.Constructive.fst(21,13-21,14)
        (BoxBool_proj_0 (FStar.Constructive.uu___is_IntroL uu___36 uu___37 @x0 @x1 @x2))))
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

; QUERY ID: (FStar.Constructive.__proj__IntroL__item__h, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Constructive.uu___is_IntroR (Universe Universe Term Term Term) Term)
(declare-fun Tm_refine_3f858de4a1792bf20877e99abd36ca38 (Universe Universe Term Term) Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Constructive.uu___is_IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Constructive.uu___is_IntroR @u0 @u1 @x2 @x3 @x4)
     (BoxBool (is-FStar.Constructive.IntroR @x4)))
    :pattern ((FStar.Constructive.uu___is_IntroR @u0 @u1 @x2 @x3 @x4))
    :qid disc_equation_FStar.Constructive.IntroR))
  :named disc_equation_FStar.Constructive.IntroR))
; haseq for Tm_refine_3f858de4a1792bf20877e99abd36ca38
;;; Fact-ids: Name FStar.Constructive.__proj__IntroR__item__h; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_3f858de4a1792bf20877e99abd36ca38 @u0 @u1 @x2 @x3)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Constructive.cor @u0 @u1 @x2 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_3f858de4a1792bf20877e99abd36ca38 @u0 @u1 @x2 @x3))))
    :qid haseqTm_refine_3f858de4a1792bf20877e99abd36ca38))
  :named haseqTm_refine_3f858de4a1792bf20877e99abd36ca38))
; refinement_interpretation
;;; Fact-ids: Name FStar.Constructive.__proj__IntroR__item__h; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3f858de4a1792bf20877e99abd36ca38 @u2 @u3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Constructive.cor @u2 @u3 @x4 @x5))
      ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
      (BoxBool_proj_0 (FStar.Constructive.uu___is_IntroR @u2 @u3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3f858de4a1792bf20877e99abd36ca38 @u2 @u3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3f858de4a1792bf20877e99abd36ca38))
  :named refinement_interpretation_Tm_refine_3f858de4a1792bf20877e99abd36ca38))
; refinement kinding
;;; Fact-ids: Name FStar.Constructive.__proj__IntroR__item__h; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_3f858de4a1792bf20877e99abd36ca38 @u0 @u1 @x2 @x3)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_3f858de4a1792bf20877e99abd36ca38 @u0 @u1 @x2 @x3)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_3f858de4a1792bf20877e99abd36ca38))
  :named refinement_kinding_Tm_refine_3f858de4a1792bf20877e99abd36ca38))
; free var typing
;;; Fact-ids: Name FStar.Constructive.uu___is_IntroR; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,4-22,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Constructive.cor @u0 @u1 @x2 @x3)))
     (HasType (FStar.Constructive.uu___is_IntroR @u0 @u1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.Constructive.uu___is_IntroR @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Constructive.uu___is_IntroR))
  :named typing_FStar.Constructive.uu___is_IntroR))
(push) ;; push{1
; universe local constant
(declare-fun uu___36 () Universe)
; universe local constant
(declare-fun uu___37 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p1: Type) (p2: Type) (projectee: _: FStar.Constructive.cor p1 p2 {IntroR? _}).
;   (* - Could not prove post-condition *) ~(IntroR? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__IntroR__item__h’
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
       (HasType @x0 (Tm_type uu___36))
       (HasType @x1 (Tm_type uu___37))
       (HasType @x2 (Tm_refine_3f858de4a1792bf20877e99abd36ca38 uu___36 uu___37 @x0 @x1))
       ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,13-22,14)
       (not
        ;; def=FStar.Constructive.fst(22,4-22,10); use=FStar.Constructive.fst(22,13-22,14)
        (BoxBool_proj_0 (FStar.Constructive.uu___is_IntroR uu___36 uu___37 @x0 @x1 @x2))))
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

; QUERY ID: (FStar.Constructive.__proj__IntroR__item__h, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.Constructive.Refl (Universe Term Term) Term)
; Constructor base
(declare-fun FStar.Constructive.Refl@base (Universe) Term)
; Projector
(declare-fun FStar.Constructive.Refl_@0 (Term) Universe)
; Constructor
(declare-fun FStar.Constructive.ceq (Universe Term Term Term) Term)
; token
(declare-fun FStar.Constructive.ceq@tok (Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; Discriminator definition
(define-fun is-FStar.Constructive.Refl ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 277)
  (exists ((@x0 Term) (@x1 Term))
   (! (= __@x0 (FStar.Constructive.Refl (FStar.Constructive.Refl_@0 __@x0) @x0 @x1))
    :qid is-FStar.Constructive.Refl))))
; interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x1 @u2 @u3))
     (and
      ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (Tm_type @u2)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x1 @u2 @u3)))
    :qid Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
  :named Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
; Constructor base
;;; Fact-ids: Name FStar.Constructive.ceq; Namespace FStar.Constructive; Name FStar.Constructive.Refl; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(36,4-36,8); use=FStar.Constructive.fst(36,4-36,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (is-FStar.Constructive.Refl (FStar.Constructive.Refl @u0 @x1 @x2))
     (= (FStar.Constructive.Refl @u0 @x1 @x2) (FStar.Constructive.Refl@base @u0)))
    :pattern ((FStar.Constructive.Refl @u0 @x1 @x2))
    :qid constructor_base_FStar.Constructive.Refl))
  :named constructor_base_FStar.Constructive.Refl))
; Constructor distinct
;;; Fact-ids: Name FStar.Constructive.ceq; Namespace FStar.Constructive; Name FStar.Constructive.Refl; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(36,4-36,8); use=FStar.Constructive.fst(36,4-36,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 277 (Term_constr_id (FStar.Constructive.Refl @u0 @x1 @x2)))
    :pattern ((FStar.Constructive.Refl @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Constructive.Refl))
  :named constructor_distinct_FStar.Constructive.Refl))
; Constructor distinct
;;; Fact-ids: Name FStar.Constructive.ceq; Namespace FStar.Constructive; Name FStar.Constructive.Refl; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(35,5-35,8); use=FStar.Constructive.fst(35,5-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 270 (Term_constr_id (FStar.Constructive.ceq @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Constructive.ceq @u0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.Constructive.ceq))
  :named constructor_distinct_FStar.Constructive.ceq))
; data constructor typing elim
;;; Fact-ids: Name FStar.Constructive.ceq; Namespace FStar.Constructive; Name FStar.Constructive.Refl; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(36,4-36,8); use=FStar.Constructive.fst(36,4-36,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Constructive.Refl @u1 @x2 @x3)
      (FStar.Constructive.ceq @u1 @x4 @x5 @x6))
     (and (= @x5 @x6) (HasTypeFuel @u0 @x4 (Tm_type @u1)) (HasTypeFuel @u0 @x5 @x4)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Constructive.Refl @u1 @x2 @x3)
       (FStar.Constructive.ceq @u1 @x4 @x5 @x6)))
    :qid data_elim_FStar.Constructive.Refl))
  :named data_elim_FStar.Constructive.Refl))
; data constructor typing intro
;;; Fact-ids: Name FStar.Constructive.ceq; Namespace FStar.Constructive; Name FStar.Constructive.Refl; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(36,4-36,8); use=FStar.Constructive.fst(36,4-36,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x2 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x2) (= @x3 @x4))
     (HasTypeFuel @u0 (FStar.Constructive.Refl @u1 @x2 @x3) (FStar.Constructive.ceq @u1 @x2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Constructive.Refl @u1 @x2 @x3)
       (FStar.Constructive.ceq @u1 @x2 @x3 @x4)))
    :qid data_typing_intro_FStar.Constructive.Refl@tok))
  :named data_typing_intro_FStar.Constructive.Refl@tok))
; fresh token
;;; Fact-ids: Name FStar.Constructive.ceq; Namespace FStar.Constructive; Name FStar.Constructive.Refl; Namespace FStar.Constructive
(assert
 (! (forall ((@u0 Universe))
   (! (= 271 (Term_constr_id (FStar.Constructive.ceq@tok @u0)))
    :pattern ((FStar.Constructive.ceq@tok @u0))
    :qid fresh_token_FStar.Constructive.ceq@tok))
  :named fresh_token_FStar.Constructive.ceq@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Constructive.ceq; Namespace FStar.Constructive; Name FStar.Constructive.Refl; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(35,5-35,8); use=FStar.Constructive.fst(35,5-35,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Constructive.ceq @u2 @x3 @x4 @x5))
     (and (is-FStar.Constructive.Refl @x1) (= @u2 (FStar.Constructive.Refl_@0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Constructive.ceq @u2 @x3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Constructive.ceq))
  :named fuel_guarded_inversion_FStar.Constructive.ceq))
;;; Fact-ids: Name FStar.Constructive.ceq; Namespace FStar.Constructive; Name FStar.Constructive.Refl; Namespace FStar.Constructive
(assert
 (! (and
   ;; def=FStar.Constructive.fst(35,5-35,8); use=FStar.Constructive.fst(35,5-35,8)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Constructive.ceq@tok @u0))
     :pattern ((FStar.Constructive.ceq@tok @u0))
     :qid kinding_FStar.Constructive.ceq@tok))
   ;; def=FStar.Constructive.fst(35,5-35,8); use=FStar.Constructive.fst(35,5-35,8)
   (forall ((@u0 Universe) (@x1 Term))
    (! (IsTotFun (ApplyTT (FStar.Constructive.ceq@tok @u0) @x1))
     :pattern ((ApplyTT (FStar.Constructive.ceq@tok @u0) @x1))
     :qid kinding_FStar.Constructive.ceq@tok.1))
   ;; def=FStar.Constructive.fst(35,5-35,8); use=FStar.Constructive.fst(35,5-35,8)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.Constructive.ceq@tok @u0) @x1) @x2))
     :pattern ((ApplyTT (ApplyTT (FStar.Constructive.ceq@tok @u0) @x1) @x2))
     :qid kinding_FStar.Constructive.ceq@tok.2))
   ;; def=FStar.Constructive.fst(35,5-35,8); use=FStar.Constructive.fst(35,5-35,8)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 @x1))
      (HasType (FStar.Constructive.ceq @u0 @x1 @x2 @x3) (Tm_type U_zero)))
     :pattern ((FStar.Constructive.ceq @u0 @x1 @x2 @x3))
     :qid kinding_FStar.Constructive.ceq@tok.3)))
  :named kinding_FStar.Constructive.ceq@tok))
; Projection inverse
;;; Fact-ids: Name FStar.Constructive.ceq; Namespace FStar.Constructive; Name FStar.Constructive.Refl; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(36,4-36,8); use=FStar.Constructive.fst(36,4-36,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Constructive.Refl_@0 (FStar.Constructive.Refl @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Constructive.Refl @u0 @x1 @x2))
    :qid projection_inverse_FStar.Constructive.Refl_@0))
  :named projection_inverse_FStar.Constructive.Refl_@0))
; name-token correspondence
;;; Fact-ids: Name FStar.Constructive.ceq; Namespace FStar.Constructive; Name FStar.Constructive.Refl; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(35,5-35,8); use=FStar.Constructive.fst(35,5-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (FStar.Constructive.ceq@tok @u0) @x1) @x2) @x3)
     (FStar.Constructive.ceq @u0 @x1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.Constructive.ceq@tok @u0) @x1) @x2) @x3))
    :pattern ((FStar.Constructive.ceq @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.Constructive.ceq@tok))
  :named token_correspondence_FStar.Constructive.ceq@tok))
(push) ;; push{1
; universe local constant
(declare-fun uu___34 () Universe)
; universe local constant
(declare-fun uu___35 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (x: a) (p: (_: a -> Type)) (f: p x) (y: a) (_: FStar.Constructive.ceq x y).
;   (* - Could not prove post-condition *) x == y
; Context: While encoding a query
; While typechecking the top-level declaration ‘let eq_ind’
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
       (HasType @x0 (Tm_type uu___34))
       (HasType @x1 @x0)
       (HasType @x2 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 uu___35 uu___34))
       (HasType @x3 (ApplyTT @x2 @x1))
       (HasType @x4 @x0)
       (HasType @x5 (FStar.Constructive.ceq uu___34 @x0 @x1 @x4)))
      ;; def=FStar.Constructive.fst(42,14-42,21); use=FStar.Constructive.fst(42,26-42,27)
      (or
       label_1
       ;; def=FStar.Constructive.fst(42,14-42,21); use=FStar.Constructive.fst(42,26-42,27)
       (= @x1 @x4)))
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

; QUERY ID: (FStar.Constructive.eq_ind, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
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
; Assumption: FStar.Constructive.ceq__uu___haseq
;;; Fact-ids: Name FStar.Constructive.ceq__uu___haseq; Namespace FStar.Constructive
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (HasType @x2 @x1)
        (HasType @x3 @x1)
        (Valid (Prims.hasEq @u0 @x1)))
       (Valid (Prims.hasEq U_zero (FStar.Constructive.ceq @u0 @x1 @x2 @x3))))
      :pattern ((Prims.hasEq U_zero (FStar.Constructive.ceq @u0 @x1 @x2 @x3)))
      :qid assumption_FStar.Constructive.ceq__uu___haseq.1))
    :qid assumption_FStar.Constructive.ceq__uu___haseq))
  :named assumption_FStar.Constructive.ceq__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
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
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0{Prims.hasEq a}) (x: a) (y: a) (h: FStar.Constructive.ceq x y).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). x = y ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ceq_eq’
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
       (HasType @x0 Tm_refine_9d6af3f3535473623f7aec2f0501897f)
       (HasType @x1 @x0)
       (HasType @x2 @x0)
       (HasType @x3 (FStar.Constructive.ceq U_zero @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Constructive.fst(45,24-45,26)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Constructive.fst(44,70-44,77); use=FStar.Constructive.fst(45,24-45,26)
              (or
               label_2
               ;; def=FStar.Constructive.fst(44,70-44,77); use=FStar.Constructive.fst(45,24-45,26)
               (= @x1 @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Constructive.fst(45,24-45,26)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Constructive.fst(45,24-45,26)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Constructive.fst(45,24-45,26)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Constructive.fst(45,24-45,26)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x4 @x5)))
           :qid @query.3)))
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

; QUERY ID: (FStar.Constructive.ceq_eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___40 () Universe)
; universe local constant
(declare-fun uu___41 () Universe)
(declare-fun label_1 () Bool)
; _: a -> Prims.GTot b
(declare-fun Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd (Term Term Universe Universe) Term)
; kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Constructive.fst(49,20-49,24); use=FStar.Constructive.fst(49,20-49,24)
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
 (! ;; def=FStar.Constructive.fst(49,20-49,24); use=FStar.Constructive.fst(49,20-49,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u4 @u5)))
    :qid FStar.Constructive_pre_typing_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
  :named FStar.Constructive_pre_typing_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
; interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Constructive.fst(49,20-49,24); use=FStar.Constructive.fst(49,20-49,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x2 @u3 @u4))
     ;; def=FStar.Constructive.fst(49,20-49,24); use=FStar.Constructive.fst(49,20-49,24)
     (forall ((@x5 Term))
      (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
       :pattern ((ApplyTT @x0 @x5))
       :qid FStar.Constructive_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x2 @u3 @u4)))
    :qid FStar.Constructive_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
  :named FStar.Constructive_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (x: a)
;   (y: a)
;   (h: FStar.Constructive.ceq x y)
;   (f: (_: a -> Prims.GTot b)).
;   (* - Could not prove post-condition *)
;   forall (any_result: FStar.Constructive.ceq (f x) (f x)).
;     FStar.Constructive.Refl == any_result ==> x == y
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ceq_congruence’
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
       (HasType @x0 (Tm_type uu___40))
       (HasType @x1 (Tm_type uu___41))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Constructive.ceq uu___40 @x0 @x2 @x3))
       (HasType @x5 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 uu___40 uu___41)))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Constructive.fst(49,37-49,51)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (FStar.Constructive.ceq uu___41 @x1 (ApplyTT @x5 @x2) (ApplyTT @x5 @x2)))
          ;; def=FStar.Constructive.fst(48,45-49,51); use=FStar.Constructive.fst(49,37-49,51)
          (= (FStar.Constructive.Refl uu___41 @x1 (ApplyTT @x5 @x2)) @x6))
         ;; def=FStar.Constructive.fst(49,26-49,30); use=FStar.Constructive.fst(49,37-49,51)
         (or
          label_1
          ;; def=FStar.Constructive.fst(49,26-49,30); use=FStar.Constructive.fst(49,37-49,51)
          (= @x2 @x3)))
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

; QUERY ID: (FStar.Constructive.ceq_congruence, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___26 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (x: a) (y: a) (h: FStar.Constructive.ceq x y).
;   (* - Could not prove post-condition *) y == x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ceq_symm’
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
       (HasType @x0 (Tm_type uu___26))
       (HasType @x1 @x0)
       (HasType @x2 @x0)
       (HasType @x3 (FStar.Constructive.ceq uu___26 @x0 @x1 @x2)))
      ;; def=FStar.Constructive.fst(52,17-52,21); use=FStar.Constructive.fst(52,26-52,30)
      (or
       label_1
       ;; def=FStar.Constructive.fst(52,17-52,21); use=FStar.Constructive.fst(52,26-52,30)
       (= @x2 @x1)))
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

; QUERY ID: (FStar.Constructive.ceq_symm, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___38 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (x: a)
;   (y: a)
;   (z: a)
;   (hxy: FStar.Constructive.ceq x y)
;   (hyz: FStar.Constructive.ceq y z).
;   (* - Could not prove post-condition *) x == z
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ceq_trans’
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
       (HasType @x0 (Tm_type uu___38))
       (HasType @x1 @x0)
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Constructive.ceq uu___38 @x0 @x1 @x2))
       (HasType @x5 (FStar.Constructive.ceq uu___38 @x0 @x2 @x3)))
      ;; def=FStar.Constructive.fst(55,18-55,25); use=FStar.Constructive.fst(55,36-55,40)
      (or
       label_1
       ;; def=FStar.Constructive.fst(55,18-55,25); use=FStar.Constructive.fst(55,36-55,40)
       (= @x1 @x3)))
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

; QUERY ID: (FStar.Constructive.ceq_trans, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.Constructive.cfalse () Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Constructive.cfalse; Namespace FStar.Constructive
(assert
 (! (= 380 (Term_constr_id FStar.Constructive.cfalse))
  :named constructor_distinct_FStar.Constructive.cfalse))
; inversion axiom
;;; Fact-ids: Name FStar.Constructive.cfalse; Namespace FStar.Constructive
(assert
 (! ;; def=FStar.Constructive.fst(61,5-61,11); use=FStar.Constructive.fst(61,5-61,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.Constructive.cfalse) false)
    :pattern ((HasTypeFuel @u0 @x1 FStar.Constructive.cfalse))
    :qid fuel_guarded_inversion_FStar.Constructive.cfalse))
  :named fuel_guarded_inversion_FStar.Constructive.cfalse))
;;; Fact-ids: Name FStar.Constructive.cfalse; Namespace FStar.Constructive
(assert
 (! (HasType FStar.Constructive.cfalse (Tm_type U_zero))
  :named kinding_FStar.Constructive.cfalse@tok))
(push) ;; push{1
; universe local constant
(declare-fun uu___8 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (f: FStar.Constructive.cfalse).
;   (* - Could not prove post-condition *) Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cfalse_elim’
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
    (! (implies (and (HasType @x0 (Tm_type uu___8)) (HasType @x1 FStar.Constructive.cfalse)) label_1)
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

; QUERY ID: (FStar.Constructive.cfalse_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___8 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (x: FStar.Constructive.cfalse).
;   (* - Could not prove post-condition *) Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let false_elim2’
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
    (! (implies (and (HasType @x0 (Tm_type uu___8)) (HasType @x1 FStar.Constructive.cfalse)) label_1)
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

; QUERY ID: (FStar.Constructive.false_elim2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_f1ecc6ab6882a651504f328937700647 () Term)
; haseq for Tm_refine_f1ecc6ab6882a651504f328937700647
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f1ecc6ab6882a651504f328937700647))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_f1ecc6ab6882a651504f328937700647))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(626,26-626,42); use=FStar.Pervasives.fsti(626,26-626,42)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff (HasTypeFuel @u0 @x1 Tm_refine_f1ecc6ab6882a651504f328937700647) false)
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f1ecc6ab6882a651504f328937700647))
    :qid refinement_interpretation_Tm_refine_f1ecc6ab6882a651504f328937700647))
  :named refinement_interpretation_Tm_refine_f1ecc6ab6882a651504f328937700647))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! (HasType Tm_refine_f1ecc6ab6882a651504f328937700647 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f1ecc6ab6882a651504f328937700647))
(push) ;; push{1
; universe local constant
(declare-fun uu___14 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (u90: u91: Prims.unit{Prims.l_False}).
;   (* - Could not prove post-condition *) Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let false_elim’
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
      (and (HasType @x0 (Tm_type uu___14)) (HasType @x1 Tm_refine_f1ecc6ab6882a651504f328937700647))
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

; QUERY ID: (FStar.Constructive.false_elim, 1)
; STATUS: unsat
