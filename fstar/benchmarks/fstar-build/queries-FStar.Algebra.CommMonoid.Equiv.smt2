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
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ (Universe Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@0 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@a (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@eq (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity (Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq (Universe Term Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok (Universe) Term)
; Constructor
(declare-fun FStar.Algebra.CommMonoid.Equiv.equiv (Universe Term) Term)
; token
(declare-fun FStar.Algebra.CommMonoid.Equiv.equiv@tok (Universe) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
; x: a -> Lemma (ensures eq x x)
(declare-fun Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 (Term Term Universe) Term)
; x: a -> y: a -> Lemma (requires eq x y) (ensures eq y x)
(declare-fun Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd (Term Term Universe) Term)
; x: a -> y: a -> z: a -> Lemma (requires eq x y /\ eq y z) (ensures eq x z)
(declare-fun Tm_arrow_c50dacffbddc8b7e8983e24975dde472 (Term Term Universe) Term)
; _: a -> _: a -> prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; projectee: equiv a -> _: a -> _: a -> prop
(declare-fun Tm_arrow_fab84e6afc892ca93c78ca3949230b64 (Universe) Term)
(declare-fun Tm_refine_08c147be678c982b4c352f75d8eec630 (Term Term Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a (Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_b85d2a162d78f833de0a4223b666960d (Term Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Algebra.CommMonoid.Equiv.EQ ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 122)
  (=
   __@x0
   (FStar.Algebra.CommMonoid.Equiv.EQ
    (FStar.Algebra.CommMonoid.Equiv.EQ_@0 __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@a __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@eq __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity __@x0)))))
; interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,19-23,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,19-23,40)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x2 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
; interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
           (ApplyTT (ApplyTT @x1 @x4) @x5))
          (HasType @x4 @x2)
          (HasType @x5 @x2))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_b85d2a162d78f833de0a4223b666960d @x1 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x2) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
; interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
           (ApplyTT (ApplyTT @x1 @x4) @x5))
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
           (ApplyTT (ApplyTT @x1 @x5) @x6))
          (HasType @x4 @x2)
          (HasType @x5 @x2)
          (HasType @x6 @x2))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_08c147be678c982b4c352f75d8eec630 @x1 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x2) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x2) (HasType @x5 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u1)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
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
; Assumption: FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
         (! (implies
           (and
            (HasType @x2 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
            (HasType @x3 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u0))
            (HasType @x4 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x2 @x1 @u0))
            (HasType @x5 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x2 @x1 @u0)))
           (and
            (Valid (Prims.hasEq @u0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x2 @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x2 @x1 @u0)))))
          :qid assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq.2)))
       (Valid (Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
      :qid assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq.1))
    :qid assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq))
  :named assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 122 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.EQ))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.EQ))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 104 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.equiv))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.equiv))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x7 @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x7 @x3 @u1))
      (HasTypeFuel @u0 @x5 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x3 @x7 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x3 @x7 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7)))
    :qid data_elim_FStar.Algebra.CommMonoid.Equiv.EQ))
  :named data_elim_FStar.Algebra.CommMonoid.Equiv.EQ))
; data constructor typing intro
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x2 @x3 @u1))
      (HasTypeFuel @u0 @x5 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x3 @x2 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x3 @x2 @u1)))
     (HasTypeFuel
      @u0
      (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
    :qid data_typing_intro_FStar.Algebra.CommMonoid.Equiv.EQ@tok))
  :named data_typing_intro_FStar.Algebra.CommMonoid.Equiv.EQ@tok))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (= 105 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0))
    :qid fresh_token_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
  :named fresh_token_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.equiv @u2 @x3))
     (and
      (is-FStar.Algebra.CommMonoid.Equiv.EQ @x1)
      (= @u2 (FStar.Algebra.CommMonoid.Equiv.EQ_@0 @x1))
      (= @x3 (FStar.Algebra.CommMonoid.Equiv.EQ_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.equiv @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.equiv))
  :named fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.equiv))
; function token typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0)
     (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u0))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0))
    :qid function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
  :named function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_08c147be678c982b4c352f75d8eec630
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_08c147be678c982b4c352f75d8eec630))
  :named haseqTm_refine_08c147be678c982b4c352f75d8eec630))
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
; haseq for Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1))))
    :qid haseqTm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
  :named haseqTm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_b85d2a162d78f833de0a4223b666960d
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2))))
    :qid haseqTm_refine_b85d2a162d78f833de0a4223b666960d))
  :named haseqTm_refine_b85d2a162d78f833de0a4223b666960d))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (and
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.equiv@tok.1)))
  :named kinding_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
; kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,19-23,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
  :named kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
; kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
  :named kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
; kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
  :named kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; kinding_Tm_arrow_fab84e6afc892ca93c78ca3949230b64
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
  :named kinding_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (FStar.Algebra.CommMonoid.Equiv.EQ_@eq @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid proj_equation_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
  :named proj_equation_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@0
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @u0)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@0))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@a
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x1)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@a))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@eq
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x2)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x3)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x4)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x5)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_08c147be678c982b4c352f75d8eec630 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
       (and
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
         (ApplyTT (ApplyTT @x2 @x3) @x4))
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
         (ApplyTT (ApplyTT @x2 @x4) @x5))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.unit)
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
             (ApplyTT (ApplyTT @x2 @x3) @x5)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
            (= @x6 @x1)))
          :qid refinement_interpretation_Tm_refine_08c147be678c982b4c352f75d8eec630.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_08c147be678c982b4c352f75d8eec630 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_08c147be678c982b4c352f75d8eec630))
  :named refinement_interpretation_Tm_refine_08c147be678c982b4c352f75d8eec630))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,29)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,29)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,29)
            (ApplyTT (ApplyTT @x2 @x3) @x3)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
           (= @x4 @x1)))
         :qid refinement_interpretation_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
  :named refinement_interpretation_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b85d2a162d78f833de0a4223b666960d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
       (and
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
         (ApplyTT (ApplyTT @x2 @x3) @x4))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 Prims.unit)
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
             (ApplyTT (ApplyTT @x2 @x4) @x3)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
            (= @x5 @x1)))
          :qid refinement_interpretation_Tm_refine_b85d2a162d78f833de0a4223b666960d.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b85d2a162d78f833de0a4223b666960d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b85d2a162d78f833de0a4223b666960d))
  :named refinement_interpretation_Tm_refine_b85d2a162d78f833de0a4223b666960d))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_08c147be678c982b4c352f75d8eec630))
  :named refinement_kinding_Tm_refine_08c147be678c982b4c352f75d8eec630))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
  :named refinement_kinding_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b85d2a162d78f833de0a4223b666960d))
  :named refinement_kinding_Tm_refine_b85d2a162d78f833de0a4223b666960d))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7)))
    :qid subterm_ordering_FStar.Algebra.CommMonoid.Equiv.EQ))
  :named subterm_ordering_FStar.Algebra.CommMonoid.Equiv.EQ))
; Name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2)
       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
      :pattern
       ((ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
      :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
      :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq.1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
; name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0) @x1)
     (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
    :pattern ((ApplyTT (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0) @x1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
     (HasType
      (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
      (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
  :named typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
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
(declare-fun uu___935 () Universe)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_6796eb45dbfd306ca3d8fa4280618cef))
  :named @kick_partial_app_6796eb45dbfd306ca3d8fa4280618cef))
(declare-fun Tm_refine_a80aa87df33472f3c3c81536f9ac5b5e (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a80aa87df33472f3c3c81536f9ac5b5e @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a80aa87df33472f3c3c81536f9ac5b5e @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a80aa87df33472f3c3c81536f9ac5b5e))
  :named refinement_kinding_Tm_refine_a80aa87df33472f3c3c81536f9ac5b5e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a80aa87df33472f3c3c81536f9ac5b5e @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x3)
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(34,24-34,35); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
         (Valid
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(34,24-34,35); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3) @x4)
            @x5)
           @x5)))
        :qid refinement_interpretation_Tm_refine_a80aa87df33472f3c3c81536f9ac5b5e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a80aa87df33472f3c3c81536f9ac5b5e @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a80aa87df33472f3c3c81536f9ac5b5e))
  :named refinement_interpretation_Tm_refine_a80aa87df33472f3c3c81536f9ac5b5e))
; haseq for Tm_refine_a80aa87df33472f3c3c81536f9ac5b5e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a80aa87df33472f3c3c81536f9ac5b5e @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a80aa87df33472f3c3c81536f9ac5b5e @u0 @x1 @x2))))
    :qid haseqTm_refine_a80aa87df33472f3c3c81536f9ac5b5e))
  :named haseqTm_refine_a80aa87df33472f3c3c81536f9ac5b5e))






(declare-fun Tm_refine_b631aad07ef6ca8012030e578f464979 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(37,4-39,34); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b631aad07ef6ca8012030e578f464979 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b631aad07ef6ca8012030e578f464979 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b631aad07ef6ca8012030e578f464979))
  :named refinement_kinding_Tm_refine_b631aad07ef6ca8012030e578f464979))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(37,4-39,34); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b631aad07ef6ca8012030e578f464979 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(37,4-39,34); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 @x3)
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(37,26-37,37); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(37,26-37,37); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
              @x4)
             @x5)
            @x6)))
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(37,42-37,53); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
         (Valid
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(37,42-37,53); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3) @x4)
            @x6)
           @x5)))
        :qid refinement_interpretation_Tm_refine_b631aad07ef6ca8012030e578f464979.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b631aad07ef6ca8012030e578f464979 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b631aad07ef6ca8012030e578f464979))
  :named refinement_interpretation_Tm_refine_b631aad07ef6ca8012030e578f464979))
; haseq for Tm_refine_b631aad07ef6ca8012030e578f464979
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(37,4-39,34); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b631aad07ef6ca8012030e578f464979 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b631aad07ef6ca8012030e578f464979 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b631aad07ef6ca8012030e578f464979))
  :named haseqTm_refine_b631aad07ef6ca8012030e578f464979))
; x: a -> squash (forall (y: a). eq.eq x y ==> eq.eq y x)
(declare-fun Tm_arrow_9b986076859b4df22ff7d940d56e3af7 (Term Universe Term) Term)
; kinding_Tm_arrow_9b986076859b4df22ff7d940d56e3af7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(28,18-28,19); use=FStar.Algebra.CommMonoid.Equiv.fst(28,30-43,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_9b986076859b4df22ff7d940d56e3af7 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_9b986076859b4df22ff7d940d56e3af7 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_9b986076859b4df22ff7d940d56e3af7))
  :named kinding_Tm_arrow_9b986076859b4df22ff7d940d56e3af7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(28,18-28,19); use=FStar.Algebra.CommMonoid.Equiv.fst(28,30-43,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9b986076859b4df22ff7d940d56e3af7 @x2 @u3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9b986076859b4df22ff7d940d56e3af7 @x2 @u3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_9b986076859b4df22ff7d940d56e3af7))
  :named FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_9b986076859b4df22ff7d940d56e3af7))
; interpretation_Tm_arrow_9b986076859b4df22ff7d940d56e3af7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(28,18-28,19); use=FStar.Algebra.CommMonoid.Equiv.fst(28,30-43,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9b986076859b4df22ff7d940d56e3af7 @x1 @u2 @x3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(28,18-28,19); use=FStar.Algebra.CommMonoid.Equiv.fst(28,30-43,40)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_b631aad07ef6ca8012030e578f464979 @u2 @x1 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_9b986076859b4df22ff7d940d56e3af7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9b986076859b4df22ff7d940d56e3af7 @x1 @u2 @x3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_9b986076859b4df22ff7d940d56e3af7))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_9b986076859b4df22ff7d940d56e3af7))


(declare-fun Tm_refine_19fe2016983074b31a294e416291872c (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_19fe2016983074b31a294e416291872c @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_19fe2016983074b31a294e416291872c @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_19fe2016983074b31a294e416291872c))
  :named refinement_kinding_Tm_refine_19fe2016983074b31a294e416291872c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_19fe2016983074b31a294e416291872c @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x3)
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(37,4-39,34); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 @x3)
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(37,26-37,37); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
             (Valid
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(37,26-37,37); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
                 @x4)
                @x5)
               @x6)))
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(37,42-37,53); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(37,42-37,53); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
                @x4)
               @x6)
              @x5)))
           :qid refinement_interpretation_Tm_refine_19fe2016983074b31a294e416291872c.2)))
        :qid refinement_interpretation_Tm_refine_19fe2016983074b31a294e416291872c.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_19fe2016983074b31a294e416291872c @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_19fe2016983074b31a294e416291872c))
  :named refinement_interpretation_Tm_refine_19fe2016983074b31a294e416291872c))
; haseq for Tm_refine_19fe2016983074b31a294e416291872c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_19fe2016983074b31a294e416291872c @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_19fe2016983074b31a294e416291872c @u0 @x1 @x2))))
    :qid haseqTm_refine_19fe2016983074b31a294e416291872c))
  :named haseqTm_refine_19fe2016983074b31a294e416291872c))





(declare-fun Tm_refine_cf503fb32a19b807ec852090f47a6c75 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,28-41,56); use=FStar.Algebra.CommMonoid.Equiv.fst(42,9-43,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_cf503fb32a19b807ec852090f47a6c75 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_cf503fb32a19b807ec852090f47a6c75 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cf503fb32a19b807ec852090f47a6c75))
  :named refinement_kinding_Tm_refine_cf503fb32a19b807ec852090f47a6c75))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,28-41,56); use=FStar.Algebra.CommMonoid.Equiv.fst(42,9-43,40)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cf503fb32a19b807ec852090f47a6c75 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,29-41,40); use=FStar.Algebra.CommMonoid.Equiv.fst(42,9-43,40)
      (Valid
       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,29-41,40); use=FStar.Algebra.CommMonoid.Equiv.fst(42,9-43,40)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3) @x4)
         @x5)
        @x6))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,44-41,55); use=FStar.Algebra.CommMonoid.Equiv.fst(42,9-43,40)
      (Valid
       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,44-41,55); use=FStar.Algebra.CommMonoid.Equiv.fst(42,9-43,40)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3) @x4)
         @x6)
        @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_cf503fb32a19b807ec852090f47a6c75 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_cf503fb32a19b807ec852090f47a6c75))
  :named refinement_interpretation_Tm_refine_cf503fb32a19b807ec852090f47a6c75))
; haseq for Tm_refine_cf503fb32a19b807ec852090f47a6c75
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,28-41,56); use=FStar.Algebra.CommMonoid.Equiv.fst(42,9-43,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_cf503fb32a19b807ec852090f47a6c75 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_cf503fb32a19b807ec852090f47a6c75 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_cf503fb32a19b807ec852090f47a6c75))
  :named haseqTm_refine_cf503fb32a19b807ec852090f47a6c75))





(declare-fun Tm_refine_0c0226b37caef5b240e345bdbaca5f88 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,4-43,40); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c0226b37caef5b240e345bdbaca5f88 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0c0226b37caef5b240e345bdbaca5f88 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0c0226b37caef5b240e345bdbaca5f88))
  :named refinement_kinding_Tm_refine_0c0226b37caef5b240e345bdbaca5f88))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,4-43,40); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c0226b37caef5b240e345bdbaca5f88 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,4-43,40); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 @x3)
          (HasType @x7 @x3)
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,29-41,40); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,29-41,40); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
              @x4)
             @x5)
            @x6))
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,44-41,55); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,44-41,55); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
              @x4)
             @x6)
            @x7)))
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,61-41,72); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
         (Valid
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,61-41,72); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3) @x4)
            @x5)
           @x7)))
        :qid refinement_interpretation_Tm_refine_0c0226b37caef5b240e345bdbaca5f88.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c0226b37caef5b240e345bdbaca5f88 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0c0226b37caef5b240e345bdbaca5f88))
  :named refinement_interpretation_Tm_refine_0c0226b37caef5b240e345bdbaca5f88))
; haseq for Tm_refine_0c0226b37caef5b240e345bdbaca5f88
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,4-43,40); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0c0226b37caef5b240e345bdbaca5f88 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0c0226b37caef5b240e345bdbaca5f88 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0c0226b37caef5b240e345bdbaca5f88))
  :named haseqTm_refine_0c0226b37caef5b240e345bdbaca5f88))
; x: a -> squash (forall (y: a) (z: a). eq.eq x y /\ eq.eq y z ==> eq.eq x z)
(declare-fun Tm_arrow_2da990c2555996f0ace79f08ba189eb6 (Term Universe Term) Term)
; kinding_Tm_arrow_2da990c2555996f0ace79f08ba189eb6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(28,18-28,19); use=FStar.Algebra.CommMonoid.Equiv.fst(28,30-43,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_2da990c2555996f0ace79f08ba189eb6 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_2da990c2555996f0ace79f08ba189eb6 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_2da990c2555996f0ace79f08ba189eb6))
  :named kinding_Tm_arrow_2da990c2555996f0ace79f08ba189eb6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(28,18-28,19); use=FStar.Algebra.CommMonoid.Equiv.fst(28,30-43,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_2da990c2555996f0ace79f08ba189eb6 @x2 @u3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_2da990c2555996f0ace79f08ba189eb6 @x2 @u3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_2da990c2555996f0ace79f08ba189eb6))
  :named FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_2da990c2555996f0ace79f08ba189eb6))
; interpretation_Tm_arrow_2da990c2555996f0ace79f08ba189eb6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(28,18-28,19); use=FStar.Algebra.CommMonoid.Equiv.fst(28,30-43,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2da990c2555996f0ace79f08ba189eb6 @x1 @u2 @x3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(28,18-28,19); use=FStar.Algebra.CommMonoid.Equiv.fst(28,30-43,40)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_0c0226b37caef5b240e345bdbaca5f88 @u2 @x1 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_2da990c2555996f0ace79f08ba189eb6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2da990c2555996f0ace79f08ba189eb6 @x1 @u2 @x3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_2da990c2555996f0ace79f08ba189eb6))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_2da990c2555996f0ace79f08ba189eb6))



(declare-fun Tm_refine_89ab6d8612ae1483429014e11af0eda7 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_89ab6d8612ae1483429014e11af0eda7 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_89ab6d8612ae1483429014e11af0eda7 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_89ab6d8612ae1483429014e11af0eda7))
  :named refinement_kinding_Tm_refine_89ab6d8612ae1483429014e11af0eda7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_89ab6d8612ae1483429014e11af0eda7 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x3)
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,4-43,40); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
         (forall ((@x6 Term) (@x7 Term))
          (! (implies
            (and
             (HasType @x6 @x3)
             (HasType @x7 @x3)
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,29-41,40); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
             (Valid
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,29-41,40); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
                 @x4)
                @x5)
               @x6))
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,44-41,55); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
             (Valid
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,44-41,55); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
                 @x4)
                @x6)
               @x7)))
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,61-41,72); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,61-41,72); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
                @x4)
               @x5)
              @x7)))
           :qid refinement_interpretation_Tm_refine_89ab6d8612ae1483429014e11af0eda7.2)))
        :qid refinement_interpretation_Tm_refine_89ab6d8612ae1483429014e11af0eda7.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_89ab6d8612ae1483429014e11af0eda7 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_89ab6d8612ae1483429014e11af0eda7))
  :named refinement_interpretation_Tm_refine_89ab6d8612ae1483429014e11af0eda7))
; haseq for Tm_refine_89ab6d8612ae1483429014e11af0eda7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_89ab6d8612ae1483429014e11af0eda7 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_89ab6d8612ae1483429014e11af0eda7 @u0 @x1 @x2))))
    :qid haseqTm_refine_89ab6d8612ae1483429014e11af0eda7))
  :named haseqTm_refine_89ab6d8612ae1483429014e11af0eda7))














; Encoding query formula : forall (a: Type) (eq: FStar.Algebra.CommMonoid.Equiv.equiv a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (forall (x: a). {:pattern eq.eq x x} eq.eq x x) /\
;         (forall (x: a) (y: a). {:pattern eq.eq x y} eq.eq x y ==> eq.eq y x) /\
;         (forall (x: a) (y: a) (z: a). {:pattern eq.eq x y; eq.eq y z}
;             eq.eq x y /\ eq.eq y z ==> eq.eq x z) ==>
;         p pure_result) ==>
;     (forall (b: Prims.squash (forall (x: a). eq.eq x x))
;         (any_result: Prims.squash (forall (x: a). eq.eq x x)).
;         (forall (x: a).
;             (* - Could not prove post-condition *)
;             forall (y: a).
;               (* - Could not prove post-condition *)
;               forall (_: Prims.squash (eq.eq x y)). (* - Could not prove post-condition *) eq.eq x y
;         ) /\
;         (forall (any_result: (x: a -> Prims.squash (forall (y: a). eq.eq x y ==> eq.eq y x)))
;             (any_result: Prims.squash (forall (x: a) (y: a). eq.eq x y ==> eq.eq y x))
;             (any_result: Prims.squash (forall (x: a) (y: a). eq.eq x y ==> eq.eq y x)).
;             (forall (x: a).
;                 (* - Could not prove post-condition *)
;                 forall (y: a).
;                   (* - Could not prove post-condition *)
;                   forall (z: a).
;                     (* - Could not prove post-condition *)
;                     forall (_: Prims.squash (eq.eq x y /\ eq.eq y z)).
;                       (* - Could not prove post-condition *) eq.eq x y /\ eq.eq y z) /\
;             (forall (any_result:
;                 (x: a -> Prims.squash (forall (y: a) (z: a). eq.eq x y /\ eq.eq y z ==> eq.eq x z)))
;                 (any_result:
;                 Prims.squash (forall (x: a) (y: a) (z: a). eq.eq x y /\ eq.eq y z ==> eq.eq x z))
;                 (any_result:
;                 Prims.squash (forall (x: a) (y: a) (z: a). eq.eq x y /\ eq.eq y z ==> eq.eq x z)).
;                 p any_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elim_eq_laws’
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
       (HasType @x0 (Tm_type uu___935))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___935 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,10-30,57); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
              (forall ((@x4 Term))
               (! (implies
                 (HasType @x4 @x0)
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,45-30,56); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                 (or
                  label_2
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,45-30,56); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                  (Valid
                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(30,45-30,56); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___935)
                       @x0)
                      @x1)
                     @x4)
                    @x4))))
                :pattern
                 ((ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___935) @x0)
                     @x1)
                    @x4)
                   @x4))
                :qid @query.3))
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,10-31,75); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
              (forall ((@x4 Term) (@x5 Term))
               (! (implies
                 (and
                  (HasType @x4 @x0)
                  (HasType @x5 @x0)
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,47-31,58); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                  (Valid
                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,47-31,58); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___935)
                       @x0)
                      @x1)
                     @x4)
                    @x5)))
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,63-31,74); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                 (or
                  label_3
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,63-31,74); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                  (Valid
                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(31,63-31,74); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___935)
                       @x0)
                      @x1)
                     @x5)
                    @x4))))
                :pattern
                 ((ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___935) @x0)
                     @x1)
                    @x4)
                   @x5))
                :qid @query.4))
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,10-32,101); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
              (forall ((@x4 Term) (@x5 Term) (@x6 Term))
               (! (implies
                 (and
                  (HasType @x4 @x0)
                  (HasType @x5 @x0)
                  (HasType @x6 @x0)
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,57-32,68); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                  (Valid
                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,57-32,68); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___935)
                       @x0)
                      @x1)
                     @x4)
                    @x5))
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,72-32,83); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                  (Valid
                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,72-32,83); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___935)
                       @x0)
                      @x1)
                     @x5)
                    @x6)))
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,89-32,100); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                 (or
                  label_4
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,89-32,100); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                  (Valid
                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(32,89-32,100); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___935)
                       @x0)
                      @x1)
                     @x4)
                    @x6))))
                :pattern
                 ((ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___935) @x0)
                     @x1)
                    @x4)
                   @x5)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___935) @x0)
                     @x1)
                    @x5)
                   @x6))
                :qid @query.5)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 (Tm_refine_a80aa87df33472f3c3c81536f9ac5b5e uu___935 @x0 @x1))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (Tm_refine_a80aa87df33472f3c3c81536f9ac5b5e uu___935 @x0 @x1))
               ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
               (and
                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                (forall ((@x5 Term))
                 (! (implies
                   (HasType @x5 @x0)
                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(37,4-39,34); use=FStar.Algebra.CommMonoid.Equiv.fst(37,4-39,34)
                   (forall ((@x6 Term))
                    (! (implies
                      (HasType @x6 @x0)
                      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(38,9-39,34); use=FStar.Algebra.CommMonoid.Equiv.fst(38,9-39,34)
                      (forall ((@x7 Term))
                       (! (implies
                         (HasType
                          @x7
                          (Prims.squash
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___935)
                               @x0)
                              @x1)
                             @x5)
                            @x6)))
                         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(39,21-39,29)
                         (or
                          label_5
                          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(39,21-39,29)
                          (Valid
                           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(39,21-39,29)
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___935)
                               @x0)
                              @x1)
                             @x5)
                            @x6))))
                        :qid @query.10)))
                     :qid @query.9)))
                  :qid @query.8))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                (forall ((@x5 Term))
                 (! (implies
                   (HasType @x5 (Tm_arrow_9b986076859b4df22ff7d940d56e3af7 @x0 uu___935 @x1))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                   (forall ((@x6 Term))
                    (! (implies
                      (HasType @x6 (Tm_refine_19fe2016983074b31a294e416291872c uu___935 @x0 @x1))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                      (forall ((@x7 Term))
                       (! (implies
                         (HasType @x7 (Tm_refine_19fe2016983074b31a294e416291872c uu___935 @x0 @x1))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                         (and
                          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                          (forall ((@x8 Term))
                           (! (implies
                             (HasType @x8 @x0)
                             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,4-43,40); use=FStar.Algebra.CommMonoid.Equiv.fst(41,4-43,40)
                             (forall ((@x9 Term))
                              (! (implies
                                (HasType @x9 @x0)
                                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(41,4-43,40); use=FStar.Algebra.CommMonoid.Equiv.fst(41,4-43,40)
                                (forall ((@x10 Term))
                                 (! (implies
                                   (HasType @x10 @x0)
                                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(42,9-43,40); use=FStar.Algebra.CommMonoid.Equiv.fst(42,9-43,40)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (HasType
                                       @x11
                                       (Tm_refine_cf503fb32a19b807ec852090f47a6c75
                                        uu___935
                                        @x0
                                        @x1
                                        @x8
                                        @x9
                                        @x10))
                                      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,55-25,77); use=FStar.Algebra.CommMonoid.Equiv.fst(43,21-43,33)
                                      (and
                                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(43,21-43,33)
                                       (or
                                        label_6
                                        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(43,21-43,33)
                                        (Valid
                                         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(43,21-43,33)
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                              uu___935)
                                             @x0)
                                            @x1)
                                           @x8)
                                          @x9)))
                                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(43,21-43,33)
                                       (or
                                        label_7
                                        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(43,21-43,33)
                                        (Valid
                                         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(43,21-43,33)
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                              uu___935)
                                             @x0)
                                            @x1)
                                           @x9)
                                          @x10)))))
                                     :qid @query.17)))
                                  :qid @query.16)))
                               :qid @query.15)))
                            :qid @query.14))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                          (forall ((@x8 Term))
                           (! (implies
                             (HasType
                              @x8
                              (Tm_arrow_2da990c2555996f0ace79f08ba189eb6 @x0 uu___935 @x1))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                             (forall ((@x9 Term))
                              (! (implies
                                (HasType
                                 @x9
                                 (Tm_refine_89ab6d8612ae1483429014e11af0eda7 uu___935 @x0 @x1))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                                (forall ((@x10 Term))
                                 (! (implies
                                   (HasType
                                    @x10
                                    (Tm_refine_89ab6d8612ae1483429014e11af0eda7 uu___935 @x0 @x1))
                                   ;; def=Prims.fst(419,90-419,102); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                                   (Valid
                                    ;; def=Prims.fst(419,90-419,102); use=FStar.Algebra.CommMonoid.Equiv.fst(34,4-43,40)
                                    (ApplyTT @x2 @x10)))
                                  :qid @query.20)))
                               :qid @query.19)))
                            :qid @query.18))))
                        :qid @query.13)))
                     :qid @query.12)))
                  :qid @query.11))))
              :qid @query.7)))
           :qid @query.6)))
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

; QUERY ID: (FStar.Algebra.CommMonoid.Equiv.elim_eq_laws, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___70 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_15e939f034b3d0c680ad5b0834031f77 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_15e939f034b3d0c680ad5b0834031f77 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_15e939f034b3d0c680ad5b0834031f77 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_15e939f034b3d0c680ad5b0834031f77))
  :named refinement_kinding_Tm_refine_15e939f034b3d0c680ad5b0834031f77))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_15e939f034b3d0c680ad5b0834031f77 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
       (and
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,17-46,23); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
        (= @x3 @x4)
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 Prims.unit)
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,17-46,23); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
            (= @x4 @x3))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
            (= @x5 @x1)))
          :qid refinement_interpretation_Tm_refine_15e939f034b3d0c680ad5b0834031f77.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_15e939f034b3d0c680ad5b0834031f77 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_15e939f034b3d0c680ad5b0834031f77))
  :named refinement_interpretation_Tm_refine_15e939f034b3d0c680ad5b0834031f77))
; haseq for Tm_refine_15e939f034b3d0c680ad5b0834031f77
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_15e939f034b3d0c680ad5b0834031f77 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_15e939f034b3d0c680ad5b0834031f77 @u0 @x1 @x2))))
    :qid haseqTm_refine_15e939f034b3d0c680ad5b0834031f77))
  :named haseqTm_refine_15e939f034b3d0c680ad5b0834031f77))
; x: a -> y: a -> Lemma (requires x == y) (ensures y == x)
(declare-fun Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc (Term Universe) Term)
; kinding_Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-45,21); use=FStar.Algebra.CommMonoid.Equiv.fst(45,36-46,72)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc))
  :named kinding_Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-45,21); use=FStar.Algebra.CommMonoid.Equiv.fst(45,36-46,72)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc @x2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc))
  :named FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc))
; interpretation_Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-45,21); use=FStar.Algebra.CommMonoid.Equiv.fst(45,36-46,72)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc @x1 @u2))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-45,21); use=FStar.Algebra.CommMonoid.Equiv.fst(45,36-46,72)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
          (= @x3 @x4)
          (HasType @x3 @x1)
          (HasType @x4 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (Tm_refine_15e939f034b3d0c680ad5b0834031f77 @u2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-45,21); use=FStar.Algebra.CommMonoid.Equiv.fst(45,36-46,72)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc @x1 @u2)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc))
; Encoding query formula : forall (a: Type).
;   (* - Could not prove post-condition *)
;   (forall (x: a) (y: a).
;       (* - Could not prove post-condition *)
;       forall (p: Prims.pure_post Prims.unit).
;         x == y /\ (forall (pure_result: Prims.unit). y == x ==> p pure_result) ==>
;         (forall (any_result: Prims.unit). p any_result)) /\
;   (forall (any_result: (x: a -> y: a -> FStar.Pervasives.Lemma (requires x == y) (ensures y == x)))
;       (x: a)
;       (y: a)
;       (z: a).
;       (* - Could not prove post-condition *)
;       forall (p: Prims.pure_post Prims.unit).
;         x == y /\ y == z /\ (forall (pure_result: Prims.unit). x == z ==> p pure_result) ==>
;         (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let equality_equiv’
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
      (HasType @x0 (Tm_type uu___70))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
      (and
       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
       (forall ((@x1 Term) (@x2 Term))
        (! (implies
          (and (HasType @x1 @x0) (HasType @x2 @x0))
          ;; def=Prims.fst(373,4-373,44); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (Prims.pure_post U_zero Prims.unit))
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,17-46,23); use=FStar.Algebra.CommMonoid.Equiv.fst(46,51-46,53)
              (= @x1 @x2)
              ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(46,51-46,53)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (or label_1 (HasType @x4 Prims.unit))
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,17-46,23); use=FStar.Algebra.CommMonoid.Equiv.fst(46,51-46,53)
                  (or
                   label_2
                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,17-46,23); use=FStar.Algebra.CommMonoid.Equiv.fst(46,51-46,53)
                   (= @x2 @x1)))
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(46,51-46,53)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(46,51-46,53)
                  (ApplyTT @x3 @x4)))
                :pattern
                 (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(46,51-46,53)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(46,51-46,53)
                   (ApplyTT @x3 @x4)))
                :qid @query.3)))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 Prims.unit)
                ;; def=Prims.fst(419,90-419,102); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
                (Valid
                 ;; def=Prims.fst(419,90-419,102); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
                 (ApplyTT @x3 @x4)))
               :qid @query.4)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (Tm_arrow_51a41b9656f23854f52cb4eaa5b2bcfc @x0 uu___70))
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
          (forall ((@x2 Term) (@x3 Term) (@x4 Term))
           (! (implies
             (and (HasType @x2 @x0) (HasType @x3 @x0) (HasType @x4 @x0))
             ;; def=Prims.fst(373,4-373,44); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 (Prims.pure_post U_zero Prims.unit))
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,17-46,23); use=FStar.Algebra.CommMonoid.Equiv.fst(46,69-46,71)
                 (= @x2 @x3)
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,17-46,23); use=FStar.Algebra.CommMonoid.Equiv.fst(46,69-46,71)
                 (= @x3 @x4)
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(46,69-46,71)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (or label_3 (HasType @x6 Prims.unit))
                     ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,17-46,23); use=FStar.Algebra.CommMonoid.Equiv.fst(46,69-46,71)
                     (or
                      label_4
                      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,17-46,23); use=FStar.Algebra.CommMonoid.Equiv.fst(46,69-46,71)
                      (= @x2 @x4)))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(46,69-46,71)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(46,69-46,71)
                     (ApplyTT @x5 @x6)))
                   :pattern
                    (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(46,69-46,71)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(46,69-46,71)
                      (ApplyTT @x5 @x6)))
                   :qid @query.8)))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
                (forall ((@x6 Term))
                 (! (implies
                   (HasType @x6 Prims.unit)
                   ;; def=Prims.fst(419,90-419,102); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.Algebra.CommMonoid.Equiv.fst(46,2-46,72)
                    (ApplyTT @x5 @x6)))
                  :qid @query.9)))
               :qid @query.7)))
            :qid @query.6)))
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

; QUERY ID: (FStar.Algebra.CommMonoid.Equiv.equality_equiv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun
 FStar.Algebra.CommMonoid.Equiv.CM
 (Universe Term Term Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@0 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@a (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@associativity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@commutativity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@congruence (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@eq (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@identity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@mult (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@unit (Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult (Universe Term Term Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok (Universe) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit (Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Algebra.CommMonoid.Equiv.cm (Universe Term Term) Term)
; token
(declare-fun FStar.Algebra.CommMonoid.Equiv.cm@tok (Universe) Term)
; projectee: cm a eq -> _: a -> _: a -> a
(declare-fun Tm_arrow_456e04671393f4983d978fcadc5ce3e4 (Universe) Term)
; x: a -> Lemma (ensures eq.eq (mult unit x) x)
(declare-fun Tm_arrow_6c5500042885b9cc1eced46408a1056f (Term Universe Term Term Term) Term)
; x: a -> y: a -> z: a -> w: a   -> Lemma (requires eq.eq x z /\ eq.eq y w) (ensures eq.eq (mult x y) (mult z w))
(declare-fun Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 (Universe Term Term Term) Term)
; x: a -> y: a -> z: a -> Lemma (ensures eq.eq (mult (mult x y) z) (mult x (mult y z)))
(declare-fun Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 (Term Universe Term Term) Term)
; _: a -> _: a -> a
(declare-fun Tm_arrow_d64d4275ed8e577d65d5c1671754751b (Term Universe) Term)
; x: a -> y: a -> Lemma (ensures eq.eq (mult x y) (mult y x))
(declare-fun Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf (Term Universe Term Term) Term)
(declare-fun Tm_refine_079809d6a4568acb4adbe11585a669ef (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df (Universe Term Term Term Term Term) Term)
(declare-fun
 Tm_refine_d70b7477cee9e214d3da094d85921d96
 (Universe Term Term Term Term Term Term)
 Term)
(declare-fun
 Tm_refine_ed6514ea2e57229a44a63744c80130cd
 (Universe Term Term Term Term Term Term Term)
 Term)
; Discriminator definition
(define-fun is-FStar.Algebra.CommMonoid.Equiv.CM ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 208)
  (=
   __@x0
   (FStar.Algebra.CommMonoid.Equiv.CM
    (FStar.Algebra.CommMonoid.Equiv.CM_@0 __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@a __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@eq __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@unit __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@mult __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@identity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@associativity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@commutativity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@congruence __@x0)))))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_0d8512a590581c5b0293a93bac1f5357))
  :named @kick_partial_app_0d8512a590581c5b0293a93bac1f5357))
; interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
          (HasType @x4 (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u1)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
; interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,18-53,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u2 @x3 @x4 @x5))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,18-53,60)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_079809d6a4568acb4adbe11585a669ef @u2 @x1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u2 @x3 @x4 @x5)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
; interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u1) @x2)
              @x3)
             @x5)
            @x7))
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u1) @x2)
              @x3)
             @x6)
            @x8))
          (HasType @x5 @x2)
          (HasType @x6 @x2)
          (HasType @x7 @x2)
          (HasType @x8 @x2))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8)
          (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u1 @x2 @x3 @x5 @x7 @x6 @x8 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x2) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x2) (HasType @x6 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.3))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 @x2) (HasType @x6 @x2) (HasType @x7 @x2))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
; interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1) (HasType @x7 @x1))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)
          (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u2 @x1 @x3 @x4 @x5 @x6 @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
; interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x5) @x6)
          (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u2 @x1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
; Assumption: FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
        (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
         (! (implies
           (and
            (HasType @x3 @x1)
            (HasType @x4 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0))
            (HasType @x5 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u0 @x2 @x4 @x3))
            (HasType @x6 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u0 @x2 @x4))
            (HasType @x7 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u0 @x2 @x4))
            (HasType @x8 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x4)))
           (and
            (Valid (Prims.hasEq @u0 @x1))
            (Valid (Prims.hasEq @u0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u0 @x2 @x4 @x3)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u0 @x2 @x4)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u0 @x2 @x4)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x4)))))
          :qid assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq.2)))
       (Valid (Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))))
      :pattern ((Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
      :qid assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq.1))
    :qid assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq))
  :named assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     208
     (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.CM))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.CM))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 187 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.cm))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.cm))
; data constructor typing elim
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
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
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11))
     (and
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x11 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x10))
      (HasTypeFuel @u0 @x4 @x10)
      (HasTypeFuel @u0 @x5 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x10 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x10 @u1 @x11 @x5 @x4))
      (HasTypeFuel @u0 @x7 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x10 @u1 @x11 @x5))
      (HasTypeFuel @u0 @x8 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x10 @u1 @x11 @x5))
      (HasTypeFuel @u0 @x9 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x10 @x11 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11)))
    :qid data_elim_FStar.Algebra.CommMonoid.Equiv.CM))
  :named data_elim_FStar.Algebra.CommMonoid.Equiv.CM))
; data constructor typing intro
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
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
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
      (HasTypeFuel @u0 @x4 @x2)
      (HasTypeFuel @u0 @x5 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x2 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x2 @u1 @x3 @x5 @x4))
      (HasTypeFuel @u0 @x7 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x2 @u1 @x3 @x5))
      (HasTypeFuel @u0 @x8 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x2 @u1 @x3 @x5))
      (HasTypeFuel @u0 @x9 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x2 @x3 @x5)))
     (HasTypeFuel
      @u0
      (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3)))
    :qid data_typing_intro_FStar.Algebra.CommMonoid.Equiv.CM@tok))
  :named data_typing_intro_FStar.Algebra.CommMonoid.Equiv.CM@tok))
; fresh token
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (= 188 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.cm@tok @u0))
    :qid fresh_token_FStar.Algebra.CommMonoid.Equiv.cm@tok))
  :named fresh_token_FStar.Algebra.CommMonoid.Equiv.cm@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.cm @u2 @x3 @x4))
     (and
      (is-FStar.Algebra.CommMonoid.Equiv.CM @x1)
      (= @u2 (FStar.Algebra.CommMonoid.Equiv.CM_@0 @x1))
      (= @x3 (FStar.Algebra.CommMonoid.Equiv.CM_@a @x1))
      (= @x4 (FStar.Algebra.CommMonoid.Equiv.CM_@eq @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.cm @u2 @x3 @x4)))
    :qid fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.cm))
  :named fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.cm))
; function token typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0)
     (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u0))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0))
    :qid function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
  :named function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
; haseq for Tm_refine_079809d6a4568acb4adbe11585a669ef
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_079809d6a4568acb4adbe11585a669ef))
  :named haseqTm_refine_079809d6a4568acb4adbe11585a669ef))
; haseq for Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
  :named haseqTm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
; haseq for Tm_refine_d70b7477cee9e214d3da094d85921d96
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_d70b7477cee9e214d3da094d85921d96))
  :named haseqTm_refine_d70b7477cee9e214d3da094d85921d96))
; haseq for Tm_refine_ed6514ea2e57229a44a63744c80130cd
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_ed6514ea2e57229a44a63744c80130cd))
  :named haseqTm_refine_ed6514ea2e57229a44a63744c80130cd))
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (and
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.cm@tok @u0))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok))
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
   (forall ((@u0 Universe) (@x1 Term))
    (! (IsTotFun (ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1))
     :pattern ((ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok.1))
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
      (HasType (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2) (Tm_type @u0)))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok.2)))
  :named kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok))
; kinding_Tm_arrow_456e04671393f4983d978fcadc5ce3e4
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
  :named kinding_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
; kinding_Tm_arrow_6c5500042885b9cc1eced46408a1056f
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,18-53,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x0 @u1 @x2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :qid kinding_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
  :named kinding_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
; kinding_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
  :named kinding_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
; kinding_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
  :named kinding_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
; kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; kinding_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
  :named kinding_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (FStar.Algebra.CommMonoid.Equiv.CM_@mult @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
  :named proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8); use=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3)
     (FStar.Algebra.CommMonoid.Equiv.CM_@unit @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3))
    :qid proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
  :named proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@0
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@0))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@a
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x1)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@a))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@associativity
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x6)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@associativity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@associativity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@commutativity
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@commutativity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@commutativity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@congruence
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@congruence))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@congruence))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@eq
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x2)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@eq))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@eq))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@identity
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x5)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@identity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@identity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@mult
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x4)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@unit
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x3)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_079809d6a4568acb4adbe11585a669ef @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,28)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,28)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,28)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
               @x4)
              (ApplyTT (ApplyTT @x5 @x6) @x7))
             @x7)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_079809d6a4568acb4adbe11585a669ef.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_079809d6a4568acb4adbe11585a669ef @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_079809d6a4568acb4adbe11585a669ef))
  :named refinement_interpretation_Tm_refine_079809d6a4568acb4adbe11585a669ef))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,38)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,38)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,38)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
               @x4)
              (ApplyTT (ApplyTT @x5 @x6) @x7))
             (ApplyTT (ApplyTT @x5 @x7) @x6))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
  :named refinement_interpretation_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,27)
       (forall ((@x9 Term))
        (! (implies
          (and
           (HasType @x9 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,27)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,27)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
               @x4)
              (ApplyTT (ApplyTT @x5 (ApplyTT (ApplyTT @x5 @x6) @x7)) @x8))
             (ApplyTT (ApplyTT @x5 @x6) (ApplyTT (ApplyTT @x5 @x7) @x8)))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
           (= @x9 @x1)))
         :qid refinement_interpretation_Tm_refine_d70b7477cee9e214d3da094d85921d96.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_d70b7477cee9e214d3da094d85921d96))
  :named refinement_interpretation_Tm_refine_d70b7477cee9e214d3da094d85921d96))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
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
      (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
       (and
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3) @x4)
           @x5)
          @x6))
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3) @x4)
           @x7)
          @x8))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
        (forall ((@x10 Term))
         (! (implies
           (and
            (HasType @x10 Prims.unit)
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
                @x4)
               (ApplyTT (ApplyTT @x9 @x5) @x7))
              (ApplyTT (ApplyTT @x9 @x6) @x8))))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
            (= @x10 @x1)))
          :qid refinement_interpretation_Tm_refine_ed6514ea2e57229a44a63744c80130cd.1))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
  :named refinement_interpretation_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_079809d6a4568acb4adbe11585a669ef))
  :named refinement_kinding_Tm_refine_079809d6a4568acb4adbe11585a669ef))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
  :named refinement_kinding_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d70b7477cee9e214d3da094d85921d96))
  :named refinement_kinding_Tm_refine_d70b7477cee9e214d3da094d85921d96))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
  :named refinement_kinding_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
; subterm ordering
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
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
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11)))
    :qid subterm_ordering_FStar.Algebra.CommMonoid.Equiv.CM))
  :named subterm_ordering_FStar.Algebra.CommMonoid.Equiv.CM))
; Name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
        @x3)
       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
         @x3))
      :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult.1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
; name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1) @x2)
     (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.cm@tok))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.cm@tok))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
     (HasType
      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
      (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
  :named typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8); use=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
     (HasType (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3))
    :qid typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit))
  :named typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit))
(push) ;; push{1
; universe local constant
(declare-fun aa () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_42867e0f7e4146f22c4de51f0d4193f2))
  :named @kick_partial_app_42867e0f7e4146f22c4de51f0d4193f2))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_3e61064e718912b3f1d05d98d283d9a3))
  :named @kick_partial_app_3e61064e718912b3f1d05d98d283d9a3))











; Encoding query formula : forall (a: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv a)
;   (m: FStar.Algebra.CommMonoid.Equiv.cm a eq)
;   (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). eq.eq (m.mult x m.unit) x ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         eq.eq (m.mult x m.unit) (m.mult m.unit x) ==>
;         (forall (pure_result: Prims.unit).
;             eq.eq (m.mult m.unit x) x ==>
;             eq.eq (m.mult x m.unit) (m.mult m.unit x) /\ eq.eq (m.mult m.unit x) x /\
;             (forall (pure_result: Prims.unit). eq.eq (m.mult x m.unit) x ==> p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let right_identity’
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
       (HasType @x0 (Tm_type aa))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv aa @x0))
       (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.cm aa @x0 @x1))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(67,2-69,83)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(66,10-66,53); use=FStar.Algebra.CommMonoid.Equiv.fst(67,2-69,83)
              (or
               label_2
               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(66,10-66,53); use=FStar.Algebra.CommMonoid.Equiv.fst(67,2-69,83)
               (Valid
                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(66,10-66,53); use=FStar.Algebra.CommMonoid.Equiv.fst(67,2-69,83)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok aa) @x0)
                   @x1)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok aa) @x0)
                      @x1)
                     @x2)
                    @x3)
                   (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit aa @x0 @x1 @x2)))
                 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(67,2-69,83)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(67,2-69,83)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(67,2-69,83)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(67,2-69,83)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(67,6-67,19)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.unit)
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(67,6-67,19)
             (Valid
              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(67,6-67,19)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok aa) @x0)
                 @x1)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok aa) @x0)
                    @x1)
                   @x2)
                  @x3)
                 (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit aa @x0 @x1 @x2)))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok aa) @x0)
                   @x1)
                  @x2)
                 (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit aa @x0 @x1 @x2))
                @x3))))
            ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(68,6-68,14)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType @x6 Prims.unit)
                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(68,6-68,14)
                (Valid
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(68,6-68,14)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok aa) @x0)
                    @x1)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok aa) @x0)
                       @x1)
                      @x2)
                     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit aa @x0 @x1 @x2))
                    @x3))
                  @x3)))
               ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(69,6-69,18)
               (and
                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(69,6-69,18)
                (or
                 label_3
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(69,6-69,18)
                 (Valid
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(69,6-69,18)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok aa) @x0)
                     @x1)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok aa) @x0)
                        @x1)
                       @x2)
                      @x3)
                     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit aa @x0 @x1 @x2)))
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok aa) @x0)
                       @x1)
                      @x2)
                     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit aa @x0 @x1 @x2))
                    @x3))))
                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(69,6-69,18)
                (or
                 label_4
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(69,6-69,18)
                 (Valid
                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(69,6-69,18)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok aa) @x0)
                     @x1)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok aa) @x0)
                        @x1)
                       @x2)
                      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit aa @x0 @x1 @x2))
                     @x3))
                   @x3)))
                ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(69,6-69,18)
                (forall ((@x7 Term))
                 (! (implies
                   (and
                    (HasType @x7 Prims.unit)
                    ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Algebra.CommMonoid.Equiv.fst(69,6-69,18)
                    (Valid
                     ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Algebra.CommMonoid.Equiv.fst(69,6-69,18)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok aa) @x0)
                        @x1)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok aa)
                            @x0)
                           @x1)
                          @x2)
                         @x3)
                        (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit aa @x0 @x1 @x2)))
                      @x3)))
                   ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(69,6-69,18)
                   (Valid
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(69,6-69,18)
                    (ApplyTT @x4 @x7)))
                  :qid @query.5))))
              :qid @query.4)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Algebra.CommMonoid.Equiv.right_identity, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Algebra.CommMonoid.Equiv.equality_equiv (Universe Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Tm_abs_805426822673ada0617375120788033b (Term) Term)
(declare-fun Tm_abs_a1d5fea9bc74b4493ebdde3d7166613b (Term) Term)
(declare-fun Tm_abs_b5e807b4621ccabcb9be39d32c543135 (Term) Term)
(declare-fun Tm_abs_e8562ffa2ac72e065efa73e31fb275b9 (Term Universe) Term)
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.Algebra.CommMonoid.Equiv.equality_equiv
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equality_equiv; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(45,4-45,18); use=FStar.Algebra.CommMonoid.Equiv.fst(45,4-45,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.equality_equiv @u0 @x1)
     (FStar.Algebra.CommMonoid.Equiv.EQ
      @u0
      @x1
      (Tm_abs_e8562ffa2ac72e065efa73e31fb275b9 @x1 @u0)
      (Tm_abs_b5e807b4621ccabcb9be39d32c543135 @x1)
      (Tm_abs_805426822673ada0617375120788033b @x1)
      (Tm_abs_a1d5fea9bc74b4493ebdde3d7166613b @x1)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equality_equiv @u0 @x1))
    :qid equation_FStar.Algebra.CommMonoid.Equiv.equality_equiv))
  :named equation_FStar.Algebra.CommMonoid.Equiv.equality_equiv))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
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
; interpretation_Tm_abs_805426822673ada0617375120788033b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equality_equiv; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,51-46,53); use=FStar.Algebra.CommMonoid.Equiv.fst(46,51-46,53)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (ApplyTT (ApplyTT (Tm_abs_805426822673ada0617375120788033b @x2) @x0) @x1) Tm_unit)
    :pattern ((ApplyTT (ApplyTT (Tm_abs_805426822673ada0617375120788033b @x2) @x0) @x1))
    :qid interpretation_Tm_abs_805426822673ada0617375120788033b))
  :named interpretation_Tm_abs_805426822673ada0617375120788033b))
; interpretation_Tm_abs_a1d5fea9bc74b4493ebdde3d7166613b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equality_equiv; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,69-46,71); use=FStar.Algebra.CommMonoid.Equiv.fst(46,69-46,71)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_a1d5fea9bc74b4493ebdde3d7166613b @x3) @x0) @x1) @x2)
     Tm_unit)
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_a1d5fea9bc74b4493ebdde3d7166613b @x3) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_a1d5fea9bc74b4493ebdde3d7166613b))
  :named interpretation_Tm_abs_a1d5fea9bc74b4493ebdde3d7166613b))
; interpretation_Tm_abs_b5e807b4621ccabcb9be39d32c543135
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equality_equiv; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,35-46,37); use=FStar.Algebra.CommMonoid.Equiv.fst(46,35-46,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_b5e807b4621ccabcb9be39d32c543135 @x1) @x0) Tm_unit)
    :pattern ((ApplyTT (Tm_abs_b5e807b4621ccabcb9be39d32c543135 @x1) @x0))
    :qid interpretation_Tm_abs_b5e807b4621ccabcb9be39d32c543135))
  :named interpretation_Tm_abs_b5e807b4621ccabcb9be39d32c543135))
; interpretation_Tm_abs_e8562ffa2ac72e065efa73e31fb275b9
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equality_equiv; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,17-46,23); use=FStar.Algebra.CommMonoid.Equiv.fst(46,17-46,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_e8562ffa2ac72e065efa73e31fb275b9 @x2 @u3) @x0) @x1)
     (Prims.eq2 @u3 @x2 @x0 @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_e8562ffa2ac72e065efa73e31fb275b9 @x2 @u3) @x0) @x1))
    :qid interpretation_Tm_abs_e8562ffa2ac72e065efa73e31fb275b9))
  :named interpretation_Tm_abs_e8562ffa2ac72e065efa73e31fb275b9))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
; tot_fun_Tm_abs_805426822673ada0617375120788033b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equality_equiv; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,51-46,53); use=FStar.Algebra.CommMonoid.Equiv.fst(46,51-46,53)
  (forall ((@x0 Term))
   (! (IsTotFun (Tm_abs_805426822673ada0617375120788033b @x0))
    :pattern ((Tm_abs_805426822673ada0617375120788033b @x0))
    :qid tot_fun_Tm_abs_805426822673ada0617375120788033b))
  :named tot_fun_Tm_abs_805426822673ada0617375120788033b))
; tot_fun_Tm_abs_a1d5fea9bc74b4493ebdde3d7166613b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equality_equiv; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,69-46,71); use=FStar.Algebra.CommMonoid.Equiv.fst(46,69-46,71)
  (forall ((@x0 Term))
   (! (and
     (IsTotFun (Tm_abs_a1d5fea9bc74b4493ebdde3d7166613b @x0))
     ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,69-46,71); use=FStar.Algebra.CommMonoid.Equiv.fst(46,69-46,71)
     (forall ((@x1 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_a1d5fea9bc74b4493ebdde3d7166613b @x0) @x1))
       :pattern ((ApplyTT (Tm_abs_a1d5fea9bc74b4493ebdde3d7166613b @x0) @x1))
       :qid tot_fun_Tm_abs_a1d5fea9bc74b4493ebdde3d7166613b.1)))
    :pattern ((Tm_abs_a1d5fea9bc74b4493ebdde3d7166613b @x0))
    :qid tot_fun_Tm_abs_a1d5fea9bc74b4493ebdde3d7166613b))
  :named tot_fun_Tm_abs_a1d5fea9bc74b4493ebdde3d7166613b))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equality_equiv; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(45,4-45,18); use=FStar.Algebra.CommMonoid.Equiv.fst(45,4-45,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (FStar.Algebra.CommMonoid.Equiv.equality_equiv @u0 @x1)
      (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equality_equiv @u0 @x1))
    :qid typing_FStar.Algebra.CommMonoid.Equiv.equality_equiv))
  :named typing_FStar.Algebra.CommMonoid.Equiv.equality_equiv))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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
; typing_Tm_abs_e8562ffa2ac72e065efa73e31fb275b9
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equality_equiv; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(46,17-46,23); use=FStar.Algebra.CommMonoid.Equiv.fst(46,17-46,23)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_e8562ffa2ac72e065efa73e31fb275b9 @x0 @u1)
     (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1))
    :pattern ((Tm_abs_e8562ffa2ac72e065efa73e31fb275b9 @x0 @u1))
    :qid typing_Tm_abs_e8562ffa2ac72e065efa73e31fb275b9))
  :named typing_Tm_abs_e8562ffa2ac72e065efa73e31fb275b9))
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
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_c52f34cf7b87823863f31a94989a1f5a))
  :named @kick_partial_app_c52f34cf7b87823863f31a94989a1f5a))

(declare-fun Tm_refine_0735c83612e45b37db2813c125d19ec9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0735c83612e45b37db2813c125d19ec9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0735c83612e45b37db2813c125d19ec9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0735c83612e45b37db2813c125d19ec9))
  :named refinement_kinding_Tm_refine_0735c83612e45b37db2813c125d19ec9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0735c83612e45b37db2813c125d19ec9 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Prims.fst(422,7-422,10)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Prims.fst(422,7-422,10)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=Prims.fst(422,7-422,10)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=Prims.fst(422,7-422,10)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero) Prims.int)
               (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
              (Prims.op_Addition (BoxInt 0) @x2))
             @x2)))
          ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
           (= @x3 @x1)))
         :qid refinement_interpretation_Tm_refine_0735c83612e45b37db2813c125d19ec9.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0735c83612e45b37db2813c125d19ec9 @x2)))
    :qid refinement_interpretation_Tm_refine_0735c83612e45b37db2813c125d19ec9))
  :named refinement_interpretation_Tm_refine_0735c83612e45b37db2813c125d19ec9))
; haseq for Tm_refine_0735c83612e45b37db2813c125d19ec9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0735c83612e45b37db2813c125d19ec9 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0735c83612e45b37db2813c125d19ec9 @x0))))
    :qid haseqTm_refine_0735c83612e45b37db2813c125d19ec9))
  :named haseqTm_refine_0735c83612e45b37db2813c125d19ec9))
; x: int -> Lemma (ensures (equality_equiv int).eq (0 + x) x)
(declare-fun Tm_arrow_1409fedb97c997288342b7546a8f6917 () Term)
; kinding_Tm_arrow_1409fedb97c997288342b7546a8f6917
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_1409fedb97c997288342b7546a8f6917 (Tm_type U_zero))
  :named kinding_Tm_arrow_1409fedb97c997288342b7546a8f6917))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-71,24); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1409fedb97c997288342b7546a8f6917)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1409fedb97c997288342b7546a8f6917))
    :qid FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_1409fedb97c997288342b7546a8f6917))
  :named FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_1409fedb97c997288342b7546a8f6917))
; interpretation_Tm_arrow_1409fedb97c997288342b7546a8f6917
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-71,24); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1409fedb97c997288342b7546a8f6917)
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-71,24); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.int)
         (HasType (ApplyTT @x0 @x1) (Tm_refine_0735c83612e45b37db2813c125d19ec9 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_1409fedb97c997288342b7546a8f6917.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1409fedb97c997288342b7546a8f6917))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_1409fedb97c997288342b7546a8f6917))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_1409fedb97c997288342b7546a8f6917))


(declare-fun Tm_refine_6a8e1400005d2d695f26e8cb46e1a069 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_6a8e1400005d2d695f26e8cb46e1a069 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6a8e1400005d2d695f26e8cb46e1a069 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6a8e1400005d2d695f26e8cb46e1a069))
  :named refinement_kinding_Tm_refine_6a8e1400005d2d695f26e8cb46e1a069))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6a8e1400005d2d695f26e8cb46e1a069 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Prims.fst(422,7-422,10)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Prims.fst(422,7-422,10)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=Prims.fst(422,7-422,10)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=Prims.fst(422,7-422,10)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero) Prims.int)
               (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
              (Prims.op_Addition (Prims.op_Addition @x2 @x3) @x4))
             (Prims.op_Addition @x2 (Prims.op_Addition @x3 @x4)))))
          ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
           (= @x5 @x1)))
         :qid refinement_interpretation_Tm_refine_6a8e1400005d2d695f26e8cb46e1a069.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6a8e1400005d2d695f26e8cb46e1a069 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_6a8e1400005d2d695f26e8cb46e1a069))
  :named refinement_interpretation_Tm_refine_6a8e1400005d2d695f26e8cb46e1a069))
; haseq for Tm_refine_6a8e1400005d2d695f26e8cb46e1a069
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6a8e1400005d2d695f26e8cb46e1a069 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6a8e1400005d2d695f26e8cb46e1a069 @x0 @x1 @x2))))
    :qid haseqTm_refine_6a8e1400005d2d695f26e8cb46e1a069))
  :named haseqTm_refine_6a8e1400005d2d695f26e8cb46e1a069))
; x: int -> y: int -> z: int -> Lemma (ensures (equality_equiv int).eq (x + y + z) (x + (y + z)))
(declare-fun Tm_arrow_fa00aa999b084175530894244bb81270 () Term)
; kinding_Tm_arrow_fa00aa999b084175530894244bb81270
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_fa00aa999b084175530894244bb81270 (Tm_type U_zero))
  :named kinding_Tm_arrow_fa00aa999b084175530894244bb81270))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-71,24); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_fa00aa999b084175530894244bb81270)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_fa00aa999b084175530894244bb81270))
    :qid FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_fa00aa999b084175530894244bb81270))
  :named FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_fa00aa999b084175530894244bb81270))
; interpretation_Tm_arrow_fa00aa999b084175530894244bb81270
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-71,24); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_fa00aa999b084175530894244bb81270)
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-71,24); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int) (HasType @x3 Prims.int))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Tm_refine_6a8e1400005d2d695f26e8cb46e1a069 @x1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fa00aa999b084175530894244bb81270.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-71,24); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fa00aa999b084175530894244bb81270.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-71,24); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fa00aa999b084175530894244bb81270.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_fa00aa999b084175530894244bb81270))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fa00aa999b084175530894244bb81270))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fa00aa999b084175530894244bb81270))


(declare-fun Tm_refine_9698fd723c264e276967bce39866177e (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_9698fd723c264e276967bce39866177e @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9698fd723c264e276967bce39866177e @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9698fd723c264e276967bce39866177e))
  :named refinement_kinding_Tm_refine_9698fd723c264e276967bce39866177e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9698fd723c264e276967bce39866177e @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Prims.fst(422,7-422,10)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Prims.fst(422,7-422,10)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=Prims.fst(422,7-422,10)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=Prims.fst(422,7-422,10)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero) Prims.int)
               (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
              (Prims.op_Addition @x2 @x3))
             (Prims.op_Addition @x3 @x2))))
          ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
           (= @x4 @x1)))
         :qid refinement_interpretation_Tm_refine_9698fd723c264e276967bce39866177e.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9698fd723c264e276967bce39866177e @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_9698fd723c264e276967bce39866177e))
  :named refinement_interpretation_Tm_refine_9698fd723c264e276967bce39866177e))
; haseq for Tm_refine_9698fd723c264e276967bce39866177e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9698fd723c264e276967bce39866177e @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9698fd723c264e276967bce39866177e @x0 @x1))))
    :qid haseqTm_refine_9698fd723c264e276967bce39866177e))
  :named haseqTm_refine_9698fd723c264e276967bce39866177e))
; x: int -> y: int -> Lemma (ensures (equality_equiv int).eq (x + y) (y + x))
(declare-fun Tm_arrow_003992644f2cb72e06e588488ef857ee () Term)
; kinding_Tm_arrow_003992644f2cb72e06e588488ef857ee
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_003992644f2cb72e06e588488ef857ee (Tm_type U_zero))
  :named kinding_Tm_arrow_003992644f2cb72e06e588488ef857ee))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-71,24); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_003992644f2cb72e06e588488ef857ee)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_003992644f2cb72e06e588488ef857ee))
    :qid FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_003992644f2cb72e06e588488ef857ee))
  :named FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_003992644f2cb72e06e588488ef857ee))
; interpretation_Tm_arrow_003992644f2cb72e06e588488ef857ee
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-71,24); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_003992644f2cb72e06e588488ef857ee)
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-71,24); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_9698fd723c264e276967bce39866177e @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_003992644f2cb72e06e588488ef857ee.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-71,24); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_003992644f2cb72e06e588488ef857ee.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_003992644f2cb72e06e588488ef857ee))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_003992644f2cb72e06e588488ef857ee))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_003992644f2cb72e06e588488ef857ee))



; Encoding query formula : (forall (_: Prims.int).
;     (* - Could not prove post-condition *)
;     forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq (0 + _) _ ==> p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result)) /\
; (forall (any_result:
;     (x: Prims.int
;         -> FStar.Pervasives.Lemma
;           (ensures (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq (0 + x) x))).
;     (forall (_: Prims.int) (_: Prims.int) (_: Prims.int).
;         (* - Could not prove post-condition *)
;         forall (p: Prims.pure_post Prims.unit).
;           (forall (pure_result: Prims.unit).
;               (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq (_ + _ + _) (_ + (_ + _)) ==>
;               p pure_result) ==>
;           (forall (any_result: Prims.unit). p any_result)) /\
;     (forall (any_result:
;         (x: Prims.int -> y: Prims.int -> z: Prims.int
;             -> FStar.Pervasives.Lemma
;               (ensures
;                 (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq (x + y + z)
;                   (x + (y + z))))).
;         (forall (_: Prims.int) (_: Prims.int).
;             (* - Could not prove post-condition *)
;             forall (p: Prims.pure_post Prims.unit).
;               (forall (pure_result: Prims.unit).
;                   (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq (_ + _) (_ + _) ==>
;                   p pure_result) ==>
;               (forall (any_result: Prims.unit). p any_result)) /\
;         (forall (any_result:
;             (x: Prims.int -> y: Prims.int
;                 -> FStar.Pervasives.Lemma
;                   (ensures
;                     (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq (x + y) (y + x))))
;             (_: Prims.int)
;             (_: Prims.int)
;             (_: Prims.int)
;             (_: Prims.int).
;             (* - Could not prove post-condition *)
;             forall (p: Prims.pure_post Prims.unit).
;               (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq _ _ /\
;               (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq _ _ /\
;               (forall (pure_result: Prims.unit).
;                   (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq (_ + _) (_ + _) ==>
;                   p pure_result) ==>
;               (forall (any_result: Prims.unit). p any_result))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int_plus_cm’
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
   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
   (and
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.int)
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(72,21-72,23)
           (forall ((@x2 Term))
            (! (implies
              (and
               (or label_1 (HasType @x2 Prims.unit))
               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(72,21-72,23)
               (or
                label_2
                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(72,21-72,23)
                (Valid
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(72,21-72,23)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero)
                     Prims.int)
                    (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
                   (Prims.op_Addition (BoxInt 0) @x0))
                  @x0))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(72,21-72,23)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(72,21-72,23)
               (ApplyTT @x1 @x2)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(72,21-72,23)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(72,21-72,23)
                (ApplyTT @x1 @x2)))
             :qid @query.2)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x1 @x2)))
            :qid @query.3)))
         :qid @query.1)))
      :qid @query))
    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Tm_arrow_1409fedb97c997288342b7546a8f6917)
       ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
       (and
        (forall ((@x1 Term) (@x2 Term) (@x3 Term))
         (! (implies
           (and (HasType @x1 Prims.int) (HasType @x2 Prims.int) (HasType @x3 Prims.int))
           ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Prims.pure_post U_zero Prims.unit))
               ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(72,39-72,41)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (or label_3 (HasType @x5 Prims.unit))
                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(72,39-72,41)
                   (or
                    label_4
                    ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(72,39-72,41)
                    (Valid
                     ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(72,39-72,41)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero)
                         Prims.int)
                        (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
                       (Prims.op_Addition (Prims.op_Addition @x1 @x2) @x3))
                      (Prims.op_Addition @x1 (Prims.op_Addition @x2 @x3))))))
                  ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(72,39-72,41)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(72,39-72,41)
                   (ApplyTT @x4 @x5)))
                 :pattern
                  (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(72,39-72,41)
                   (Valid
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(72,39-72,41)
                    (ApplyTT @x4 @x5)))
                 :qid @query.7)))
              ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 Prims.unit)
                 ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                 (Valid
                  ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                  (ApplyTT @x4 @x5)))
                :qid @query.8)))
             :qid @query.6)))
          :qid @query.5))
        ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 Tm_arrow_fa00aa999b084175530894244bb81270)
           ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
           (and
            (forall ((@x2 Term) (@x3 Term))
             (! (implies
               (and (HasType @x2 Prims.int) (HasType @x3 Prims.int))
               ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 (Prims.pure_post U_zero Prims.unit))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(72,55-72,57)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (or label_5 (HasType @x5 Prims.unit))
                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(72,55-72,57)
                       (or
                        label_6
                        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(72,55-72,57)
                        (Valid
                         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(72,55-72,57)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero)
                             Prims.int)
                            (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
                           (Prims.op_Addition @x2 @x3))
                          (Prims.op_Addition @x3 @x2)))))
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(72,55-72,57)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(72,55-72,57)
                       (ApplyTT @x4 @x5)))
                     :pattern
                      (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(72,55-72,57)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(72,55-72,57)
                        (ApplyTT @x4 @x5)))
                     :qid @query.12)))
                  ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                  (forall ((@x5 Term))
                   (! (implies
                     (HasType @x5 Prims.unit)
                     ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                     (Valid
                      ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                      (ApplyTT @x4 @x5)))
                    :qid @query.13)))
                 :qid @query.11)))
              :qid @query.10))
            ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Tm_arrow_003992644f2cb72e06e588488ef857ee)
               (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
                (! (implies
                  (and
                   (HasType @x3 Prims.int)
                   (HasType @x4 Prims.int)
                   (HasType @x5 Prims.int)
                   (HasType @x6 Prims.int))
                  ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 (Prims.pure_post U_zero Prims.unit))
                      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(72,75-72,77)
                      (Valid
                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(72,75-72,77)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero)
                           Prims.int)
                          (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
                         @x3)
                        @x5))
                      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(72,75-72,77)
                      (Valid
                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(72,75-72,77)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero)
                           Prims.int)
                          (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
                         @x4)
                        @x6))
                      ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(72,75-72,77)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (or label_7 (HasType @x8 Prims.unit))
                          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Equiv.fst(72,75-72,77)
                          (or
                           label_8
                           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Equiv.fst(72,75-72,77)
                           (Valid
                            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Equiv.fst(72,75-72,77)
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero)
                                Prims.int)
                               (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
                              (Prims.op_Addition @x3 @x4))
                             (Prims.op_Addition @x5 @x6)))))
                         ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(72,75-72,77)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(72,75-72,77)
                          (ApplyTT @x7 @x8)))
                        :pattern
                         (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(72,75-72,77)
                          (Valid
                           ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(72,75-72,77)
                           (ApplyTT @x7 @x8)))
                        :qid @query.17)))
                     ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                     (forall ((@x8 Term))
                      (! (implies
                        (HasType @x8 Prims.unit)
                        ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                        (Valid
                         ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                         (ApplyTT @x7 @x8)))
                       :qid @query.18)))
                    :qid @query.16)))
                 :qid @query.15)))
              :qid @query.14))))
          :qid @query.9))))
      :qid @query.4))))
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
(echo "label_8")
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

; QUERY ID: (FStar.Algebra.CommMonoid.Equiv.int_plus_cm, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Star (Term Term) Term)
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Star @x0 @x1) (BoxInt (* (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid primitive_Prims.op_Star))
  :named primitive_Prims.op_Star))
; free var typing
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Star @x0 @x1) Prims.int))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid typing_Prims.op_Star))
  :named typing_Prims.op_Star))
(push) ;; push{1
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_c52f34cf7b87823863f31a94989a1f5a))
  :named @kick_partial_app_c52f34cf7b87823863f31a94989a1f5a))

(declare-fun Tm_refine_0f6003c4956a69c828cf2d89c99b6057 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0f6003c4956a69c828cf2d89c99b6057 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0f6003c4956a69c828cf2d89c99b6057 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0f6003c4956a69c828cf2d89c99b6057))
  :named refinement_kinding_Tm_refine_0f6003c4956a69c828cf2d89c99b6057))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0f6003c4956a69c828cf2d89c99b6057 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Prims.fst(422,7-422,10)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Prims.fst(422,7-422,10)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=Prims.fst(422,7-422,10)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=Prims.fst(422,7-422,10)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero) Prims.int)
               (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
              (Prims.op_Star (BoxInt 1) @x2))
             @x2)))
          ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
           (= @x3 @x1)))
         :qid refinement_interpretation_Tm_refine_0f6003c4956a69c828cf2d89c99b6057.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0f6003c4956a69c828cf2d89c99b6057 @x2)))
    :qid refinement_interpretation_Tm_refine_0f6003c4956a69c828cf2d89c99b6057))
  :named refinement_interpretation_Tm_refine_0f6003c4956a69c828cf2d89c99b6057))
; haseq for Tm_refine_0f6003c4956a69c828cf2d89c99b6057
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0f6003c4956a69c828cf2d89c99b6057 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0f6003c4956a69c828cf2d89c99b6057 @x0))))
    :qid haseqTm_refine_0f6003c4956a69c828cf2d89c99b6057))
  :named haseqTm_refine_0f6003c4956a69c828cf2d89c99b6057))
; x: int -> Lemma (ensures (equality_equiv int).eq (1 * x) x)
(declare-fun Tm_arrow_696802218c85c4f71099cb364b485304 () Term)
; kinding_Tm_arrow_696802218c85c4f71099cb364b485304
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_696802218c85c4f71099cb364b485304 (Tm_type U_zero))
  :named kinding_Tm_arrow_696802218c85c4f71099cb364b485304))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-74,28); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_696802218c85c4f71099cb364b485304)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_696802218c85c4f71099cb364b485304))
    :qid FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_696802218c85c4f71099cb364b485304))
  :named FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_696802218c85c4f71099cb364b485304))
; interpretation_Tm_arrow_696802218c85c4f71099cb364b485304
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-74,28); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_696802218c85c4f71099cb364b485304)
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-74,28); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.int)
         (HasType (ApplyTT @x0 @x1) (Tm_refine_0f6003c4956a69c828cf2d89c99b6057 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_696802218c85c4f71099cb364b485304.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_696802218c85c4f71099cb364b485304))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_696802218c85c4f71099cb364b485304))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_696802218c85c4f71099cb364b485304))


(declare-fun Tm_refine_ed84bbcb1142a631f862d598bd807607 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ed84bbcb1142a631f862d598bd807607 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ed84bbcb1142a631f862d598bd807607 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ed84bbcb1142a631f862d598bd807607))
  :named refinement_kinding_Tm_refine_ed84bbcb1142a631f862d598bd807607))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ed84bbcb1142a631f862d598bd807607 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Prims.fst(422,7-422,10)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Prims.fst(422,7-422,10)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=Prims.fst(422,7-422,10)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=Prims.fst(422,7-422,10)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero) Prims.int)
               (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
              (Prims.op_Star (Prims.op_Star @x2 @x3) @x4))
             (Prims.op_Star @x2 (Prims.op_Star @x3 @x4)))))
          ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
           (= @x5 @x1)))
         :qid refinement_interpretation_Tm_refine_ed84bbcb1142a631f862d598bd807607.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ed84bbcb1142a631f862d598bd807607 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ed84bbcb1142a631f862d598bd807607))
  :named refinement_interpretation_Tm_refine_ed84bbcb1142a631f862d598bd807607))
; haseq for Tm_refine_ed84bbcb1142a631f862d598bd807607
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ed84bbcb1142a631f862d598bd807607 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ed84bbcb1142a631f862d598bd807607 @x0 @x1 @x2))))
    :qid haseqTm_refine_ed84bbcb1142a631f862d598bd807607))
  :named haseqTm_refine_ed84bbcb1142a631f862d598bd807607))
; x: int -> y: int -> z: int -> Lemma (ensures (equality_equiv int).eq (x * y * z) (x * (y * z)))
(declare-fun Tm_arrow_b267b653c81f37267ecb38f3775fe6e6 () Term)
; kinding_Tm_arrow_b267b653c81f37267ecb38f3775fe6e6
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_b267b653c81f37267ecb38f3775fe6e6 (Tm_type U_zero))
  :named kinding_Tm_arrow_b267b653c81f37267ecb38f3775fe6e6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-74,28); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_b267b653c81f37267ecb38f3775fe6e6)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_b267b653c81f37267ecb38f3775fe6e6))
    :qid FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_b267b653c81f37267ecb38f3775fe6e6))
  :named FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_b267b653c81f37267ecb38f3775fe6e6))
; interpretation_Tm_arrow_b267b653c81f37267ecb38f3775fe6e6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-74,28); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_b267b653c81f37267ecb38f3775fe6e6)
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-74,28); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int) (HasType @x3 Prims.int))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Tm_refine_ed84bbcb1142a631f862d598bd807607 @x1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_b267b653c81f37267ecb38f3775fe6e6.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-74,28); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_b267b653c81f37267ecb38f3775fe6e6.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-74,28); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_b267b653c81f37267ecb38f3775fe6e6.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_b267b653c81f37267ecb38f3775fe6e6))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_b267b653c81f37267ecb38f3775fe6e6))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_b267b653c81f37267ecb38f3775fe6e6))


(declare-fun Tm_refine_7603667994dd83f18e90ea54e462d212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_7603667994dd83f18e90ea54e462d212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7603667994dd83f18e90ea54e462d212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7603667994dd83f18e90ea54e462d212))
  :named refinement_kinding_Tm_refine_7603667994dd83f18e90ea54e462d212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7603667994dd83f18e90ea54e462d212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Prims.fst(422,7-422,10)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Prims.fst(422,7-422,10)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=Prims.fst(422,7-422,10)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=Prims.fst(422,7-422,10)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero) Prims.int)
               (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
              (Prims.op_Star @x2 @x3))
             (Prims.op_Star @x3 @x2))))
          ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
           (= @x4 @x1)))
         :qid refinement_interpretation_Tm_refine_7603667994dd83f18e90ea54e462d212.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7603667994dd83f18e90ea54e462d212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_7603667994dd83f18e90ea54e462d212))
  :named refinement_interpretation_Tm_refine_7603667994dd83f18e90ea54e462d212))
; haseq for Tm_refine_7603667994dd83f18e90ea54e462d212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7603667994dd83f18e90ea54e462d212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7603667994dd83f18e90ea54e462d212 @x0 @x1))))
    :qid haseqTm_refine_7603667994dd83f18e90ea54e462d212))
  :named haseqTm_refine_7603667994dd83f18e90ea54e462d212))
; x: int -> y: int -> Lemma (ensures (equality_equiv int).eq (x * y) (y * x))
(declare-fun Tm_arrow_a48356a45fd5f7c6de5987b4a98541d8 () Term)
; kinding_Tm_arrow_a48356a45fd5f7c6de5987b4a98541d8
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_a48356a45fd5f7c6de5987b4a98541d8 (Tm_type U_zero))
  :named kinding_Tm_arrow_a48356a45fd5f7c6de5987b4a98541d8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-74,28); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_a48356a45fd5f7c6de5987b4a98541d8)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_a48356a45fd5f7c6de5987b4a98541d8))
    :qid FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_a48356a45fd5f7c6de5987b4a98541d8))
  :named FStar.Algebra.CommMonoid.Equiv_pre_typing_Tm_arrow_a48356a45fd5f7c6de5987b4a98541d8))
; interpretation_Tm_arrow_a48356a45fd5f7c6de5987b4a98541d8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-74,28); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_a48356a45fd5f7c6de5987b4a98541d8)
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-74,28); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_7603667994dd83f18e90ea54e462d212 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a48356a45fd5f7c6de5987b4a98541d8.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-74,28); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a48356a45fd5f7c6de5987b4a98541d8.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_a48356a45fd5f7c6de5987b4a98541d8))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a48356a45fd5f7c6de5987b4a98541d8))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a48356a45fd5f7c6de5987b4a98541d8))



; Encoding query formula : (forall (_: Prims.int).
;     (* - Could not prove post-condition *)
;     forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq (1 * _) _ ==> p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result)) /\
; (forall (any_result:
;     (x: Prims.int
;         -> FStar.Pervasives.Lemma
;           (ensures (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq (1 * x) x))).
;     (forall (_: Prims.int) (_: Prims.int) (_: Prims.int).
;         (* - Could not prove post-condition *)
;         forall (p: Prims.pure_post Prims.unit).
;           (forall (pure_result: Prims.unit).
;               (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq (_ * _ * _) (_ * (_ * _)) ==>
;               p pure_result) ==>
;           (forall (any_result: Prims.unit). p any_result)) /\
;     (forall (any_result:
;         (x: Prims.int -> y: Prims.int -> z: Prims.int
;             -> FStar.Pervasives.Lemma
;               (ensures
;                 (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq (x * y * z)
;                   (x * (y * z))))).
;         (forall (_: Prims.int) (_: Prims.int).
;             (* - Could not prove post-condition *)
;             forall (p: Prims.pure_post Prims.unit).
;               (forall (pure_result: Prims.unit).
;                   (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq (_ * _) (_ * _) ==>
;                   p pure_result) ==>
;               (forall (any_result: Prims.unit). p any_result)) /\
;         (forall (any_result:
;             (x: Prims.int -> y: Prims.int
;                 -> FStar.Pervasives.Lemma
;                   (ensures
;                     (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq (x * y) (y * x))))
;             (_: Prims.int)
;             (_: Prims.int)
;             (_: Prims.int)
;             (_: Prims.int).
;             (* - Could not prove post-condition *)
;             forall (p: Prims.pure_post Prims.unit).
;               (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq _ _ /\
;               (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq _ _ /\
;               (forall (pure_result: Prims.unit).
;                   (FStar.Algebra.CommMonoid.Equiv.equality_equiv Prims.int).eq (_ * _) (_ * _) ==>
;                   p pure_result) ==>
;               (forall (any_result: Prims.unit). p any_result))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int_multiply_cm’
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
   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
   (and
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.int)
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(75,23-75,25)
           (forall ((@x2 Term))
            (! (implies
              (and
               (or label_1 (HasType @x2 Prims.unit))
               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(75,23-75,25)
               (or
                label_2
                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(75,23-75,25)
                (Valid
                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(75,23-75,25)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero)
                     Prims.int)
                    (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
                   (Prims.op_Star (BoxInt 1) @x0))
                  @x0))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(75,23-75,25)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(75,23-75,25)
               (ApplyTT @x1 @x2)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(75,23-75,25)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(75,23-75,25)
                (ApplyTT @x1 @x2)))
             :qid @query.2)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x1 @x2)))
            :qid @query.3)))
         :qid @query.1)))
      :qid @query))
    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Tm_arrow_696802218c85c4f71099cb364b485304)
       ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
       (and
        (forall ((@x1 Term) (@x2 Term) (@x3 Term))
         (! (implies
           (and (HasType @x1 Prims.int) (HasType @x2 Prims.int) (HasType @x3 Prims.int))
           ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Prims.pure_post U_zero Prims.unit))
               ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(75,41-75,43)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (or label_3 (HasType @x5 Prims.unit))
                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(75,41-75,43)
                   (or
                    label_4
                    ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(75,41-75,43)
                    (Valid
                     ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(75,41-75,43)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero)
                         Prims.int)
                        (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
                       (Prims.op_Star (Prims.op_Star @x1 @x2) @x3))
                      (Prims.op_Star @x1 (Prims.op_Star @x2 @x3))))))
                  ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(75,41-75,43)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(75,41-75,43)
                   (ApplyTT @x4 @x5)))
                 :pattern
                  (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(75,41-75,43)
                   (Valid
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(75,41-75,43)
                    (ApplyTT @x4 @x5)))
                 :qid @query.7)))
              ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 Prims.unit)
                 ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                 (Valid
                  ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                  (ApplyTT @x4 @x5)))
                :qid @query.8)))
             :qid @query.6)))
          :qid @query.5))
        ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 Tm_arrow_b267b653c81f37267ecb38f3775fe6e6)
           ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
           (and
            (forall ((@x2 Term) (@x3 Term))
             (! (implies
               (and (HasType @x2 Prims.int) (HasType @x3 Prims.int))
               ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 (Prims.pure_post U_zero Prims.unit))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(75,57-75,59)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (or label_5 (HasType @x5 Prims.unit))
                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(75,57-75,59)
                       (or
                        label_6
                        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(75,57-75,59)
                        (Valid
                         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(75,57-75,59)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero)
                             Prims.int)
                            (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
                           (Prims.op_Star @x2 @x3))
                          (Prims.op_Star @x3 @x2)))))
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(75,57-75,59)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(75,57-75,59)
                       (ApplyTT @x4 @x5)))
                     :pattern
                      (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(75,57-75,59)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(75,57-75,59)
                        (ApplyTT @x4 @x5)))
                     :qid @query.12)))
                  ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                  (forall ((@x5 Term))
                   (! (implies
                     (HasType @x5 Prims.unit)
                     ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                     (Valid
                      ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                      (ApplyTT @x4 @x5)))
                    :qid @query.13)))
                 :qid @query.11)))
              :qid @query.10))
            ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Tm_arrow_a48356a45fd5f7c6de5987b4a98541d8)
               (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
                (! (implies
                  (and
                   (HasType @x3 Prims.int)
                   (HasType @x4 Prims.int)
                   (HasType @x5 Prims.int)
                   (HasType @x6 Prims.int))
                  ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 (Prims.pure_post U_zero Prims.unit))
                      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(75,77-75,79)
                      (Valid
                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(75,77-75,79)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero)
                           Prims.int)
                          (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
                         @x3)
                        @x5))
                      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(75,77-75,79)
                      (Valid
                       ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(75,77-75,79)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero)
                           Prims.int)
                          (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
                         @x4)
                        @x6))
                      ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(75,77-75,79)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (or label_7 (HasType @x8 Prims.unit))
                          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Equiv.fst(75,77-75,79)
                          (or
                           label_8
                           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Equiv.fst(75,77-75,79)
                           (Valid
                            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Equiv.fst(75,77-75,79)
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok U_zero)
                                Prims.int)
                               (FStar.Algebra.CommMonoid.Equiv.equality_equiv U_zero Prims.int))
                              (Prims.op_Star @x3 @x4))
                             (Prims.op_Star @x5 @x6)))))
                         ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(75,77-75,79)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(75,77-75,79)
                          (ApplyTT @x7 @x8)))
                        :pattern
                         (;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(75,77-75,79)
                          (Valid
                           ;; def=Prims.fst(409,83-409,96); use=FStar.Algebra.CommMonoid.Equiv.fst(75,77-75,79)
                           (ApplyTT @x7 @x8)))
                        :qid @query.17)))
                     ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                     (forall ((@x8 Term))
                      (! (implies
                        (HasType @x8 Prims.unit)
                        ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                        (Valid
                         ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                         (ApplyTT @x7 @x8)))
                       :qid @query.18)))
                    :qid @query.16)))
                 :qid @query.15)))
              :qid @query.14))))
          :qid @query.9))))
      :qid @query.4))))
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
(echo "label_8")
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

; QUERY ID: (FStar.Algebra.CommMonoid.Equiv.int_multiply_cm, 1)
; STATUS: unsat
